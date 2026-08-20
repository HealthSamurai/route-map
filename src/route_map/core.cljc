(ns route-map.core
  (:require [clojure.string :as str]))

(defn pathify [path]
  (let [n (count path)]
    (loop [i 0 acc (transient [])]
      (if (>= i n)
        (persistent! acc)
        (let [j (or (str/index-of path "/" i) n)]
          (recur (inc j) (if (> j i) (conj! acc (subs path i j)) acc)))))))

(defn is-glob? [k] (str/ends-with? (name k) "*"))

(defn- scan-params [node]
  (reduce-kv
   (fn [acc k v]
     (if (vector? k)
       (conj acc [k v])
       acc))
   [] node))

#?(:clj
   (deftype NodeKey [obj]
     Object
     (hashCode [_] (System/identityHashCode obj))
     (equals [_ other]
       (and (instance? NodeKey other) (identical? obj (.-obj ^NodeKey other))))))

;; scan-params is pure and route maps are immutable, so its result is cached per
;; node. Keys are identities: hashing or comparing route maps structurally would
;; cost more than the scan it replaces.
(def ^:private params-cache
  #?(:clj (java.util.concurrent.ConcurrentHashMap.)
     :cljs (js/Map.)))

(def ^:private cache-limit 10000)

(defn- get-params [node]
  (when (map? node)
    #?(:clj
       (let [^java.util.concurrent.ConcurrentHashMap c params-cache
             k (NodeKey. node)]
         (or (.get c k)
             (let [v (scan-params node)]
               (when (> (.size c) cache-limit) (.clear c))
               (.put c k v)
               v)))
       :cljs
       (or (.get params-cache node)
           (let [v (scan-params node)]
             (when (> (.-size params-cache) cache-limit) (.clear params-cache))
             (.set params-cache node v)
             v)))))

(defn- get-param [node]
  (first (filter (fn [[k v]] (vector? k)) node)))

(defn fn-param? [k]
  (and (vector? k)
       (let [f (first k)]
         (and (not (keyword? f)) (fn? f) ))))

(defn match-fn-params [node x]
  (when (map? node)
    (some (fn [[k v]]
            (when (fn-param? k)
              (when-let [params ((first k) x)]
                [params v])))
          node)))

(defn regex?
  [x]
  #?(:cljs (cljs.core/regexp? x)
     :clj (instance? java.util.regex.Pattern x)))

(defn -match [acc node [x & rpth :as pth] params parents wgt tpth]
  (if (empty? pth)
    (if node
      (if (and (map? node) (contains? node :.))
        (conj acc {:path tpth :parents (conj parents (assoc node :params params)) :match (:. node) :w wgt :params params})
        (conj acc {:path tpth :parents parents :match node :w wgt :params params}))
      acc)
    (let [node (if (var? node) (deref node) node)
          pnode (and (map? node) (assoc node :params params))
          acc (if-let [branch (get node x)]
                (-match acc branch rpth params (conj parents pnode) (+ wgt 10)
                        (if (keyword? x)
                          tpth
                          (conj tpth x)))
                acc)
          node-params (when-not (keyword? x) (get-params node))
          acc (reduce (fn [acc [[k] branch]]
                          (if (fn? k)
                            acc
                            (if (is-glob? k)
                              (if (keyword? (last pth)) ;; false cljs :. case
                                (-match acc branch [(last pth)] (assoc params k (into [] (butlast pth)))  (conj parents pnode) (inc wgt) (conj tpth k))
                                (-match acc branch [] (assoc params k (into [] pth)) (conj parents pnode) (inc wgt) (conj tpth k)))
                              (cond
                                (when-let [opts (:route-map/enum branch)]
                                  (set? opts))
                                (let [opts (:route-map/enum branch)]
                                  (if (contains? opts x)
                                    (-match acc branch rpth (assoc params k x) (conj parents pnode) (+ wgt 5) (conj tpth k))
                                    acc))

                                (when-let [opts (:route-map/regexp branch)]
                                  (regex? opts))
                                (let [opts (:route-map/regexp branch)]
                                  (if (re-find opts x)
                                    (-match acc branch rpth (assoc params k x) (conj parents pnode) (+ wgt 4) (conj tpth k))
                                    acc))
                                :else
                                (-match acc branch rpth (assoc params k x) (conj parents pnode) (+ wgt 2) (conj tpth k)))))
                          ) acc node-params)
          acc (reduce (fn [acc [[k] branch]]
                        (if-let [fparams (and (fn? k) (k x))]
                          (reduced (-match acc branch rpth (merge params fparams) parents
                                           (+ wgt 10) (conj tpth (first (keys fparams)))))
                          acc))
                      acc node-params)]
      acc)))

(def ^:private method-keywords
  {:get :GET :post :POST :put :PUT :delete :DELETE
   :patch :PATCH :head :HEAD :options :OPTIONS :trace :TRACE})

(defn match
  "path [:get \"/your/path\"] or just \"/your/path\""
  [path routes]
  (let [path (if (vector? path)
               (let [[meth url] path]
                 (conj (pathify url)
                       (or (method-keywords meth)
                           (-> meth name str/upper-case keyword))))
               (pathify path))]
    (reduce (fn [best m] (if (or (nil? best) (>= (:w m) (:w best))) m best))
            nil
            (-match [] routes path {} [] 0 []))))

(defn wrap-route-map [h routes]
  "search appropriate route in routes
   and put match under :route-match
   route match contains
     :parents - parent nodes to matched node
     :params - params collected from route
     :match - matched node in route map
  "
  (fn [{meth :request-method uri :uri :as req}]
    (if-let [match (match [meth uri] routes)]
      (h (assoc req :route-match match))
      (h req))))

(defn- first-not-nil [coll]
  (let [not-nils (filter #(not= nil %) coll)
        all-nils (nil? not-nils)]
    (if all-nils
      nil
      (first not-nils))))

(defn- get-static-paths [routes]
  (map #(first %)
       (filter #(let [[k _] %]
                  (string? k))
               routes)))

(defn- get-ways [routes]
  (let [params (first (get-param routes))
        static-paths (get-static-paths routes)]
  (filter #(not= nil %) (concat params static-paths))))

(defn- find-url [routes name auto-name params path]
  (let [path-found (or (= name (:.name routes))
                       (and (= name (keyword auto-name))
                            (= 0 (count params))))]
    (if path-found
      (if (= "" path) "/" path)
      (first-not-nil (map #(let [[next-path
                                  next-params
                                  next-routes
                                  next-auto-name] (cond
                                                    (string? %) [%
                                                                 params
                                                                 (get routes %)
                                                                 (if (= "" auto-name)
                                                                   %
                                                                   (str auto-name "-" %))]
                                                    (keyword? %) (if (map? params)
                                                                   [(get params %)
                                                                    (dissoc params %)
                                                                    (if (get params %)
                                                                      (get routes [%])
                                                                      nil)
                                                                    auto-name]
                                                                   [(first params)
                                                                    (rest params)
                                                                    (get routes [%])
                                                                    auto-name]))]
                             (find-url (if (var? next-routes)
                                         (deref next-routes)
                                         next-routes)
                                       name
                                       next-auto-name
                                       next-params
                                       (str path "/" next-path)))
                          (get-ways routes))))))

(defn url
  ([routes name]
   (url routes name []))
  ([routes name params]
   (find-url routes name "" params "")))
