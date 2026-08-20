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

(defn regex?
  [x]
  #?(:cljs (cljs.core/regexp? x)
     :clj (instance? java.util.regex.Pattern x)))

(defn fn-param? [k]
  (and (vector? k)
       (let [f (first k)]
         (and (not (keyword? f)) (fn? f)))))

(defrecord ParamBranch [key glob? enum regexp branch])

(defn- index-node [node]
  (reduce-kv
   (fn [idx k v]
     (if-not (vector? k)
       idx
       (let [k1 (first k)]
         (if (fn-param? k)
           (update idx :fns conj [k1 v])
           (update idx :params conj
                   (->ParamBranch k1
                                  (is-glob? k1)
                                  (let [o (and (map? v) (:route-map/enum v))] (when (set? o) o))
                                  (let [o (and (map? v) (:route-map/regexp v))] (when (regex? o) o))
                                  v))))))
   {:params [] :fns []}
   node))

#?(:clj
   (deftype NodeKey [obj]
     Object
     (hashCode [_] (System/identityHashCode obj))
     (equals [_ other]
       (and (instance? NodeKey other) (identical? obj (.-obj ^NodeKey other))))))

;; index-node is pure and route maps are immutable, so its result is cached per
;; node. Keys are identities: hashing or comparing route maps structurally would
;; cost more than the scan it replaces.
(def ^:private node-index-cache
  #?(:clj (java.util.concurrent.ConcurrentHashMap.)
     :cljs (js/Map.)))

(def ^:private cache-limit 10000)

(def ^:private empty-index {:params [] :fns []})

(defn- node-index [node]
  (if-not (map? node)
    empty-index
    #?(:clj
       (let [^java.util.concurrent.ConcurrentHashMap c node-index-cache
             k (NodeKey. node)]
         (or (.get c k)
             (let [idx (index-node node)]
               (when (> (.size c) cache-limit) (.clear c))
               (.put c k idx)
               idx)))
       :cljs
       (or (.get node-index-cache node)
           (let [idx (index-node node)]
             (when (> (.-size node-index-cache) cache-limit) (.clear node-index-cache))
             (.set node-index-cache node idx)
             idx)))))

(declare -match)

(defn- match-plain [acc pb node x path i n params parents wgt tpth]
  (let [k (:key pb)
        branch (:branch pb)
        pnode [node params]]
    (cond
      (:glob? pb)
      (if (keyword? (nth path (dec n))) ;; false cljs :. case
        (-match acc branch path (dec n) n (assoc params k (subvec path i (dec n)))
                (conj parents pnode) (inc wgt) (conj tpth k))
        (-match acc branch path n n (assoc params k (subvec path i n))
                (conj parents pnode) (inc wgt) (conj tpth k)))

      (:enum pb)
      (if (contains? (:enum pb) x)
        (-match acc branch path (inc i) n (assoc params k x)
                (conj parents pnode) (+ wgt 5) (conj tpth k))
        acc)

      (:regexp pb)
      (if (re-find (:regexp pb) x)
        (-match acc branch path (inc i) n (assoc params k x)
                (conj parents pnode) (+ wgt 4) (conj tpth k))
        acc)

      :else
      (-match acc branch path (inc i) n (assoc params k x)
              (conj parents pnode) (+ wgt 2) (conj tpth k)))))

(defn- match-fns [acc fns node x path i n params parents wgt tpth]
  (reduce
   (fn [acc [f branch]]
     (if-let [fparams (f x)]
       (reduced (-match acc branch path (inc i) n (merge params fparams) parents
                        (+ wgt 10) (conj tpth (first (keys fparams)))))
       acc))
   acc fns))

(defn -match [acc node path i n params parents wgt tpth]
  (if (= i n)
    (if node
      (if (and (map? node) (contains? node :.))
        (conj acc {:path tpth :parents (conj parents [node params])
                   :match (:. node) :w wgt :params params})
        (conj acc {:path tpth :parents parents :match node :w wgt :params params}))
      acc)
    (let [node (if (var? node) (deref node) node)
          x    (nth path i)
          acc  (if-let [branch (get node x)]
                 (-match acc branch path (inc i) n params (conj parents [node params])
                         (+ wgt 10) (if (keyword? x) tpth (conj tpth x)))
                 acc)]
      (if (keyword? x)
        acc
        (let [idx (node-index node)
              acc (reduce (fn [acc pb]
                            (match-plain acc pb node x path i n params parents wgt tpth))
                          acc (:params idx))]
          (match-fns acc (:fns idx) node x path i n params parents wgt tpth))))))

(defn- materialize-parents [parents]
  (mapv (fn [[node params]] (if (map? node) (assoc node :params params) node))
        parents))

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
               (pathify path))
        best (reduce (fn [best m] (if (or (nil? best) (>= (:w m) (:w best))) m best))
                     nil
                     (-match [] routes path 0 (count path) {} [] 0 []))]
    (when best
      (update best :parents materialize-parents))))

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
  (first (filter some? coll)))

(defn- get-param [node]
  (first (filter (fn [[k v]] (vector? k)) node)))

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
