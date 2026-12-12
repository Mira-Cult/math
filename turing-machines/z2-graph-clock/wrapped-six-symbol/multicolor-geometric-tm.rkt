#lang racket/base
(require racket/list racket/match racket/vector)
(provide datum->geometric-tm geometric-tm->datum geometric-tm-stats geometric-tm-binary
         run-geometric-tm check-geometric-exact-map quotient-geometric-tm
         (struct-out geometric-execution))
;; Opt-in standalone target; no shared compiler digest or ordinary L/R changes.
(struct geom (axes start blank symbols states rows) #:transparent)
(struct arm (write axis sign next pre) #:transparent)
(struct geometric-execution (status state steps tape head events) #:transparent)
(define (bad msg) (error 'multicolor-geometric-tm "~a" msg))
(define (in? x n) (and (exact-nonnegative-integer? x) (< x n)))
(define (datum->geometric-tm d #:max-slots [limit 1048576] #:max-dimensions [cap 64])
  (match d
    [(list 'multicolor-geometric-tm/v1 (? list? axes) start blank k n (? list? rows))
     (unless (and (pair? axes) (or (eq? cap #f) (and (exact-positive-integer? cap)
                                                      (<= (length axes) cap)))
                  (exact-positive-integer? k) (exact-positive-integer? n)
                  (in? start n) (in? blank k)
                  (or (eq? limit #f) (and (exact-positive-integer? limit) (<= (* k n) limit))))
       (bad "invalid dimensions, state/alphabet size, start/blank or quota"))
     (define axis-data
       (for/list ([x (in-list axes)])
         (match x [(list 'line) '(line)]
                  [(list 'cycle (? exact-integer? w)) #:when (>= w 2) (list 'cycle w)]
                  [_ (bad "each axis must be (line) or (cycle w), w >= 2")])))
     (define table (make-hash))
     (for ([v (in-list rows)])
       (match v
         [(list q r w (list axis sign) next pre)
          (unless (and (in? q n) (in? r k) (in? w k) (in? axis (length axis-data))
                       (memv sign '(-1 1))
                       (or (eq? next 'halt) (in? next n))
                       (or (eq? pre #f) (exact-nonnegative-integer? pre)))
            (bad "invalid arm"))
          (define key (cons q r))
          (when (hash-has-key? table key) (bad "duplicate arm"))
          (hash-set! table key (arm w axis sign next pre))]
         [_ (bad "arm must be (state read write (axis sign) next pre)")]))
     (geom axis-data start blank k n (make-immutable-hash (hash->list table)))]
    [_ (bad "expected multicolor-geometric-tm/v1")]))
(define (mref m q r) (hash-ref (geom-rows m) (cons q r) #f))
(define (geometric-tm->datum m)
  (list 'multicolor-geometric-tm/v1 (geom-axes m) (geom-start m) (geom-blank m)
        (geom-symbols m) (geom-states m)
        (for*/list ([q (in-range (geom-states m))] [r (in-range (geom-symbols m))]
                    #:do [(define a (mref m q r))] #:when a)
          (list q r (arm-write a) (list (arm-axis a) (arm-sign a))
                (arm-next a) (arm-pre a)))))
(define (geometric-tm-stats m)
  (define p (* (geom-states m) (geom-symbols m)))
  (define a (hash-count (geom-rows m)))
  `((schema beaver-geometric-cost/v1)
    (geometry ,(geom-axes m)) (working-states ,(geom-states m)) (symbols ,(geom-symbols m))
    (defined-arms ,a) (score (,a ,p)) (undefined-slots ,(- p a))
    (marked-arms ,(for/sum ([arm (in-hash-values (geom-rows m))] #:when (arm-pre arm)) 1))))
(define (geometric-tm-binary m)
  ;; Shared sparse convention: canonical start/blank first, normalized
  ;; descriptor count gamma, fixed-width arms, explicit optional PRE.
  (define (bits n) (integer-length (sub1 n)))
  (define (fixed x w) (if (zero? w) ""
         (let ([s (number->string x 2)]) (string-append (make-string (- w (string-length s)) #\0) s))))
  (define (gamma n) (define s (number->string n 2))
    (string-append (make-string (sub1 (string-length s)) #\0) s))
  (define n (geom-states m))
  (define k (geom-symbols m))
  (define dim (length (geom-axes m)))
  (define (reindex n first) (cons first (remove first (range n))))
  (define qs (reindex n (geom-start m)))
  (define inks (reindex k (geom-blank m)))
  (define sm (for/hash ([s (in-list inks)] [i (in-naturals)]) (values s i)))
  (define qm (for/hash ([q (in-list qs)] [i (in-naturals)]) (values q i)))
  (define out (open-output-string))
  (define (emit s) (display s out))
  (emit (gamma dim))
  (for ([axis (in-list (geom-axes m))])
    (if (eq? (car axis) 'line) (emit "0") (begin (emit "1") (emit (gamma (cadr axis))))))
  (for ([i (in-list (list n k (hash-count (geom-rows m))))])
    (if (zero? i) (bad "binary encoding v1 requires at least one defined arm") (emit (gamma i))))
  (for* ([q (in-list qs)] [r (in-list inks)] #:do [(define a (mref m q r))] #:when a)
    (emit (fixed (hash-ref qm q) (bits n)))
    (emit (fixed (hash-ref sm r) (bits k)))
    (emit (fixed (hash-ref sm (arm-write a)) (bits k)))
    (emit (fixed (+ (* 2 (arm-axis a)) (if (positive? (arm-sign a)) 0 1)) (bits (* 2 dim))))
    (emit (fixed (if (eq? 'halt (arm-next a)) n (hash-ref qm (arm-next a))) (bits (add1 n))))
    (if (eq? #f (arm-pre a)) (emit "0") (begin (emit "1") (emit (gamma (add1 (arm-pre a)))))))
  (get-output-string out))
(define (point m x)
  (unless (and (list? x) (= (length x) (length (geom-axes m))) (andmap exact-integer? x))
    (bad "expected integer coordinates of exact dimension"))
  (for/list ([v (in-list x)] [a (in-list (geom-axes m))])
    (if (eq? (car a) 'cycle) (modulo v (cadr a)) v)))
(define (move m pt axis sign)
  (point m (for/list ([x (in-list pt)] [i (in-naturals)]) (if (= i axis) (+ x sign) x))))
(define (pt<? a b)
  (cond [(null? a) #f] [(< (car a) (car b)) #t] [(> (car a) (car b)) #f]
        [else (pt<? (cdr a) (cdr b))]))
(define (run-geometric-tm m #:fuel [fuel 1000000] #:tape [initial '()]
                          #:head [head (make-list (length (geom-axes m)) 0)]
                          #:state [state (geom-start m)])
  (unless (and (or (eq? fuel #f) (exact-nonnegative-integer? fuel))
               (list? initial) (in? state (geom-states m)))
    (bad "invalid prepared entry or fuel"))
  (define bank (make-hash))
  (for ([entry (in-list initial)])
    (match entry
      [(list pt ink)
       (unless (in? ink (geom-symbols m)) (bad "initial tape ink out of range"))
       (define p (point m pt))
       (when (hash-has-key? bank p) (bad "duplicate address after wrap"))
       (hash-set! bank p ink)]
      [_ (bad "expected ((coordinates ...) ink)")]))
  (define blank (geom-blank m))
  (define (finish status q t h ev)
    (geometric-execution status q t
      (for/list ([p (in-list (sort (hash-keys bank) pt<?))] #:unless (= (hash-ref bank p) blank))
        (list p (hash-ref bank p))) h (reverse ev)))
  (let loop ([q state] [h (point m head)] [t 0] [ev '()])
    (cond
      [(eq? q 'halt) (finish 'halted q t h ev)]
      [(and fuel (>= t fuel)) (finish 'fuel-exhausted q t h ev)]
      [else
       (define read (hash-ref bank h blank))
       (define a (mref m q read))
       (cond [(not a) (finish 'undefined q t h ev)]
             [else
              (define x (arm-pre a))
              (if (= (arm-write a) blank) (hash-remove! bank h) (hash-set! bank h (arm-write a)))
              (loop (arm-next a) (move m h (arm-axis a) (arm-sign a)) (add1 t)
                    (if (eq? x #f) ev (cons (list t q h read x) ev)))])])))
(define (transport a f)
  (and a (struct-copy arm a [next (if (eq? 'halt (arm-next a)) 'halt (vector-ref f (arm-next a)))])))
(define (check-geometric-exact-map a b supplied #:normalize-cycle2? [cycle2? #f])
  (define f (cond [(list? supplied) (list->vector supplied)]
                  [(and (vector? supplied) (not (impersonator? supplied))) (vector-copy supplied)]
                  [else (bad "invalid state map")]))
  (unless (boolean? cycle2?) (bad "cycle2 option must be boolean"))
  (unless (and (equal? (geom-axes a) (geom-axes b))
               (= (geom-blank a) (geom-blank b)) (= (geom-symbols a) (geom-symbols b))
               (= (vector-length f) (geom-states a))
               (for/and ([q (in-vector f)]) (in? q (geom-states b)))
               (= (vector-ref f (geom-start a)) (geom-start b)))
    (bad "map, geometry, blank, alphabet or start mismatch"))
  (for* ([q (in-range (geom-states a))] [r (in-range (geom-symbols a))])
    (unless (equal? (transport (canonical-move a (mref a q r) cycle2?) f)
                    (canonical-move b (mref b (vector-ref f q) r) cycle2?))
      (error 'multicolor-geometric-tm "action or hole mismatch at ~a/~a" q r)))
  `((claim exact-geometric-all-configurations)
    (motion-equivalence ,(if cycle2? 'unit-cycle2 'literal-axis-and-sign))
    (marked-event-phase before-transition)
    (checked-slots ,(* (geom-states a) (geom-symbols a)))))
(define (canonical-move m a cycle2?)
  (if (and a cycle2? (equal? (list-ref (geom-axes m) (arm-axis a)) '(cycle 2)))
      (struct-copy arm a [sign 1]) a))
(define (quotient-geometric-tm m #:normalize-cycle2? [cycle2? #f])
  (unless (boolean? cycle2?) (bad "cycle2 option must be boolean"))
  ;; Strict symbolic directions—even +1/-1 on a period-two axis are not
  ;; normalized by default. Exact rows include all absent arms.
  (define n (geom-states m))
  (define k (geom-symbols m))
  (define f
    (let loop ([old (make-vector n 0)])
      (define classes (make-hash))
      (define new
        (for/vector ([q (in-range n)])
          (define key (cons (vector-ref old q)
                            (for/list ([r (in-range k)]) (transport (canonical-move m (mref m q r) cycle2?) old))))
          (hash-ref! classes key (lambda () (hash-count classes)))))
      (if (equal? old new) new (loop new))))
  (define img (make-hash))
  (for ([(qr a) (in-hash (geom-rows m))])
    (hash-set! img (cons (vector-ref f (car qr)) (cdr qr)) (transport (canonical-move m a cycle2?) f)))
  (define out (struct-copy geom m [rows (make-immutable-hash (hash->list img))]
          [states (add1 (apply max (vector->list f)))] [start (vector-ref f (geom-start m))]))
  (values out (vector->list f) (check-geometric-exact-map m out f #:normalize-cycle2? cycle2?)))
