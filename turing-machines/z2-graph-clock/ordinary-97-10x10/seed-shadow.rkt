#lang racket/base
;; Fill at most a paid quota of unimplemented arms to reach a finite seam.
;; This pass searches the exact tape, not a bitmap of syntactic appearances.
(require racket/match racket/list racket/vector)
(provide (struct-out cold-result) synthesize-cold)
(struct cold-result (added ticks nodes machine) #:transparent)
(define (synthesize-cold skeleton quota bound goal-state goal-head goal-cells)
  (match-define (list 'multicolor-tm/v1 q0 blank k n rows) skeleton)
  (define (range? i b) (and (exact-nonnegative-integer? i) (< i b)))
  (define (datum? t) (range? t k))
  (define (state? q) (range? q n))
  (define (check ok fail) (unless ok (error 'synthesize-cold "~e" fail)))
  (check (and (exact-positive-integer? n) (exact-positive-integer? k)
              (state? q0) (datum? blank) (state? goal-state)
              (exact-integer? goal-head) (exact-nonnegative-integer? quota)
              (exact-nonnegative-integer? bound) (<= (abs goal-head) bound)) 'axes)
  (define table (make-vector (* k n) #f))
  (define (slot q b) (+ (* q k) b))
  (for ([r (in-list rows)])
    (match-define (list q b w d t p) r)
    (check (and (state? q) (datum? b) (datum? w) (memq d '(L R))
                (or (state? t) (eq? t 'halt))
                (or (not p) (exact-nonnegative-integer? p))
                (not (vector-ref table (slot q b)))) r)
    (vector-set! table (slot q b) r))
  (define tape (make-vector (add1 (* 2 bound)) blank))
  (define goal (vector-copy tape))
  (define coords (make-hash))
  (for ([entry (in-list goal-cells)])
    (match-define (list i w) entry)
    (check (and (exact-integer? i) (<= (abs i) bound) (datum? w) (not (hash-has-key? coords i))) entry)
    (hash-set! coords i #t)
    (vector-set! goal (+ bound i) w))
  (define nodes 0)
  (define tails
    (for*/list ([w (in-range k)] [d '(R L)] [z (in-range n)]) (list w d z #f)))
  (let/ec done
    (define (walk q h t left added)
      (set! nodes (add1 nodes))
      (cond
        [(or (eq? q 'halt) (> (+ t (abs (- h (+ bound goal-head)))) bound)) (void)]
        [(and (= q goal-state) (= h (+ bound goal-head)) (equal? tape goal))
         (done (cold-result (reverse added) t nodes
                 (append (take skeleton 5) (list (filter values (vector->list table))))))]
        [(< t bound)
         (define b (vector-ref tape h))
         (define j (slot q b))
         (define (visit a len active)
           (match-define (list _ _ w d z p) a)
           (unless p
             (vector-set! tape h w)
             (walk z (if (eq? d 'L) (sub1 h) (add1 h)) (add1 t) len active)
             (vector-set! tape h b)))
         (define old (vector-ref table j))
         (cond
           [old (visit old left added)]
           [(positive? left)
            (for ([rhs (in-list tails)])
              (define arc (cons q (cons b rhs)))
              (vector-set! table j arc)
              (visit arc (sub1 left) (cons arc added)))
            (vector-set! table j #f)])]))
    (walk q0 bound 0 quota '())
    #f))
