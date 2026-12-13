#lang racket/base
;; Regular two-stack lowerer for nonhalting moving sparse charts.
;; No image, prepared tape, or startup path is an input here.
(require racket/list racket/match)
(provide lower-ribbons paint-ray (struct-out ribbon-result))
(struct ribbon-result (machine witnesses) #:transparent)

(define (check ok why . args)
  (unless ok (apply error 'lower-ribbons why args)))
(define (below? x n) (and (exact-nonnegative-integer? x) (< x n)))
(define (only xs item)
  (match (remove-duplicates xs)
    [(list unique) unique]
    [other (error 'lower-ribbons "not unique at ~e: ~e" item other)]))

;; Grammar G is a vector whose row i lists (logical physical suffix-type).
;; A role (q Q direction front back) binds source/issued controls and
;; stack types. The active ray starts at the head and looks along direction.
;; For each issued arm, the old head becomes the front of the *new back*
;; ray. Continuing consumes the rest of the active ray; reversing switches
;; to the opposite ray. Check every enabled case, not just sampled runs.
(define (lower-ribbons rows G roles states symbols start)
  (check (and (vector? G) (exact-positive-integer? states)
              (exact-positive-integer? symbols) (below? start states)) "axes")
  (define (kind? k) (below? k (vector-length G)))
  (for ([row (in-vector G)])
    (check (and (pair? row) (list? row) (not (check-duplicates row))) "grammar: ~e" row)
    (for ([item (in-list row)])
      (match-define (list a b tail) item)
      (check (and (exact-nonnegative-integer? a) (below? b symbols) (kind? tail))
             "bad ray edge: ~e" item)))
  (define src (make-hash))
  (for ([row (in-list rows)])
    (match-define (list q a w d t p) row)
    (check (and (andmap exact-nonnegative-integer? (list q a w t))
                (memq d '(L R)) (or (not p) (exact-nonnegative-integer? p))
                (not (hash-has-key? src (list q a)))) "bad logical arm: ~e" row)
    (hash-set! src (list q a) row))
  (check (and (pair? roles) (not (check-duplicates roles))) "duplicate or absent role")
  (for ([r (in-list roles)])
    (match-define (list q Q face f b) r)
    (check (and (exact-nonnegative-integer? q) (below? Q states) (memq face '(L R))
                (kind? f) (kind? b)) "bad role: ~e" r))
  (define (row i) (vector-ref G i))
  (define (subset? i j)
    (for/and ([g (in-list (row i))]) (member g (row j))))
  (define used (make-hash))
  (define paid (make-hash))
  (define cases
    (for*/list ([r (in-list roles)]
                #:do [(match-define (list q Q face f b) r)]
                [e (in-list (row f))]
                #:do [(match-define (list a A tail) e)
                      (define before (hash-ref src (list q a) #f))]
                #:when before)
      (match-define (list _ _ w d t p) before)
      (define forward? (eq? face d))
      (define exposed (if forward? tail b))
      (define remaining (if forward? b tail))
      (define choices
        (for*/list ([s (in-list roles)]
                    #:do [(match-define (list z Z next F B) s)]
                    #:when (and (= z t) (eq? next d) (subset? exposed F))
                    [item (in-list (row B))]
                    #:do [(match-define (list x y rest) item)]
                    #:when (and (= x w) (= rest remaining)))
          (list Q A y d Z p)))
      (define action (only choices (list r e before)))
      (define slot (list Q A))
      (check (equal? action (hash-ref paid slot action)) "incompatible overlap: ~e" slot)
      (hash-set! paid slot action)
      (hash-set! used (list q a) #t)
      (list r e before action)))
  (check (= (hash-count src) (hash-count used)) "unwitnessed logical arm(s)")
  (ribbon-result (list 'multicolor-tm/v1 start 0 symbols states
                       (sort (hash-values paid) <
                             #:key (lambda (r) (+ (* symbols (car r)) (cadr r)))))
                 cases))

;; A deterministic finite entry ray followed by genuinely infinite blanks.
;; The generic relation may be nondeterministic outside those finite rays.
(define (paint-ray G i xs)
  (define row (vector-ref G i))
  (cond [(null? xs)
         (check (member (list 0 0 i) row) "no blank self-loop: ~e" i)
         '()]
        [else
         (match-define (list _ dst next)
           (only (filter (lambda (e) (= (car e) (car xs))) row) (list i xs)))
         (cons dst (paint-ray G next (cdr xs)))]))

