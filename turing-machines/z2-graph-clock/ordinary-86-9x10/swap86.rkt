#lang racket/base
(require racket/list racket/match racket/vector "regular-ribbons.rkt"
         (only-in "divider19.rkt" [grammar previous] [roles labels] source))
(provide grammar roles source compile-profile colors)
;; Change just the stock row, swapping the paints of logical 9 and 12.
;; All other edge labels and uncolored role types come from the 87-arm profile.
(define grammar
  (for/vector ([r (in-vector previous)] [i (in-naturals)])
    (if (= i 2)
        (for/list ([e (in-list r)])
          (match e
            [(list 9 3 1) '(9 7 1)]
            [(list 12 7 2) '(12 3 2)]
            [_ e]))
        r)))
;; Frozen result of a fixed-grammar search. Verify using the unchanged
;; lowerer, without depending on the optional planner at runtime.
(define colors '(1 2 0 3 4 4 1 5 6 7 1 6 5 2 7 6 8 8 8 8 2 3 6 6 6 6 8 8 8 8 5 5 5 5 0 0 0 0 7 7 7 7 6 6 6 6 8 8 8 8 0 0 4 1 4 0 1 0 0 0 8 0 0 4 4 0))
(define roles
  (for/list ([r (in-list labels)] [k (in-list colors)])
    (list-set r 1 k)))
(define (compile-profile parent deps original)
  (define-values (rows emit) (source parent deps original))
  (define kernel (lower-ribbons rows grammar roles 9 10 0))
  (define skeleton (ribbon-result-machine kernel))
  (define (api id) (dynamic-require (build-path parent "seed-shadow.rkt") id))
  (match-define (list (list _ q 'L f b)) (filter (lambda (r) (= (car r) 111)) roles))
  (define cells
    (append (map list '(1 0 -1) (paint-ray grammar f '(1 7 7)))
            (map list '(2) (paint-ray grammar b '(9)))))
  (define cold ((api 'synthesize-cold) skeleton 1 19 q 1 cells))
  (unless cold (error 'compile-profile "no complete paid initializer"))
  (printf "~a roles, ~a enabled edge cases, ~a hot slots, boot ~s in ~a ticks (~a nodes)\n"
          (length roles) (length (ribbon-result-witnesses kernel))
          (length (last skeleton)) ((api 'cold-result-added) cold)
          ((api 'cold-result-ticks) cold) ((api 'cold-result-nodes) cold))
  (values ((api 'cold-result-machine) cold) kernel rows emit))

(module+ main
  (match-define (list prev deps original dest) (vector->list (current-command-line-arguments)))
  (define-values (B kernel rows emit)
    (compile-profile (path->complete-path prev) (path->complete-path deps) original))
  (call-with-output-file (string-append dest ".raw") #:exists 'truncate
    (lambda (p) (void (write-bytes (emit B) p))))
  (call-with-output-file (string-append dest ".rktd") #:exists 'truncate
    (lambda (p) (writeln B p))))


