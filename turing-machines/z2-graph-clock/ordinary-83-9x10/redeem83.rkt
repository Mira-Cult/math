#lang racket/base
(require racket/list racket/match "regular-ribbons.rkt"
         (prefix-in prev: (only-in "divider19.rkt" grammar roles source)))
(provide direct-stock grammar roles source compile-profile)

(define (direct-stock rows)
  ;; The logical program, before assigning any physical colors.
  ;; Burner control 112 crosses only stock cells and turns 7 into 2.
  ;; Refund control 10 now stops at 7 or 6, leaving either intact.
  ;; The warm leg still has its own original 8; it never needs a pivot 7.
  (define (edit a)
    (match a
      ['(112 7 8 R 4 #f) '((112 7 2 R 4 #f))]
      ['(6 8 7 R 7 #f) (list '(6 7 7 R 7 #f) a)]
      ['(10 7 2 R 4 #f) '((10 7 7 R 15 #f))]
      ['(10 8 8 R 15 #f) '()]
      ['(13 9 10 L 112 #f) '((13 9 0 L 17 #f))]
      ['(13 10 0 L 17 #f) '()]
      ['(13 12 4 L 10 #f) '((13 12 4 L 112 #f))]
      [_ (list a)]))
  (define result (append-map edit rows))
  (unless (and (= (length rows) 114) (= (length result) 113))
    (error 'direct-stock "unexpected source"))
  result)

;; These labels follow the stable order of divider19.rkt. Drop the
;; old unneeded nonwarm 8 and end-reservation 10. The remaining
;; warm mark shares ink 7 with the pivot. The X-copy and credit
;; loans may paint their internal 4 with physical blank; it is not
;; an end marker on those return rays.
(define (repaint G)
  (for/vector ([row (in-vector G)] [i (in-naturals)])
    (for/list ([e (in-list row)]
               #:unless (or (and (zero? i) (= (car e) 8))
                            (and (= i 2) (= (car e) 10))))
      (match (cons i e)
        ['(2 9 3 1) '(9 9 1)]
        ['(3 11 9 2) '(11 7 2)]
        [(list (or 13 21) 4 5 t) (list 4 0 t)]
        ['(2 12 7 2) '(12 3 2)]
        ['(4 8 6 0) '(8 7 0)]
        [(list (or 6 13 15 21 23) x 7 t) (list x 6 t)]
        [_ e]))))

(define grammar (repaint prev:grammar))
;; Winner from the fixed-ribbon role planner. No transition chart
;; is stored or read by this profile, and cold startup is re-solved.
(define colors '(1 2 3 4 5 5 4 0 6 7 8 6 0 4 2 7 8 8 8 8 6 1 7 7 7 7 8 8 8 8 0 0 0 0 3 3 3 3 2 2 2 2 7 7 7 7 8 8 8 8 3 3 5 4 5 3 6 3 3 3 8 3 3 5 5 3))
(define roles
  (for/list ([r (in-list prev:roles)] [k (in-list colors)])
    (list-set r 1 k)))
(define (source parent deps original)
  (define-values (rows emit) (prev:source parent deps original))
  (values (direct-stock rows) emit))

(define (compile-profile parent deps original)
  (define-values (rows emit) (source parent deps original))
  (define kernel (lower-ribbons rows grammar roles 9 10 0))
  (define skeleton (ribbon-result-machine kernel))
  (define (api id) (dynamic-require (build-path parent "seed-shadow.rkt") id))
  (match-define (list (list _ q 'L f b)) (filter (lambda (r) (= (car r) 111)) roles))
  (define cells
    (append (map list '(1 0 -1) (paint-ray grammar f '(1 7 7)))
            (map list '(2) (paint-ray grammar b '(9)))))
  (define cold ((api 'synthesize-cold) skeleton 1 75 q 1 cells))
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


