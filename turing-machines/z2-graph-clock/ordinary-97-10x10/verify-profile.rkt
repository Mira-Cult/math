#lang racket/base
(require racket/list racket/match racket/file "regular-ribbons.rkt" "seed-shadow.rkt")
(define (read-one p)
  (call-with-input-file p (lambda (in)
    (define v (read in))
    (unless (eof-object? (read in)) (error 'profile "trailing forms: ~a" p))
    v)))
(define (check yes reason) (unless yes (error 'profile "~a" reason)))
(match-define (list rows grammar roles hot) (read-one "profile.rktd"))
(define logical
  (for/list ([line (in-list (file->lines "logical-reference.raw"))]
             #:do [(match-define (list q r w d z p) (regexp-split #px" " line))
                   (define Q (string->number q))]
             #:when (or (< 0 Q 27) (<= 111 Q 113)))
    (list Q (string->number r) (string->number w)
          (match d ["1" 'R] ["-1" 'L])
          (string->number z) (match p ["PRE" 0] ["-" #f]))))
(define (row-id r) (+ (* 32 (first r)) (second r)))
(check (equal? (sort rows < #:key row-id) (sort logical < #:key row-id)) 'reference-rows)
(define issued (lower-ribbons rows grammar roles 10 10 0))
(check (and (= (vector-length grammar) 12)
            (= (for/sum ([g (in-vector grammar)]) (length g)) 74)
            (= (length roles) 35)
            (= (length (ribbon-result-witnesses issued)) 193)
            (equal? (ribbon-result-machine issued) hot)
            (= (length (last hot)) 96)) 'hot)
(match-define (list (list _ q 'L f b))
  (filter (lambda (r) (= (first r) 111)) roles))
(define cells
  (append (map list '(1 0 -1) (paint-ray grammar f '(1 7 7)))
          (map list '(2) (paint-ray grammar b '(9)))))
(define boot (synthesize-cold hot 1 27 q 1 cells))
(check (and boot (= (cold-result-ticks boot) 27) (= (cold-result-nodes boot) 1493)
            (equal? (cold-result-added boot) '((3 0 4 L 0 #f)))
            (equal? (cold-result-machine boot) (read-one "palette97.rktd"))) 'cold)
(check (not (synthesize-cold hot 0 27 q 1 cells)) 'zero-quota)
(define raw
  (apply string-append
         (for/list ([a (in-list (last (cold-result-machine boot)))])
           (match-define (list q r w d z p) a)
           (format "~a ~a ~a ~a ~a ~a\n" q r w (if (eq? d 'R) 1 -1) z
                   (if p "PRE" "-")))))
(check (equal? raw (file->string "palette97.raw")) 'exact-raw)
(displayln "exact profile: 114 logical rows; 193 cases; 96 hot arms + 1 paid startup")
