import PrimitiveDescent.Internal.PRDescentComprehension
import PrimitiveDescent.Internal.PRDescentInduction
import PrimitiveDescent.Internal.PRDescentScan
import PrimitiveDescent.Internal.PRDescentSlotPorts

namespace Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Batch
open Aperture.Code (E unary left right pair ltIf eqIf constant inc add one pred chooseZero
  sub consCode hd tl entry)
open Aperture.Graded.Raw (Wire Prog)
variable {g : Nat}

open Aperture.KB (pack)
open Z3Source

def route (t : Nat) (d v : E) : E :=
  let n := nums v
  let a := ants v
  let b := succs v
  let l := level v
  let j := inc l
  let k := plus2 l
  let next := portsP (grade v) n
  let m := newL (left d) l
  let openQ := portsP (grade v) (newN (left d) l n)
  match t with
  | 3 => next (tl a) b l
  | 4 => next a (tl b) l
  | 5 => next (consCode (firstP a) a) b l
  | 6 => next a (consCode (firstP b) b) l
  | 7 => next (focusP d a) b l
  | 8 => next a (focusP d b) l
  | 9 => next a (consCode l b) j
  | 10 => next (tl a) (consCode (firstP a) b) l
  | 11 => next (consCode l a) (tl b) j
  | 12 => next (tl a) (consCode l b) j
  | 13 => next (consCode l a) (consCode j (tl b)) k
  | 14 => next (consCode l (tl a)) b k
  | 15 => next (consCode j (tl a)) b k
  | 16 => next a (consCode j (tl b)) k
  | 17 => next (consCode l (tl a)) b j
  | 18 => next a (consCode l (tl b)) k
  | 19 => next a (consCode j (tl b)) k
  | 20 => next (consCode l (tl a)) b j
  | 21 => openQ a (consCode m (tl b)) (inc m)
  | 22 => next a (consCode j (tl b)) k
  | 23 => openQ (consCode m (tl a)) b (inc m)
  | _ => v

def route2 (t : Nat) (v : E) : E :=
  let a := ants v
  let b := succs v
  let l := level v
  let next := portsP (grade v) (nums v)
  match t with
  | 9 => next (consCode l a) b (inc l)
  | 12 => next (consCode (inc l) (tl a)) b (plus2 l)
  | 16 => next a (consCode (plus2 l) (tl b)) (plus3 l)
  | 17 => next (consCode l (tl a)) b (inc l)
  | _ => v

def attach (t : Nat) (d p v x y : E) : E :=
  let G := grade v
  let n := nums v
  let a := ants v
  let b := succs v
  let l := level v
  let f := frontP l a
  let h := frontP l b
  let s := left d
  let A := left (right d)
  let w := right (right d)
  let m := markW G s (constant 0) A
  match t with
  | 1 => feed h f
  | 2 => f
  | 9 => feed (bind x) (bind y)
  | 11 => feed h (bind x)
  | 12 => feed (bind x) (bind (feed (bind y)
      (feed (frontP (inc l) a) (idx 0))))
  | 13 => feed h (bind (feed (right (hd (rs (scan p)))) (bind x)))
  | 14 | 15 => feed f (bind (bind x))
  | 16 => feed h (bind (feed (bind x) (bind (feed (bind y)
      (bind (feed (feed (idx 2) (idx 1)) (idx 0)))))))
  | 17 => feed (feed f (bind x)) (bind y)
  | 18 | 19 => feed h (bind (bind x))
  | 20 => feed (bind x) (applyP G n l w f m)
  | 21 => feed h (bind (feed (right (describe A)) (bind x)))
  | 22 => feed h (bind (feed (bind x) (applyP G n (inc l) w (idx 0) (notW m))))
  | 23 => feed f (bind (bind x))
  | 24 => feed h (compreP G s (right d) n l)
  | 25 => feed h extP
  | 26 => feed h (indP G)
  | 27 => feed h (reflP s l)
  | 28 => feed h (substP G s (right w) n l (firstP a) (entry a (constant 1)))
  | 29 => feed h (arithP l d)
  | _ => x

def emitter : Kit where
  first := fun t => route t (left (right (left arg))) (right arg)
  second := fun t => route2 t (right arg)
  finish := fun t =>
    let node := left (left arg)
    attach t (left (right node)) (left (right (right node))) (right (left arg))
      (left (right arg)) (right (right arg))

variable {t d p q a y z v b c : Nat}

theorem routeOpen
    (h : ∀ D V s, unary D s = d → unary V s = a → unary (route t D V) s = b) :
    unary (emitter.first t) (task t d p q a) = b := by
  apply h <;> simp only [task,node,clock_code]

theorem routeSide (h : ∀ V s, unary V s = a → unary (route2 t V) s = b) :
    unary (emitter.second t) (task t d p q a) = b := by
  apply h <;> simp only [task,clock_code]

theorem routeClose
    (h : ∀ D P V X Y s, unary D s = d → unary P s = p → unary V s = a →
      unary X s = y → unary Y s = z → unary (attach t D P V X Y) s = v) :
    unary (emitter.finish t) (joined (task t d p q a) y z) = v := by
  apply h <;> simp only [joined,task,node,clock_code]

theorem rightStable (g : Nat) {p : Pf} {c : Ctx} {l r : List Fm} {a : Fm} {x : E} {s : Nat}
    (e : infer c p = some ⟨l,a::r⟩) (h : unary x s = proof p) :
    Closed (g:=g) (right (hd (rs (scan x)))) s (Source.stability (Source.rightTop c p)) := by
  have i := scanSpec g e h
  apply stableClosed
  simp only [Source.rightTop,e,List.head?_cons,Option.getD_some,rs,snap,row,
    clock_code,i,List.map_cons,pack]

#print axioms rightStable

end Aperture.Graded.PrimitiveDescent.Walk