import PrimitiveDescent.Internal.PRDescentSymbols

namespace Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Batch
open Aperture.Code (E unary left right pair ltIf eqIf constant inc add one pred chooseZero
  sub consCode hd tl entry)
open Aperture.Graded.Raw (Wire Prog)
variable {g : Nat}

/-- Structural folds on formula codes. The inherited parameter changes
    at a quantifier, not under a connective. -/
structure Diagram where
  atom : E
  shift : E
  close : E

def Diagram.walk (P : Diagram) : Machine where
  enter :=
    let t := left (left arg)
    let v := right (left arg)
    let a := right arg
    ltIf t (constant 3) (out (via P.atom arg))
     (eqIf t (constant 3) (ask (pair v a) (pair (constant 0) (pair t (constant 0))))
      (ltIf t (constant 7)
        (ask (pair (left v) a) (pair (constant 1) (pair t (pair (right v) a))))
        (ask (pair (right v) (via P.shift (pair (left v) a))) (pair (constant 0) (pair t (left v))))))
  back :=
    let t := left (right (left arg))
    let v := right (right (left arg))
    let y := right arg
    chooseZero (left (left arg)) (out (via P.close (pair t (pair v y))))
      (ask v (pair (constant 0) (pair t y)))

def Diagram.read (P : Diagram) (a f : E) := run P.walk (four f) (pair f a)

open Z3Source
variable {A : Type}

def requestCode (t x y : Nat) := encode t (encode x y)

structure Diagram.Valid (P : Diagram) (env : A → Nat) (push : A → SortTy → A)
    (R : A → Fm → Nat) : Prop where
  shift : ∀ e (t : SortTy), unary P.shift (encode t.level (env e)) = env (push e t)
  onBot : ∀ e , unary P.atom (encode (form (.bot)) (env e)) = R e (.bot)
  onEq : ∀ e (t : SortTy) x y, unary P.atom (encode (form (.eq t x y)) (env e)) = R e (.eq t x y)
  onMem : ∀ e (t : SortTy) x y, unary P.atom (encode (form (.mem t x y)) (env e)) = R e (.mem t x y)
  onNeg : ∀ e a, unary P.close (requestCode 3 0 (R e a)) = R e (.neg a)
  onImp : ∀ e a b, unary P.close (requestCode 4 (R e a) (R e b)) = R e (.imp a b)
  onAnd : ∀ e a b, unary P.close (requestCode 5 (R e a) (R e b)) = R e (.and a b)
  onOr : ∀ e a b, unary P.close (requestCode 6 (R e a) (R e b)) = R e (.or a b)
  onAll : ∀ e (t : SortTy) a, unary P.close (requestCode 7 t.level (R (push e t) a)) = R e (.all t a)
  onEx : ∀ e (t : SortTy) a, unary P.close (requestCode 8 t.level (R (push e t) a)) = R e (.ex t a)

variable {P : Diagram} {env : A → Nat} {step : A → SortTy → A} {R : A → Fm → Nat}

theorem Diagram.Valid.eval (h : P.Valid env step R) (a : Fm) (e : A) :
    Eval P.walk (encode (form a) (env e)) (R e a) (fuel (form a)) := by
  induction a generalizing e with
  | bot =>
    apply leaf
    have q := h.onBot e
    rw [form] at q ⊢
    simp (config := { decide := true }) only [walk,clock_code,q]
  | eq t x y =>
    apply leaf
    have q := h.onEq e t x y
    rw [form] at q ⊢
    simp (config := { decide := true }) only [walk,clock_code,q]
  | mem t x y =>
    apply leaf
    have q := h.onMem e t x y
    rw [form] at q ⊢
    simp (config := { decide := true }) only [walk,clock_code,q]
  | neg a i =>
    refine single (k:=encode 0 (encode 3 0)) ?_ (i e) ?_ ?_
    · rw [form]
      simp (config := { decide := true }) only [walk,clock_code]
    · have q := h.onNeg e a
      unfold requestCode at q
      simp (config := { decide := true }) only [walk,clock_code,q]
    · rw [form];simp only [fuel,spare];omega
  | imp a b i j =>
    refine both (k:=encode 1 (encode 4 (encode (form b) (env e)))) (l:=encode 0 (encode 4 (R e a)))
      ?_ (i e) ?_ (j e) ?_ ?_
    · rw [form]
      simp (config := { decide := true }) only [walk,clock_code]
    · simp (config := { decide := true }) only [walk,clock_code]
    · have q := h.onImp e a b
      unfold requestCode at q
      simp (config := { decide := true }) only [walk,clock_code,q]
    · rw [form];simp only [fuel,spare];omega
  | and a b i j =>
    refine both (k:=encode 1 (encode 5 (encode (form b) (env e)))) (l:=encode 0 (encode 5 (R e a)))
      ?_ (i e) ?_ (j e) ?_ ?_
    · rw [form]
      simp (config := { decide := true }) only [walk,clock_code]
    · simp (config := { decide := true }) only [walk,clock_code]
    · have q := h.onAnd e a b
      unfold requestCode at q
      simp (config := { decide := true }) only [walk,clock_code,q]
    · rw [form];simp only [fuel,spare];omega
  | or a b i j =>
    refine both (k:=encode 1 (encode 6 (encode (form b) (env e)))) (l:=encode 0 (encode 6 (R e a)))
      ?_ (i e) ?_ (j e) ?_ ?_
    · rw [form]
      simp (config := { decide := true }) only [walk,clock_code]
    · simp (config := { decide := true }) only [walk,clock_code]
    · have q := h.onOr e a b
      unfold requestCode at q
      simp (config := { decide := true }) only [walk,clock_code,q]
    · rw [form];simp only [fuel,spare];omega
  | all t a i =>
    refine single (k:=encode 0 (encode 7 t.level)) ?_ (i (step e t)) ?_ ?_
    · rw [form]
      simp (config := { decide := true }) only [walk,clock_code,h.shift]
    · have q := h.onAll e t a
      unfold requestCode at q
      simp (config := { decide := true }) only [walk,clock_code,q]
    · rw [form];simp only [fuel,spare];omega
  | ex t a i =>
    refine single (k:=encode 0 (encode 8 t.level)) ?_ (i (step e t)) ?_ ?_
    · rw [form]
      simp (config := { decide := true }) only [walk,clock_code,h.shift]
    · have q := h.onEx e t a
      unfold requestCode at q
      simp (config := { decide := true }) only [walk,clock_code,q]
    · rw [form];simp only [fuel,spare];omega

theorem Diagram.Valid.spec (h : P.Valid env step R) {s : Nat} {u v : E} {e : A} {a : Fm}
    (p : unary u s = env e) (q : unary v s = form a) : unary (P.read u v) s = R e a :=
  runSpec (h.eval a e) (by simp only [clock_code,q]) (by simp only [clock_code,q,p])

#print axioms Diagram.Valid.spec

end Aperture.Graded.PrimitiveDescent.Walk