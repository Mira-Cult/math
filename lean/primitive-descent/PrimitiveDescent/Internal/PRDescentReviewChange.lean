import PrimitiveDescent.Internal.PRDescentReviewTerm

/-! Explicit diagrams for lifting and substitution. Substitution under any binder
    lifts the replacement, even when the de Bruijn index is unchanged. -/
namespace DescentReview.Q
open Z3Source Aperture.Batch Aperture.KB
open Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Code (E unary left right pair constant inc eqIf ltIf chooseZero one two pred
  hd tl sub add entry consCode iterate loop runTwo runIterate constEq)

open Aperture.Code (bit)
def change (shift : E) (f : E → E → E) : Diagram where
  shift := shift
  atom :=
    let t := left (left arg)
    let s := left (right (left arg))
    let x := left (right (right (left arg)))
    let y := right (right (right (left arg)))
    let a := right arg
    chooseZero t (left arg) (pair t (pair s (pair (f a x) (f a y))))
  close := eqIf (left arg) (constant 3) (pair (left arg) (right (right arg))) arg

def shiftIndex (s j t : E) := eqIf s t (inc j) j
theorem shift_ok {s j t : E} {z k : Nat} {a b : SortTy}
    (u : unary s z = a.level) (v : unary j z = k) (w : unary t z = b.level) :
    unary (shiftIndex s j t) z = under a b k := by simp only [shiftIndex,clock_code,u,v,w,sameLevel,under]

def liftF := change
  (let s := left (right arg)
   pair s (shiftIndex s (right (right arg)) (left arg)))
  (fun a x => liftT (left a) (right a) x)

def liftArg (a : SortTy × Nat) := encode a.1.level a.2
def liftUnder (a : SortTy × Nat) (t : SortTy) := (a.1,under a.1 t a.2)
theorem liftF_ok : liftF.Valid liftArg liftUnder (fun e f => form (f.lift e.1 e.2)) := by
  constructor
  · intro e t
    simp only [liftF,change,clock_code,liftArg,liftUnder]
    exact congrArg (encode _) (shift_ok (by simp only [clock_code]) (by simp only [clock_code]) (by simp only [clock_code]))
  · intro e; simp only [liftF,change,clock_code,form,Fm.lift,ite_true]
  · intro e s x y
    simp (config:={decide:=true}) only [liftF,change,clock_code,form,Fm.lift,liftArg]
    congr 3
    all_goals exact liftT_ok (by simp only [clock_code]) (by simp only [clock_code]) (by simp only [clock_code])
  · intro e s x y
    simp (config:={decide:=true}) only [liftF,change,clock_code,form,Fm.lift,liftArg]
    congr 3
    all_goals exact liftT_ok (by simp only [clock_code]) (by simp only [clock_code]) (by simp only [clock_code])
  all_goals intros; simp (config:={decide:=true}) only [liftF,change,clock_code,form,Fm.lift,requestCode,liftUnder]

def substF := change
  (let s := left (right arg)
   let k := left (right (right arg))
   let w := right (right (right arg))
   pair s (pair (shiftIndex s k (left arg)) (liftT (left arg) (constant 0) w)))
  (fun a x => substT (left a) (left (right a)) (right (right a)) x)

def subArg (a : SortTy × Nat × Tm) := encode a.1.level (encode a.2.1 (term a.2.2))
def subUnder (a : SortTy × Nat × Tm) (t : SortTy) :=
  (a.1,under a.1 t a.2.1,a.2.2.lift t 0)
theorem substF_ok : substF.Valid subArg subUnder (fun e f => form (f.subst e.1 e.2.1 e.2.2)) := by
  constructor
  · intro e t
    simp only [substF,change,clock_code,subArg,subUnder]
    congr 2
    · exact shift_ok (by simp only [clock_code]) (by simp only [clock_code]) (by simp only [clock_code])
    · exact liftT_ok (by simp only [clock_code]) (by simp only [clock_code]) (by simp only [clock_code])
  · intro e; simp only [substF,change,clock_code,form,Fm.subst,ite_true]
  · intro e s x y
    simp (config:={decide:=true}) only [substF,change,clock_code,form,Fm.subst,subArg]
    congr 3
    all_goals exact substT_ok (by simp only [clock_code]) (by simp only [clock_code]) (by simp only [clock_code]) (by simp only [clock_code])
  · intro e s x y
    simp (config:={decide:=true}) only [substF,change,clock_code,form,Fm.subst,subArg]
    congr 3
    all_goals exact substT_ok (by simp only [clock_code]) (by simp only [clock_code]) (by simp only [clock_code]) (by simp only [clock_code])
  all_goals intros; simp (config:={decide:=true}) only [substF,change,clock_code,form,Fm.subst,requestCode,subUnder]

def lift (s k x : E) := liftF.read (pair s k) x
def subst (s k w x : E) := substF.read (pair s (pair k w)) x

variable {s j w x : E} {z k : Nat} {t : SortTy} {u : Tm} {a : Fm}
theorem lift_ok (h : unary s z = t.level) (b : unary j z = k) (e : unary x z = form a) :
    unary (lift s j x) z = form (a.lift t k) :=
  liftF_ok.spec (e:=(t,k)) (by simp only [clock_code,h,b,liftArg]) e
theorem subst_ok (h : unary s z = t.level) (b : unary j z = k) (v : unary w z = term u)
    (e : unary x z = form a) : unary (subst s j w x) z = form (a.subst t k u) :=
  substF_ok.spec (e:=(t,k,u)) (by simp only [clock_code,h,b,v,subArg]) e
#print axioms lift_ok
#print axioms subst_ok
end DescentReview.Q
