import PrimitiveDescent.Internal.PRDescentReviewContext
import PrimitiveDescent.Internal.PRDescentDiagram

/-! Numeric term folds do not introduce binders. The inherited parameter
    therefore stays fixed, including at nested sums and products. -/
namespace DescentReview.Q
open Z3Source Aperture.Batch Aperture.KB
open Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Code (E unary left right pair constant inc eqIf ltIf chooseZero one two pred
  hd tl sub add entry consCode iterate loop runTwo runIterate constEq)

structure NumFold where
  atom : E
  close : E

def NumFold.walk (f : NumFold) : Machine where
  enter :=
    let t := left (left arg)
    let d := right (left arg)
    let a := right arg
    ltIf t (constant 2) (out (via f.atom arg))
      (eqIf t (constant 2) (ask (pair d a) (pair (constant 0) (pair t (constant 0))))
        (ask (pair (left d) a) (pair (constant 1) (pair t (pair (right d) a)))))
  back :=
    let t := left (right (left arg))
    let v := right (right (left arg))
    let y := right arg
    chooseZero (left (left arg)) (out (via f.close (pair t (pair v y))))
      (ask v (pair (constant 0) (pair t y)))

def NumFold.read (f : NumFold) (a n : E) := run f.walk (four n) (pair n a)

structure NumFold.Valid (f : NumFold) (a : Nat) (R : NumTm → Nat) : Prop where
  var : ∀ i, unary f.atom (encode (num (.var i)) a) = R (.var i)
  zero : unary f.atom (encode (num .zero) a) = R .zero
  succ : ∀ t, unary f.close (requestCode 2 0 (R t)) = R (.succ t)
  add : ∀ t u, unary f.close (requestCode 3 (R t) (R u)) = R (.add t u)
  mul : ∀ t u, unary f.close (requestCode 4 (R t) (R u)) = R (.mul t u)

variable {f : NumFold} {a : Nat} {R : NumTm → Nat}
theorem NumFold.Valid.eval (e : f.Valid a R) (t : NumTm) :
    Eval f.walk (encode (num t) a) (R t) (fuel (num t)) := by
  induction t with
  | var i =>
    apply leaf
    have v := e.var i
    rw [num] at v ⊢
    simp (config:={decide:=true}) only [walk,clock_code,v]
  | zero =>
    apply leaf
    have v := e.zero
    rw [num] at v ⊢
    simp (config:={decide:=true}) only [walk,clock_code,v]
  | succ t h =>
    refine single (k:=encode 0 (encode 2 0)) ?_ h ?_ ?_
    · rw [num];simp (config:={decide:=true}) only [walk,clock_code]
    · have v := e.succ t
      unfold requestCode at v
      simp (config:={decide:=true}) only [walk,clock_code,v]
    · rw [num];simp only [fuel,spare];omega
  | add t u h k =>
    refine both (k:=encode 1 (encode 3 (encode (num u) a))) (l:=encode 0 (encode 3 (R t)))
      ?_ h ?_ k ?_ ?_
    · rw [num];simp (config:={decide:=true}) only [walk,clock_code]
    · simp (config:={decide:=true}) only [walk,clock_code]
    · have v := e.add t u
      unfold requestCode at v
      simp (config:={decide:=true}) only [walk,clock_code,v]
    · rw [num];simp only [fuel,spare];omega
  | mul t u h k =>
    refine both (k:=encode 1 (encode 4 (encode (num u) a))) (l:=encode 0 (encode 4 (R t)))
      ?_ h ?_ k ?_ ?_
    · rw [num];simp (config:={decide:=true}) only [walk,clock_code]
    · simp (config:={decide:=true}) only [walk,clock_code]
    · have v := e.mul t u
      unfold requestCode at v
      simp (config:={decide:=true}) only [walk,clock_code,v]
    · rw [num];simp only [fuel,spare];omega

theorem NumFold.Valid.spec (h : f.Valid a R) {u v : E} {z : Nat} {t : NumTm}
    (p : unary u z = a) (q : unary v z = num t) :
    unary (f.read u v) z = R t :=
  runSpec (h.eval t) (by simp only [clock_code,q]) (by simp only [clock_code,p,q])

open Aperture.Code (bit)
def wfN : NumFold where
  atom :=
    let c := right arg
    let v := right (left arg)
    let zero : E := constant 0
    let allow := allowed c zero
    chooseZero (left (left arg)) (andB allow (ltB v (depth c zero))) allow
  close :=
    let x := left (right arg)
    let y := right (right arg)
    eqIf (left arg) (constant 2) y (andB x y)

theorem wfN_ok (c : Ctx) : wfN.Valid (context c) (fun t => bit (t.wf c)) where
  var := by
    intro i
    simp (config:={decide:=true}) only [wfN,num,NumTm.wf,clock_code]
    apply andB_ok
    · exact allowed_ok (s:=.nat) (d:=c) (by simp only [clock_code]) (by rfl)
    · rw [ltB_ok,depth_ok (d:=c) (s:=.nat) (by simp only [clock_code]) (by rfl)]
      simp only [clock_code]
  zero := by
    simp (config:={decide:=true}) only [wfN,num,NumTm.wf,clock_code]
    exact allowed_ok (s:=.nat) (d:=c) (by simp only [clock_code]) (by rfl)
  succ := by intro t; simp (config:={decide:=true}) only [wfN,NumTm.wf,requestCode,clock_code]
  add := by
    intro t u
    simp (config:={decide:=true}) only [wfN,NumTm.wf,requestCode,clock_code]
    apply andB_ok <;> simp only [clock_code]
  mul := by
    intro t u
    simp (config:={decide:=true}) only [wfN,NumTm.wf,requestCode,clock_code]
    apply andB_ok <;> simp only [clock_code]

def numericClose :=
  let t := left arg
  eqIf t (constant 2) (pair t (right (right arg))) arg

def liftN : NumFold where
  atom :=
    let x := left arg
    let k := right arg
    let i := right x
    chooseZero (left x) (ltIf i k x (pair (constant 0) (inc i))) x
  close := numericClose

def substN : NumFold where
  atom :=
    let x := left arg
    let i := right x
    let k := left (right arg)
    let w := right (right arg)
    chooseZero (left x) (eqIf i k w (ltIf k i (pair (constant 0) (one pred i)) x)) x
  close := numericClose

theorem liftN_ok (k : Nat) : liftN.Valid k (fun x => num (x.lift k)) where
  var := by
    intro i
    by_cases h : k ≤ i
    · simp [liftN,num,NumTm.lift,h,clock_code,Nat.not_lt.mpr h]
    · simp [liftN,num,NumTm.lift,h,clock_code,Nat.lt_of_not_ge h]
  zero := by simp [liftN,num,NumTm.lift,clock_code]
  succ := by intro; simp [liftN,numericClose,num,NumTm.lift,requestCode,clock_code]
  add := by intros; simp [liftN,numericClose,num,NumTm.lift,requestCode,clock_code]
  mul := by intros; simp [liftN,numericClose,num,NumTm.lift,requestCode,clock_code]

theorem substN_ok (k : Nat) (w : NumTm) :
    substN.Valid (encode k (num w)) (fun x => num (NumTm.subst k w x)) where
  var := by
    intro i
    simp only [substN,num,NumTm.subst,clock_code,ite_true]
    split
    · rfl
    · split <;> rfl
  zero := by simp [substN,num,NumTm.subst,clock_code]
  succ := by intro; simp [substN,numericClose,num,NumTm.subst,requestCode,clock_code]
  add := by intros; simp [substN,numericClose,num,NumTm.subst,requestCode,clock_code]
  mul := by intros; simp [substN,numericClose,num,NumTm.subst,requestCode,clock_code]

#print axioms NumFold.Valid.spec
#print axioms wfN_ok
#print axioms liftN_ok
#print axioms substN_ok
end DescentReview.Q
