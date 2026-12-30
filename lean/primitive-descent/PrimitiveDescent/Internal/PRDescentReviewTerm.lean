import PrimitiveDescent.Internal.PRDescentReviewNum

/-! Well-formedness, lifting and substitution at a term of any sort. -/
namespace DescentReview.Q
open Z3Source Aperture.Batch Aperture.KB
open Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Code (E unary left right pair constant inc eqIf ltIf chooseZero one two pred
  hd tl sub add entry consCode iterate loop runTwo runIterate constEq)

open Aperture.Code (bit)
def wfT (c x : E) :=
  let tag := left x
  let d := right x
  chooseZero tag (wfN.read c d) (andB (allowed c tag) (ltB d (depth c tag)))

def has (c t x : E) := andB (wfT c x) (eqB (left x) t)

def liftT (s k x : E) :=
  let tag := left x
  let d := right x
  chooseZero tag (chooseZero s (pair tag (liftN.read k d)) x)
    (eqIf s tag (ltIf d k x (pair tag (inc d))) x)

def substT (s k w x : E) :=
  let tag := left x
  let d := right x
  chooseZero tag
    (chooseZero s (chooseZero (left w) (pair tag (substN.read (pair k (right w)) d)) x) x)
    (eqIf s tag (eqIf d k w (ltIf k d (pair tag (one pred d)) x)) x)

variable {c t x j w : E} {z k : Nat} {s : SortTy} {u v : Tm} {d : Ctx}

theorem wfT_ok (h : unary c z = context d) (e : unary x z = term u) :
    unary (wfT c x) z = bit (u.wf d) := by
  cases u with
  | num a =>
    have hv : unary (right x) z = num a := by simp only [clock_code,e,term]
    simp only [wfT,clock_code,e,term,ite_true,Tm.wf]
    exact (wfN_ok d).spec h hv
  | setVar s i =>
    have hs : unary (left x) z = (SortTy.set s).level := by
      simp only [clock_code,e,term,SortTy.level]
    simp only [wfT,clock_code,e,term,Nat.succ_ne_zero,ite_false,Tm.wf]
    apply andB_ok (allowed_ok h hs)
    rw [ltB_ok,depth_ok h hs]
    simp only [clock_code,e,term]

theorem has_ok (h : unary c z = context d) (a : unary t z = s.level)
    (e : unary x z = term u) : unary (has c t x) z = bit (u.has d s) := by
  have ty : unary (left x) z = u.ty.level := by
    cases u <;> simp only [clock_code,e,term,Tm.ty,SortTy.level]
  apply andB_ok (wfT_ok h e)
  simp only [eqB_ok,a,ty,sameLevel]

theorem liftT_ok (a : unary t z = s.level) (b : unary j z = k) (e : unary x z = term u) :
    unary (liftT t j x) z = term (u.lift s k) := by
  cases u with
  | num n =>
    cases s with
    | nat =>
      have v : unary (right x) z = num n := by simp only [clock_code,e,term]
      simp only [liftT,clock_code,a,e,term,SortTy.level,ite_true,Tm.lift]
      rw [(liftN_ok k).spec b v]
    | set s => simp [liftT,clock_code,a,e,term,SortTy.level,Tm.lift]
  | setVar q i =>
    have h : s.level = q.level+1 ↔ s = .set q := sameLevel (t:=.set q)
    simp only [liftT,clock_code,a,b,e,term,Nat.succ_ne_zero,ite_false,Tm.lift,h]
    by_cases hs : s = .set q <;> by_cases hi : k ≤ i <;>
      simp [hs,hi,← Nat.not_le] <;> rfl

theorem substT_ok (a : unary t z = s.level) (b : unary j z = k)
    (r : unary w z = term v) (e : unary x z = term u) :
    unary (substT t j w x) z = term (Tm.subst s k v u) := by
  cases u with
  | num n =>
    cases s with
    | nat =>
      cases v with
      | num m =>
        have hv : unary (right x) z = num n := by simp only [clock_code,e,term]
        have hw : unary (pair j (right w)) z = encode k (num m) := by
          simp only [clock_code,r,b,term]
        simp only [substT,clock_code,a,e,r,term,SortTy.level,ite_true,Tm.subst]
        rw [(substN_ok k m).spec hw hv]
      | setVar => simp [substT,clock_code,a,e,r,term,SortTy.level,Tm.subst]
    | set s => simp [substT,clock_code,a,e,term,SortTy.level,Tm.subst]
  | setVar q i =>
    have h : s.level = q.level+1 ↔ s = .set q := sameLevel (t:=.set q)
    simp only [substT,clock_code,a,b,e,r,term,Nat.succ_ne_zero,ite_false,Tm.subst,h]
    split <;> first | rfl | split <;> first | rfl | split <;> rfl

#print axioms has_ok
#print axioms liftT_ok
#print axioms substT_ok
end DescentReview.Q
