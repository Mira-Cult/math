import ArithmeticCoding.Primitive
import PRALogic.Model
import GradedClocks.Internal.AperturePrimitive
import GradedClocks.Internal.ApertureBatch
import GradedClocks.Internal.AperturePointers
import GradedClocks.Internal.AperturePR
import GradedClocks.Internal.ApertureBridge
import GradedClocks.Internal.ApertureWord
import GradedClocks.Internal.ApertureKBAdapter
import GradedClocks.Internal.ApertureKB
import GradedClocks.Internal.ApertureHistoryAdapter
import GradedClocks.Internal.ApertureHistory
import GradedClocks.Internal.ApertureCompare
import GradedClocks.Internal.ApertureRecognizer
import ArithmeticCoding.Numeric
import PRALogic.ModelArithmetic
namespace Aperture.PRA
open Bridge Code
variable {M : Type} [Ops M] [Model M]

def LEq (x y : M) := x ⊖ₚ y = Z
def LTh (x y : M) := LEq (S x) y
infix:50 " ≤ₚ " => LEq
infix:50 " <ₚ " => LTh

theorem subZero (x : M) : Z ⊖ₚ x = Z := by
  refine Model.induction (fun i : M => Z ⊖ₚ i = Z) (by pra_matrix) (subZ _) ?_ x
  intro i h
  rw [subS,h,predZ]

theorem subSS (x y : M) : S x ⊖ₚ S y = x ⊖ₚ y := by
  refine Model.induction (fun i => S x ⊖ₚ S i = x ⊖ₚ i) (by pra_matrix) ?_ ?_ y
  · rw [subS,subZ,predS,subZ]
  · intro i h
    rw [subS,h,subS]

theorem subSelf (x : M) : x ⊖ₚ x = Z := by
  refine Model.induction (fun i : M => i ⊖ₚ i = Z) (by pra_matrix) (subZ _) ?_ x
  intro i h
  rw [subSS,h]

theorem subAdd (x y z : M) : x ⊖ₚ (y ⊕ₚ z) = x ⊖ₚ y ⊖ₚ z := by
  refine Model.induction (fun i => x ⊖ₚ (y ⊕ₚ i) = x ⊖ₚ y ⊖ₚ i) (by pra_matrix) ?_ ?_ z
  · rw [addZ,subZ]
  · intro i h
    rw [addS,subS,h,subS]

theorem cancelRight (x y : M) : x ⊕ₚ y ⊖ₚ y = x := by
  refine Model.induction (fun i => x ⊕ₚ i ⊖ₚ i = x) (by pra_matrix) ?_ ?_ y
  · rw [addZ,subZ]
  · intro i h
    rw [addS,subSS,h]

theorem cancelLeft (x y : M) : x ⊕ₚ y ⊖ₚ x = y := by rw [addComm,cancelRight]

theorem addBack (x y : M) : x ⊖ₚ y ≠ Z → (x ⊖ₚ y) ⊕ₚ y = x := by
  refine Model.induction (fun i => x ⊖ₚ i ≠ Z → (x ⊖ₚ i) ⊕ₚ i = x) (by pra_matrix) ?_ ?_ y
  · intro _
    rw [addZ,subZ]
  · intro i ih h
    have ne : x ⊖ₚ i ≠ Z := by
      intro e
      exact h (by rw [subS,e,predZ])
    rw [subS,addS,← addSucc,pos ne,ih ne]

theorem invSub (x y : M) : x ≤ₚ y → x ⊕ₚ (y ⊖ₚ x) = y := by
  refine Model.induction (fun i => x ≤ₚ i → x ⊕ₚ (i ⊖ₚ x) = i) (by pra_matrix) ?_ ?_ y
  · intro h
    unfold LEq at h
    rw [subZ] at h
    rw [h,subZ,addZ]
  · intro i h u
    unfold LEq at u
    rw [subS] at u
    by_cases v : x ⊖ₚ i = Z
    · have e := h v
      have t : S i = x ⊕ₚ S (i ⊖ₚ x) := by rw [addS,e]
      conv => lhs; rw [t,cancelLeft]
      exact t.symm
    · have r := pos v
      rw [u] at r
      have e : x = S i := by
        have t := addBack x i v
        rw [← r,addSucc,addZero] at t
        exact t.symm
      rw [e,subSelf,addZ]

variable {x y z : M} {k : Nat}

theorem leZ (x : M) : Z ≤ₚ x := subZero _
theorem leR (x : M) : x ≤ₚ x := subSelf _
theorem leParts (x y : M) : x ≤ₚ x ⊕ₚ y := by
  unfold LEq; rw [subAdd,subSelf,subZero]
theorem leParts' (x y : M) : y ≤ₚ x ⊕ₚ y := by rw [addComm]; exact leParts _ _
theorem leStep (x : M) : x ≤ₚ S x := by unfold LEq; rw [subS,subSelf,predZ]
theorem leSucc (h : x ≤ₚ y) : S x ≤ₚ S y := by unfold LEq; rw [subSS]; exact h
theorem lePred (h : S x ≤ₚ S y) : x ≤ₚ y := by unfold LEq at h; rw [subSS] at h; exact h
theorem leTrans (h : x ≤ₚ y) (t : y ≤ₚ z) : x ≤ₚ z := by
  have e := invSub _ _ t
  unfold LEq
  conv => lhs; rhs; rw [← e]
  rw [subAdd,show x ⊖ₚ y = Z from h,subZero]
theorem noSuccZ (x : M) : ¬ S x ≤ₚ Z := by
  unfold LEq; rw [subZ]; exact Equations.nz _
theorem notLT (x : M) : ¬ x <ₚ x := by
  intro h
  have e : S Z ⊕ₚ x = S x := by rw [addSucc,addZero]
  unfold LTh LEq at h
  rw [← e,cancelRight] at h
  exact Equations.nz _ h
theorem ltNe (h : x <ₚ y) : x ≠ y := fun e => notLT _ (e ▸ h)
theorem leAddRight (h : x ≤ₚ y) (c : M) : x ⊕ₚ c ≤ₚ y ⊕ₚ c := by
  refine Model.induction (fun i => x ⊕ₚ i ≤ₚ y ⊕ₚ i) (by pra_matrix) ?_ ?_ c
  · rw [addZ,addZ]; exact h
  · intro i ih; rw [addS,addS]; exact leSucc ih
theorem leAddLeft (c : M) (h : x ≤ₚ y) : c ⊕ₚ x ≤ₚ c ⊕ₚ y := by
  rw [addComm c x,addComm c y]
  exact leAddRight h c
theorem ltOrEq (h : x ≤ₚ y) : x <ₚ y ∨ x = y := by
  by_cases e : y ⊖ₚ x = Z
  · have t := invSub _ _ h
    rw [e,addZ] at t
    exact .inr t
  · have t := invSub _ _ h
    rw [← pos e,addS,← addSucc] at t
    exact .inl (show S x ≤ₚ y from t ▸ leParts (S x) (P (y ⊖ₚ x)))
theorem ltDiff (h : x <ₚ y) : y ⊖ₚ x = S (y ⊖ₚ S x) := by
  have ne : y ⊖ₚ x ≠ Z := by
    intro e
    have t := invSub x y (leTrans (leStep _) h)
    rw [e,addZ] at t
    exact ltNe h t
  rw [subS,pos ne]
theorem eqIfSame (x y u v : PR k) (a : Fin k → M) (h : eval x a = eval y a) :
    eval (eqIf x y u v) a = eval u a := by
  rw [eqIf,chooseE,addE,subE,subE,h,subSelf,addZ,condZ]
theorem eqIfDiff (x y u v : PR k) (a : Fin k → M) (h : eval x a ≠ eval y a) :
    eval (eqIf x y u v) a = eval v a := by
  rw [eqIf,chooseE,addE,subE,subE]
  refine condNZ ?_ _ _
  intro e
  have h₁ : eval x a ≤ₚ eval y a := by
    have t := leParts (eval x a ⊖ₚ eval y a) (eval y a ⊖ₚ eval x a)
    rw [e,LEq,subZ] at t; exact t
  have t := leParts' (eval x a ⊖ₚ eval y a) (eval y a ⊖ₚ eval x a)
  rw [e,LEq,subZ] at t
  have w := invSub _ _ h₁
  rw [t,addZ] at w
  exact h w

end Aperture.PRA
