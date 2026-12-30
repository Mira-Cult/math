import OriginalSeedRecoder.Arithmetic.PRAOrder

/-! Raw substitution job budget. For both child and binder-carry opcodes,
the potential is independent of environments and filled-result size. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockWorkWeight
open Bridge Code
variable {M : Type} [Ops M] [Model M]

def twice (x : M) := x ⊕ₚ x
def job (x : M) := cond x O (twice x)
def afterBind (p : M) := S (job p)

theorem job_pos (x : M) (ok : x ≠ Z) : job x = twice x := condNZ ok _ _
theorem job_zero : job (Z : M) = O := condZ _ _

theorem twice_mono {a b : M} (h : a ≤ₚ b) : twice a ≤ₚ twice b :=
  leTrans (leAddRight h a) (leAddLeft b h)

theorem twiceS (a : M) : twice (S a) = S (S (twice a)) := by
  unfold twice
  rw [addS,addSucc]

theorem twice_add (a b : M) : twice a ⊕ₚ twice b = twice (a ⊕ₚ b) := by
  unfold twice
  calc
    (a ⊕ₚ a) ⊕ₚ (b ⊕ₚ b) = a ⊕ₚ (a ⊕ₚ (b ⊕ₚ b)) := addAssoc a a _
    _ = a ⊕ₚ ((a ⊕ₚ b) ⊕ₚ b) := congrArg (fun t => a ⊕ₚ t) (addAssoc a b b).symm
    _ = a ⊕ₚ ((b ⊕ₚ a) ⊕ₚ b) := congrArg (fun t => a ⊕ₚ (t ⊕ₚ b)) (addComm a b)
    _ = a ⊕ₚ (b ⊕ₚ (a ⊕ₚ b)) := congrArg (fun t => a ⊕ₚ t) (addAssoc b a b)
    _ = (a ⊕ₚ b) ⊕ₚ (a ⊕ₚ b) := (addAssoc a b _).symm

theorem weight_upper (x : M) : job x ≤ₚ S (twice x) := by
  by_cases z : x = Z
  · rw [z,job_zero,twice,addZ]
    exact leR _
  · rw [job_pos x z]
    exact leStep _

theorem weight_positive (x : M) : O ≤ₚ job x := by
  by_cases z : x = Z
  · rw [z,job_zero]
    exact leR _
  · rw [job_pos x z]
    have e : O ≤ₚ x := by rw [← pos z]; exact leSucc (leZ _)
    exact leTrans e (leParts _ _)

theorem key_nonzero {y x : M} (h : S y ≤ₚ x) : x ≠ Z := by
  intro z
  rw [z] at h
  exact noSuccZ _ h

theorem direct_budget {y x : M} (h : S y ≤ₚ x) : S (job y) ≤ₚ job x := by
  rw [job_pos x (key_nonzero h)]
  exact leTrans (leSucc (weight_upper y)) (twiceS y ▸ twice_mono h)

theorem fork_budget {y z x : M} (h : S (S (y ⊕ₚ z)) ≤ₚ x) :
    S (job y ⊕ₚ job z ⊕ₚ O) ≤ₚ job x := by
  rw [job_pos x (key_nonzero h)]
  have e : job y ⊕ₚ job z ≤ₚ S (twice y) ⊕ₚ S (twice z) :=
    leTrans (leAddRight (weight_upper y) _) (leAddLeft _ (weight_upper z))
  have r := leSucc (leAddRight e (O:M))
  have fit : S (S (twice y) ⊕ₚ S (twice z) ⊕ₚ O) = twice (S (S (y ⊕ₚ z))) := by
    rw [O,addS,addZ,addS,addSucc,twice_add,twiceS,twiceS]
  rw [fit] at r
  exact leTrans r (twice_mono h)

theorem unary_budget {y x : M} (h : S (S y) ≤ₚ x) :
    S (job y ⊕ₚ O) ≤ₚ job x := by
  have target : S (S (y ⊕ₚ Z)) ≤ₚ x := by rw [addZ]; exact h
  have q := fork_budget target
  rw [job_zero] at q
  exact leTrans (leSucc (leParts _ _)) q

theorem binding_budget {y z x : M} (h : S (S (y ⊕ₚ z)) ≤ₚ x) :
    S (job y ⊕ₚ afterBind z) ≤ₚ job x := by
  have q := fork_budget h
  rw [O,addS,addZ] at q
  rw [afterBind,addS]
  exact q

#print axioms direct_budget
#print axioms fork_budget
#print axioms binding_budget
end Aperture.PRA.StockWorkWeight
