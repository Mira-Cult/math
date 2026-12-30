import OriginalSeedRecoder.Arithmetic.PRALoop

/-! Generic all-model one-unit extraction from a nonempty finite
withdrawal; the charge-≤3 Stock fragment is a special case. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockPaidStrip
open Bridge Code
variable {M : Type} [Ops M] [Model M]

def optional (step : PR 1) : PR 1 :=
  chooseZero (.proj 0) .zero (one step (one pred (.proj 0)))

def withdraw (step : PR 1) (n b : M) := run (optional step) n (S b)

theorem optional_zero (step : PR 1) :
    at1 (optional step) (Z : M) = Z := by
  unfold at1 optional
  rw [chooseE,Equations.proj]
  change cond Z (eval .zero (push Z Fin.elim0)) _ = Z
  rw [condZ,Equations.zero]

theorem optional_some (step : PR 1) (b : M) :
    at1 (optional step) (S b) = at1 step b := by
  unfold at1 optional
  rw [chooseE,Equations.proj]
  change cond (S b) _ (eval (one step (one pred (.proj 0))) (push (S b) Fin.elim0)) = _
  rw [condS,oneE,oneE,Equations.proj]
  change at1 step (P (S b)) = _
  rw [predS]
  rfl

theorem take_first (step : PR 1) (n b : M) :
    withdraw step (S n) b = run (optional step) n (at1 step b) := by
  unfold withdraw
  rw [← addZero n,← addSucc,runPlus,runS,runZ,optional_some,addZero]

/-- This is the exact arithmetic carry operation. The successor-marked
target cannot come from a failed unit, and the residual still reaches
that same target. No extra stock is issued. -/
theorem one_unit (step : PR 1) (n b c : M) (h : withdraw step (S n) b = S c) :
    at1 step b ≠ Z ∧ withdraw step n (P (at1 step b)) = S c := by
  rw [take_first] at h
  have u : at1 step b ≠ Z := by
    intro z
    rw [z,runStable (optional_zero step)] at h
    exact Equations.nz c h.symm
  refine ⟨u,?_⟩
  unfold withdraw
  rw [pos u]
  exact h

theorem from_positive (step : PR 1) (r b c : M)
    (rpos : r ≠ Z) (h : withdraw step r b = S c) :
    at1 step b ≠ Z ∧ withdraw step (P r) (P (at1 step b)) = S c := by
  rw [← pos rpos] at h
  exact one_unit step (P r) b c h

#print axioms one_unit
#print axioms from_positive
end Aperture.PRA.StockPaidStrip
