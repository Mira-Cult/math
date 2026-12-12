module

public import Krzyz.GapProfile
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Order.Monotone.Union

/-!
# The monotonicity interval used in the comparison of §5

The derivative is tested separately in the open gap and its right-hand
continuation. The two strict monotonicity results glue by continuity, so
no derivative at the meeting point is needed.
-/

open Set Real
@[expose] public section
noncomputable section
namespace Krzyz.Gap

open Krzyz.Profile (R)

variable {L : ℝ → ℝ}

/-- Strict increase from the model endpoint through the gap and for a
further 3/10. The first derivative formula uses the lower bound on A*.
The second uses the primary point reflected about π. -/
theorem strictMonoOn_of_branches
    (hc : ContinuousOn L (Icc R (2 * π - R + 3 / 10)))
    (hgap : ∀ q ∈ Ioo R (2 * π - R), ∃ A ξ : ℝ, 1 / exp 1 ≤ A ∧
      ξ ∈ Ioo 0 (π / 2) ∧ deriv L q = A - (1 - cos ξ) / exp 1)
    (hnext : ∀ q ∈ Ioo (2 * π - R) (2 * π - R + 3 / 10), ∃ (z : ℂ) (ξ : ℝ),
      z.re ∈ Icc 0 (π / 2) ∧ 0 < z.im ∧ Phase.Q Profile.atoms 1 z = ((2 * π - q : ℝ) : ℂ) ∧
      ξ ∈ Ioo 0 (π / 2) ∧ q = ξ + cot (ξ / 2) ∧
      deriv L q = (1 - (Complex.cos z).re) / exp 1 - (1 - cos ξ) / exp 1) :
    StrictMonoOn L (Icc R (2 * π - R + 3 / 10)) := by
  have ha : R ≤ 2 * π - R := by linarith [Profile.R_lt_pi]
  have hb : 2 * π - R ≤ 2 * π - R + 3 / 10 := by linarith
  have h₁ : StrictMonoOn L (Icc R (2 * π - R)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hc.mono (Icc_subset_Icc_right hb))
    rw [interior_Icc]
    intro q hq
    obtain ⟨_, _, hA, hξ, he⟩ := hgap q hq
    rw [he]
    exact slope_in_gap hA hξ
  have h₂ : StrictMonoOn L (Icc (2 * π - R) (2 * π - R + 3 / 10)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hc.mono (Icc_subset_Icc_left ha))
    rw [interior_Icc]
    intro q hq
    obtain ⟨_, _, hx, hy, hz, hξ, hroot, he⟩ := hnext q hq
    rw [he]
    exact slope_of_boundary (Ioo_subset_Icc_self hq) hx hy hz hξ hroot
  rw [← Icc_union_Icc_eq_Icc ha hb]
  exact h₁.union h₂ (isGreatest_Icc ha) (isLeast_Icc hb)

/-- Extend by the zero portion on the central model interval. -/
theorem monotoneOn_of_flat
    (hflat : ∀ q ∈ Icc (-R) R, L q = 0)
    (hinc : StrictMonoOn L (Icc R (2 * π - R + 3 / 10))) :
    MonotoneOn L (Icc (-R) (2 * π - R + 3 / 10)) := by
  have ha : -R ≤ R := by linarith [Profile.R_pos]
  have hb : R ≤ 2 * π - R + 3 / 10 := by linarith [Profile.R_lt_pi]
  have h₁ : MonotoneOn L (Icc (-R) R) := by
    intro x hx y hy _
    rw [hflat x hx, hflat y hy]
  rw [← Icc_union_Icc_eq_Icc ha hb]
  exact h₁.union_right hinc.monotoneOn (isGreatest_Icc ha) (isLeast_Icc hb)

/-- Positivity on the gap for the remaining left-tail term. -/
theorem positive_in_gap {x : ℝ} (hflat : L R = 0)
    (hinc : StrictMonoOn L (Icc R (2 * π - R + 3 / 10))) (hx : x ∈ Ioc R (2 * π - R)) :
    0 < L x := by
  have hb : R ≤ 2 * π - R + 3 / 10 := by linarith [Profile.R_lt_pi]
  rw [← hflat]
  exact hinc ⟨le_rfl, hb⟩ ⟨hx.1.le, by linarith [hx.2]⟩ hx.1

end Krzyz.Gap
