module

public import Krzyz.AverageCorrection
public import Krzyz.PatchSign
public import Krzyz.GapSign
public import Krzyz.StrictGap

/-! # Interval comparison and its equality case

The primitive formula and the tail inequality enter through `Test`. Combining
the signs on the model patch and gap with the reduction of a hypothetical
negative minimum gives (B) on every interval. The strict local signs determine
the intervals with equality everywhere.
-/

open MeasureTheory Real Set
open Krzyz.Profile (R)

@[expose] public section
noncomputable section
namespace Krzyz.Average.Test

variable {F ψ L : ℝ → ℝ} (h : Test F ψ L) {l r x : ℝ}
include h

private theorem of_diff_nonneg (hx : x ∈ Ioo l r)
    (hd : 0 ≤ ∫ t in Ioo l r, diff L l r x t) :
    0 ≤ correction F ψ l r x := by
  rw [h.correction_eq hx]
  exact add_nonneg (add_nonneg (h.psi_sub_central_nonneg x) (h.H_central_nonneg hx))
    (mul_nonneg (div_pos (Regularity.weight_pos hx) pi_pos).le hd)

private theorem of_diff_pos (hx : x ∈ Ioo l r)
    (hd : 0 < ∫ t in Ioo l r, diff L l r x t) :
    0 < correction F ψ l r x := by
  rw [h.correction_eq hx]
  exact add_pos_of_nonneg_of_pos (add_nonneg (h.psi_sub_central_nonneg x) (h.H_central_nonneg hx))
    (mul_pos (div_pos (Regularity.weight_pos hx) pi_pos) hd)

private theorem lower_on_patch (hx : x ∈ Ioo l r) (ha : 0 < ψ x) :
    0 ≤ correction F ψ l r x := by
  obtain ⟨k, hk⟩ := (h.active x).mp ha
  let c := (k : ℝ) * (2 * π)
  have ht : x - c ∈ Ioo (l - c) (r - c) := by simpa using hx
  have ht' := h.of_diff_nonneg ht (h.patch_nonneg ht hk)
  rw [correction, ← comparison_add_period (h.period_F.int_mul k).neg (h.period.int_mul k).neg]
  exact ht'

/-- Comparison (B) at every interior point of every real interval. -/
theorem lower (l r x : ℝ) (hx : x ∈ Ioo l r) : 0 ≤ correction F ψ l r x := by
  refine comparison_of_short_right (fun _ _ _ ht => (primitive_mass ht).2)
    h.eq h.cont h.nonneg h.even h.period h.active h.F_le_one
    (fun _ _ _ ht ha => h.lower_on_patch ht ha) ?_ l r x hx
  intro a b y hy hy' hs
  exact h.of_diff_nonneg hy (h.gap_nonneg (@Test.left _ _ _ h) hy hy' hs)

private theorem strict_on_patch (hx : x ∈ Ioo l r) (hx' : x ∈ Ioo (-R) R)
    (hne : l ≠ -R ∨ r ≠ R) : 0 < correction F ψ l r x := by
  by_cases ho : l > -R ∨ r < R
  · rw [h.correction_eq hx]
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos (h.psi_sub_central_nonneg x) (h.H_central_pos hx ho))
      (mul_nonneg (div_pos (Regularity.weight_pos hx) pi_pos).le (h.patch_nonneg hx hx'))
  · have ht : l < -R ∨ R < r := by
      rcases hne with hl | hr
      · exact Or.inl (lt_of_le_of_ne (le_of_not_gt (not_or.mp ho).1) hl)
      · exact Or.inr (lt_of_le_of_ne (le_of_not_gt (not_or.mp ho).2) hr.symm)
    exact h.of_diff_pos hx (h.patch_pos hx hx' ht)

/-- If comparison is an equality throughout a nonempty interval, this
interval must be an integer translate of the model interval. -/
theorem tight (hlr : l < r) (he : ∀ x ∈ Ioo l r, correction F ψ l r x = 0) :
    ∃ k : ℤ, l = -R + (k : ℝ) * (2 * π) ∧ r = R + (k : ℝ) * (2 * π) := by
  refine match_of_tight h.period_F h.period ?_ ?_ hlr he
  · rintro a b _ ⟨y, hy, hy'⟩ hne
    exact ⟨y, hy, h.strict_on_patch hy hy' hne⟩
  · intro a b hab hg
    obtain ⟨y, hy⟩ := nonempty_Ioo.mpr hab
    exact ⟨y, hy, h.of_diff_pos hy (h.gap_pos hy hg)⟩

/-- All translates realize equality, so the interval classification is exact. -/
theorem tight_iff (hlr : l < r) :
    (∀ x ∈ Ioo l r, correction F ψ l r x = 0) ↔
      ∃ k : ℤ, l = -R + (k : ℝ) * (2 * π) ∧ r = R + (k : ℝ) * (2 * π) := by
  refine ⟨h.tight hlr, ?_⟩
  rintro ⟨k, rfl, rfl⟩
  exact (tight_add_period_iff (h.period_F.int_mul k) (h.period.int_mul k) (-R) R).mpr
    (fun _ hx => h.correction_model hx)

/-- Strictness somewhere on every other nonempty interval. -/
theorem strict_somewhere (hlr : l < r)
    (hne : ¬ ∃ k : ℤ, l = -R + (k : ℝ) * (2 * π) ∧ r = R + (k : ℝ) * (2 * π)) :
    ∃ x ∈ Ioo l r, 0 < correction F ψ l r x := by
  by_contra! hn
  exact hne (h.tight hlr fun x hx => le_antisymm (hn x hx) (h.lower l r x hx))

end Krzyz.Average.Test
