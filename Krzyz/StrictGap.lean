module

public import Krzyz.ReduceGap

/-! # Equality in the comparison on a periodic family of intervals

Normalize the left endpoint into the half-open period beginning at the left
edge of the model interval. A translated interval either meets the model
interval or lies in the closed gap before the next one.
-/

open Set Real
@[expose] public section
noncomputable section
namespace Krzyz.Average

variable {F ψ : ℝ → ℝ} {l r c R T : ℝ}

/-- Translating by a common period preserves equality throughout an interval. -/
theorem tight_add_period_iff (hpF : Function.Periodic F c) (hp : Function.Periodic ψ c)
    (l r : ℝ) :
    (∀ x ∈ Ioo (l + c) (r + c), F x + ψ x - H (l + c) (r + c) F x = 0) ↔
      ∀ x ∈ Ioo l r, F x + ψ x - H l r F x = 0 := by
  constructor
  · intro h x hx
    have heq := h (x + c) (by simpa using hx)
    rwa [comparison_add_period hpF hp] at heq
  · intro h x hx
    have hy : x - c ∈ Ioo l r := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simpa only [sub_add_cancel] using
      (comparison_add_period hpF hp l r (x - c)).trans (h (x - c) hy)

/-- One translate meets the open central patch or lies in the closed gap.
The endpoints of the gap can coincide with endpoints of the interval. -/
theorem exists_sub_period_patch_or_gap (hT : 0 < T) (hR : 0 < R) (hlr : l < r) :
    ∃ k : ℤ,
      (Ioo (l - (k : ℝ) * T) (r - (k : ℝ) * T) ∩ Ioo (-R) R).Nonempty ∨
        Ioo (l - (k : ℝ) * T) (r - (k : ℝ) * T) ⊆ Icc R (T - R) := by
  obtain ⟨k, hk, _⟩ := existsUnique_sub_zsmul_mem_Ico hT l (-R)
  rw [zsmul_eq_mul] at hk
  rcases lt_or_ge (l - (k : ℝ) * T) R with hleft | hleft
  · refine ⟨k, Or.inl ?_⟩
    rw [Ioo_inter_Ioo, nonempty_Ioo, max_eq_left hk.1]
    exact lt_min (sub_lt_sub_right hlr _) hleft
  rcases le_or_gt (r - (k : ℝ) * T) (T - R) with hright | hright
  · exact ⟨k, Or.inr fun _ hx => ⟨hleft.trans hx.1.le, hx.2.le.trans hright⟩⟩
  -- Crossing the next patch's left edge requires one extra translation.
  refine ⟨k + 1, Or.inl ?_⟩
  rw [Ioo_inter_Ioo, nonempty_Ioo, Int.cast_add, Int.cast_one, add_mul, one_mul]
  rw [max_eq_right (by linarith [hk.2])]
  exact lt_min (by linarith) (by linarith)

/-- The two strict local cases force any interval with equality everywhere
to be an integer translate of the model interval. -/
theorem match_of_tight
    (hpF : Function.Periodic F (2 * π)) (hp : Function.Periodic ψ (2 * π))
    (hint : ∀ a b : ℝ, a < b → (Ioo a b ∩ Ioo (-(1 + π / 2)) (1 + π / 2)).Nonempty →
      (a ≠ -(1 + π / 2) ∨ b ≠ 1 + π / 2) →
      ∃ x ∈ Ioo a b, 0 < F x + ψ x - H a b F x)
    (hgap : ∀ a b : ℝ, a < b → Ioo a b ⊆ Icc (1 + π / 2) (2 * π - (1 + π / 2)) →
      ∃ x ∈ Ioo a b, 0 < F x + ψ x - H a b F x)
    (hlr : l < r) (heq : ∀ x ∈ Ioo l r, F x + ψ x - H l r F x = 0) :
    ∃ k : ℤ, l = -(1 + π / 2) + (k : ℝ) * (2 * π) ∧
      r = 1 + π / 2 + (k : ℝ) * (2 * π) := by
  obtain ⟨k, hk⟩ := exists_sub_period_patch_or_gap two_pi_pos
    (show 0 < 1 + π / 2 by positivity) hlr
  let a := l - (k : ℝ) * (2 * π)
  let b := r - (k : ℝ) * (2 * π)
  have hab : a < b := sub_lt_sub_right hlr _
  have ht : ∀ x ∈ Ioo a b, F x + ψ x - H a b F x = 0 :=
    (tight_add_period_iff (hpF.int_mul k) (hp.int_mul k) a b).mp (by simpa [a, b] using heq)
  have hno : ¬ ∃ x ∈ Ioo a b, 0 < F x + ψ x - H a b F x := by
    rintro ⟨x, hx, hpos⟩
    exact hpos.ne (ht x hx).symm
  rcases hk with hi | hg
  · have he : a = -(1 + π / 2) ∧ b = 1 + π / 2 := by
      by_contra! hne
      apply hno
      apply hint a b hab hi
      tauto
    exact ⟨k, sub_eq_iff_eq_add.mp he.1, sub_eq_iff_eq_add.mp he.2⟩
  · exact (hno (hgap a b hab hg)).elim

end Krzyz.Average
