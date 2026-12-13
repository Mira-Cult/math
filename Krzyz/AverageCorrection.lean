module

public import Krzyz.CompareData

/-! # The correction obtained from the primitive formula

The mass identity gives integrability of the average of the central patch.
The primitive formula then separates the correction into three terms. On
the model interval the correction is zero, which bounds the periodic
function `F` by one via its maximum.
-/

open Set MeasureTheory Real Filter
open Krzyz.Profile (R R_pos)
@[expose] public section
noncomputable section
namespace Krzyz.Average.Test

variable {F ψ L : ℝ → ℝ} {l r x : ℝ}

private theorem periodic_bound {f : ℝ → ℝ} (hp : Function.Periodic f (2 * π))
    (hc : Continuous f) : ∃ M : ℝ, ∀ t, |f t| ≤ M := by
  obtain ⟨v, _, hv⟩ := (hp.compact_of_continuous two_pi_pos.ne' hc).exists_isMaxOn
    (range_nonempty f) continuous_abs.continuousOn
  exact ⟨|v|, fun t => hv (mem_range_self t)⟩

variable (h : Test F ψ L)
include h

theorem cont_F : Continuous F := by
  rw [show F = fun x => ψ x - cos x from funext h.eq]
  exact h.cont.sub continuous_cos

theorem period_F : Function.Periodic F (2 * π) := by
  intro t
  rw [h.eq, h.eq, h.period t, cos_add_two_pi]

theorem even_F : Function.Even F := by
  intro t
  rw [h.eq, h.eq, h.even t, cos_neg]

theorem central_pos (hx : x ∈ Ioo (-R) R) : 0 < ψ x :=
  (h.active x).mpr ⟨0, by simpa using hx⟩

theorem psi_sub_central_nonneg (x : ℝ) : 0 ≤ ψ x - central ψ x := by
  by_cases hx : x ∈ Ioo (-R) R
  · simp [central, hx]
  · simpa [central, hx] using h.nonneg x

private theorem integrable_central (hx : x ∈ Ioo l r) :
    IntegrableOn (fun t => density l r x t * central ψ t) (outside l r) := by
  obtain ⟨M, hM⟩ := periodic_bound h.period h.cont
  have hi := Regularity.integrable_mul (primitive_mass hx).2 h.cont hM
  have heq : (fun t => density l r x t * central ψ t) =
      (Ioo (-R) R).indicator (fun t => density l r x t * ψ t) := by
    funext t
    exact (indicator_mul_right _ (density l r x) ψ).symm
  rw [heq]
  exact hi.indicator measurableSet_Ioo

/-- Split the average of `F + central ψ` in the primitive formula. -/
theorem correction_eq (hx : x ∈ Ioo l r) :
    correction F ψ l r x = ψ x - central ψ x + H l r (central ψ) x +
      W l r x / π * ∫ t in Ioo l r, diff L l r x t := by
  obtain ⟨M, hM⟩ := periodic_bound h.period_F h.cont_F
  have hi := Regularity.integrable_mul (primitive_mass hx).2 h.cont_F hM
  have hs : H l r (fun t => F t + central ψ t) x = H l r F x + H l r (central ψ) x := by
    simp only [H, ite_eq_left hx, mul_add]
    exact integral_add hi (h.integrable_central hx)
  rw [← (h.formula hx).2, hs, correction]
  ring

private theorem ae_central_nonneg (hx : x ∈ Ioo l r) :
    0 ≤ᵐ[volume.restrict (outside l r)] (fun t => density l r x t * central ψ t) := by
  filter_upwards [Regularity.ae_exterior] with t ht
  apply mul_nonneg (Regularity.positive hx ht).le
  by_cases ht' : t ∈ Ioo (-R) R
  · simpa [central, ht'] using h.nonneg t
  · simp [central, ht']

theorem H_central_nonneg (hx : x ∈ Ioo l r) : 0 ≤ H l r (central ψ) x := by
  rw [H, ite_eq_left hx]
  exact integral_nonneg_of_ae (h.ae_central_nonneg hx)

/-- The average is strictly positive when the interval omits any open
portion of the central patch. -/
theorem H_central_pos (hx : x ∈ Ioo l r) (ho : l > -R ∨ r < R) :
    0 < H l r (central ψ) x := by
  have hne : (Ioo (-R) R ∩ outside l r).Nonempty := by
    have hR : -R < R := neg_lt_self R_pos
    rcases ho with hl | hr
    · obtain ⟨t, ht, ht'⟩ := exists_between (lt_min hR hl)
      exact ⟨t, ⟨ht, (lt_min_iff.mp ht').1⟩, Or.inl (lt_min_iff.mp ht').2⟩
    · obtain ⟨t, ht, ht'⟩ := exists_between (max_lt hR hr)
      exact ⟨t, ⟨(max_lt_iff.mp ht).1, ht'⟩, Or.inr (max_lt_iff.mp ht).2⟩
  have hop : IsOpen (Ioo (-R) R ∩ outside l r) :=
    isOpen_Ioo.inter (isOpen_Iio.union isOpen_Ioi)
  rw [H, ite_eq_left hx, setIntegral_pos_iff_support_of_nonneg_ae
    (h.ae_central_nonneg hx) (h.integrable_central hx)]
  refine (hop.measure_pos volume hne).trans_le (measure_mono ?_)
  rintro t ⟨ht, ht'⟩
  refine ⟨Function.mem_support.mpr ?_, ht'⟩
  exact (mul_pos (Regularity.positive hx ht')
    (show 0 < central ψ t by simpa [central, ht] using h.central_pos ht)).ne'

/-- The model interval has no exterior contribution from the central patch
and no interior contribution from the primitive. -/
theorem correction_model (hx : x ∈ Ioo (-R) R) : correction F ψ (-R) R x = 0 := by
  have hz : H (-R) R (central ψ) x = 0 := by
    rw [H, ite_eq_left hx]
    have he : (fun t => density (-R) R x t * central ψ t) =ᵐ[volume.restrict (outside (-R) R)]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [Regularity.ae_exterior] with t ht
      have ht' : t ∉ Ioo (-R) R := by
        intro hi
        rcases ht with hl | hr
        · exact hi.1.not_ge (le_of_lt hl)
        · exact hi.2.not_ge (le_of_lt hr)
      simp [central, ht']
    rw [integral_congr_ae he, integral_zero]
  have hD : (∫ t in Ioo (-R) R, diff L (-R) R x t) = 0 := by
    have he : EqOn (diff L (-R) R x) (fun _ => (0 : ℝ)) (Ioo (-R) R) := by
      intro t ht
      simp [diff, h.flat t (Ioo_subset_Icc_self ht), h.flat x (Ioo_subset_Icc_self hx)]
    rw [setIntegral_congr_fun measurableSet_Ioo he, integral_zero]
  rw [h.correction_eq hx, hz, hD]
  simp [central, hx]

/-- A maximum exceeding one would have to lie in a positive patch.
After translation the model identity would make the average exceed
that maximum. -/
theorem F_le_one (x : ℝ) : F x ≤ 1 := by
  obtain ⟨v, ⟨y, rfl⟩, hmax⟩ :=
    (h.period_F.compact_of_continuous two_pi_pos.ne' h.cont_F).exists_isMaxOn
      (range_nonempty F) continuous_id.continuousOn
  have hle (t : ℝ) : F t ≤ F y := hmax (mem_range_self t)
  refine (hle x).trans ?_
  by_contra! hy
  have hpos : 0 < ψ y := by linarith [h.eq y, neg_one_le_cos y]
  obtain ⟨k, hk⟩ := (h.active y).mp hpos
  have he := h.correction_model hk
  rw [correction, (h.period_F.int_mul k).sub_eq, (h.period.int_mul k).sub_eq] at he
  obtain ⟨M, hM⟩ := periodic_bound h.period_F h.cont_F
  have hH := H_le (-R) R h.cont_F hM hle (y - (k : ℝ) * (2 * π))
  linarith

end Krzyz.Average.Test
