module

public import Krzyz.CompareData

/-!
# Sign of the divided-difference integral in a model gap

Monotonicity gives the pointwise sign from −R to the right endpoint
in the short-side case of §5. On the left tail, subtracting the positive
value at x can only increase the quotient since the denominator is
negative. The integral on an interval contained in a closed gap is
strictly positive, as witnessed by the open subinterval to the right of x.
-/

open MeasureTheory Real Set
open Krzyz.Profile (R)

@[expose] public section
noncomputable section
namespace Krzyz.Average.Test

variable {F ψ L : ℝ → ℝ} {l r x t : ℝ}

private lemma diff_nonneg_of_mono {A : Set ℝ} (hm : MonotoneOn L A)
    (hx : x ∈ A) (ht : t ∈ A) (hi : t ∈ Ioo l r) :
    0 ≤ diff L l r x t := by
  have hw := (Regularity.weight_pos hi).le
  rcases le_total x t with h | h
  · exact div_nonneg (sub_nonneg.mpr (hm hx ht h)) (mul_nonneg (sub_nonneg.mpr h) hw)
  · exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm ht hx h))
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hw)

variable (h : Test F ψ L)
include h

/-- The sign needed after reducing a negative minimum to a point in
the gap with the right endpoint less than 3/10 away. -/
theorem gap_nonneg
    (hleft : ∀ ⦃l r x : ℝ⦄, x < r → x ≤ 4 → -R < x → l < -R →
      0 < ∫ t in Ioo l (-R), L t / ((t - x) * W l r t))
    (hx : x ∈ Ioo l r) (hx' : x ∈ Ioo R (2 * π - R)) (hs : r < x + 3 / 10) :
    0 ≤ ∫ t in Ioo l r, diff L l r x t := by
  have hxn : -R < x := by linarith [hx'.1, Profile.R_pos]
  have hxr : x ≤ 2 * π - R + 3 / 10 := by linarith [hx'.2]
  have hm := Gap.monotoneOn_of_flat h.flat h.increasing
  have hrest (t : ℝ) (ht : t ∈ Ioo l r) (hn : -R ≤ t) : 0 ≤ diff L l r x t :=
    diff_nonneg_of_mono hm ⟨hxn.le, hxr⟩ ⟨hn, by linarith [ht.2, hx'.2]⟩ ht
  by_cases hl : l < -R
  · have hx4 : x ≤ 4 := by
      have hh := hx'.2
      unfold R at hh
      linarith [pi_lt_d2]
    have hp : 0 < L x := Gap.positive_in_gap
      (h.flat R ⟨by linarith [Profile.R_pos], le_rfl⟩) h.increasing ⟨hx'.1, hx'.2.le⟩
    let g (t : ℝ) := L t / ((t - x) * W l r t)
    have htail : 0 < ∫ t in Ioo l (-R), g t := hleft hx.2 hx4 hxn hl
    have hg : IntegrableOn g (Ioo l (-R)) := by
      by_contra hbad
      rw [integral_undef hbad] at htail
      exact (lt_irrefl _) htail
    have hi : IntegrableOn ((Ioo l (-R)).indicator g) (Ioo l r) :=
      ((integrable_indicator_iff measurableSet_Ioo).mpr hg).integrableOn
    have hsub : Ioo l (-R) ⊆ Ioo l r := Ioo_subset_Ioo_right (hxn.trans hx.2).le
    have hc : ∀ t ∈ Ioo l r, (Ioo l (-R)).indicator g t ≤ diff L l r x t := by
      intro t ht
      by_cases hlt : t < -R
      · rw [indicator_of_mem (show t ∈ Ioo l (-R) from ⟨ht.1, hlt⟩)]
        exact div_le_div_of_nonpos_of_le
          (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hlt.trans hxn).le)
            (Regularity.weight_pos ht).le) (sub_le_self _ hp.le)
      · rw [indicator_of_notMem (show t ∉ Ioo l (-R) from fun h => hlt h.2)]
        exact hrest t ht (le_of_not_gt hlt)
    have hle := setIntegral_mono_on hi (h.formula hx).1 measurableSet_Ioo hc
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub] at hle
    exact htail.le.trans hle
  · exact setIntegral_nonneg measurableSet_Ioo
      fun t ht => hrest t ht ((le_of_not_gt hl).trans ht.1.le)

/-- Strictness if the entire interval lies in the closed gap. -/
theorem gap_pos (hx : x ∈ Ioo l r) (hsub : Ioo l r ⊆ Icc R (2 * π - R)) :
    0 < ∫ t in Ioo l r, diff L l r x t := by
  have hi : StrictMonoOn L (Ioo l r) :=
    h.increasing.mono (hsub.trans (Icc_subset_Icc_right (by linarith)))
  have ha : 0 ≤ᵐ[volume.restrict (Ioo l r)] diff L l r x :=
    ae_restrict_of_forall_mem measurableSet_Ioo
      fun _ ht => diff_nonneg_of_mono hi.monotoneOn hx ht ht
  apply (setIntegral_pos_iff_support_of_nonneg_ae ha (h.formula hx).1).mpr
  refine lt_of_lt_of_le (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hx.2)) (measure_mono ?_)
  intro t ht
  have ht' : t ∈ Ioo l r := ⟨hx.1.trans ht.1, ht.2⟩
  have hp : 0 < diff L l r x t := div_pos (sub_pos.mpr (hi hx ht' ht.1))
    (mul_pos (sub_pos.mpr ht.1) (Regularity.weight_pos ht'))
  exact ⟨Function.mem_support.mpr hp.ne', ht'⟩

end Krzyz.Average.Test
