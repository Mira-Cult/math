module

public import Krzyz.CompareData

/-!
# The divided difference on the central interval

Reflection gives the left tail from the right tail. When the evaluation
point belongs to the central interval, flatness removes the entire central
part of the integral, including both endpoints.
-/

open MeasureTheory Set
open Krzyz.Profile (R)

@[expose] public section
noncomputable section
namespace Krzyz.Average.Test

variable {F ψ L : ℝ → ℝ} (h : Test F ψ L) {l r x : ℝ}
include h

/-- Left-tail positivity by reflecting the interval and the evaluation point. -/
theorem left (hxr : x < r) (h4 : x ≤ 4) (hR : -R < x) (hl : l < -R) :
    0 < ∫ t in Ioo l (-R), L t / ((t - x) * W l r t) := by
  have hp := h.tail (l := -r) (r := -l) (x := -x) (neg_lt_neg hxr)
    (neg_le_neg h4) (neg_lt.mp hR) (lt_neg.mp hl)
  rw [← integral_indicator measurableSet_Ioo] at hp ⊢
  rw [← integral_neg_eq_self]
  refine hp.trans_eq ?_
  congr 1
  funext t
  have hm : -t ∈ Ioo l (-R) ↔ t ∈ Ioo R (-l) := by
    rw [mem_Ioo, mem_Ioo, neg_lt_neg_iff, lt_neg, and_comm]
  have hw : W l r (-t) = W (-r) (-l) t := by
    unfold W
    congr 1
    ring
  simp only [indicator, hm, hw, h.odd t, show -t - x = -(t - -x) by ring, neg_mul,
    neg_div_neg_eq]

private theorem patch_split (hx : x ∈ Ioo l r) (hx' : x ∈ Ioo (-R) R) :
    (∫ t in Ioo l r, diff L l r x t) =
      (∫ t in Ioo l (-R), L t / ((t - x) * W l r t)) +
      ∫ t in Ioo R r, L t / ((t - x) * W l r t) := by
  have hL : Ioo l (-R) ⊆ Ioo l r :=
    fun _ ht => ⟨ht.1, ht.2.trans (hx'.1.trans hx.2)⟩
  have hR : Ioo R r ⊆ Ioo l r :=
    fun _ ht => ⟨(hx.1.trans hx'.2).trans ht.1, ht.2⟩
  have hd : Disjoint (Ioo l (-R)) (Ioo R r) := by
    refine disjoint_left.mpr fun t ht hm => ?_
    exact (ht.2.trans (hx'.1.trans hx'.2)).not_ge hm.1.le
  have hzero : L x = 0 := h.flat x (Ioo_subset_Icc_self hx')
  have hz : ∀ t ∈ Ioo l r \ (Ioo l (-R) ∪ Ioo R r), diff L l r x t = 0 := by
    intro t ht
    have hm : t ∈ Icc (-R) R :=
      ⟨le_of_not_gt fun hlt => ht.2 (Or.inl ⟨ht.1.1, hlt⟩),
       le_of_not_gt fun hrt => ht.2 (Or.inr ⟨hrt, ht.1.2⟩)⟩
    simp [diff, hzero, h.flat t hm]
  have hi := (h.formula hx).1
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
      (union_subset hL hR) hz,
    setIntegral_union hd measurableSet_Ioo (hi.mono_set hL) (hi.mono_set hR)]
  simp only [diff, hzero, sub_zero]

private theorem patch_sign (hx : x ∈ Ioo l r) (hx' : x ∈ Ioo (-R) R) :
    0 ≤ (∫ t in Ioo l r, diff L l r x t) ∧
    (l < -R ∨ R < r → 0 < ∫ t in Ioo l r, diff L l r x t) := by
  have h4 := Profile.R_lt_pi.trans Real.pi_lt_four
  have hleft := h.left (l := l) hx.2 (hx'.2.trans h4).le hx'.1
  have hright := h.tail (r := r) hx.1 ((neg_lt_neg h4).trans hx'.1).le hx'.2
  rw [h.patch_split hx hx']
  by_cases hl : l < -R
  · by_cases hr : R < r
    · have hp := add_pos (hleft hl) (hright hr)
      exact ⟨hp.le, fun _ => hp⟩
    · rw [Ioo_eq_empty hr, setIntegral_empty, add_zero]
      exact ⟨(hleft hl).le, fun _ => hleft hl⟩
  · rw [Ioo_eq_empty hl, setIntegral_empty, zero_add]
    by_cases hr : R < r
    · exact ⟨(hright hr).le, fun _ => hright hr⟩
    · rw [Ioo_eq_empty hr, setIntegral_empty]
      exact ⟨le_rfl, fun he => False.elim (he.elim hl hr)⟩

/-- On the central patch, the divided-difference integral is nonnegative. -/
theorem patch_nonneg (hx : x ∈ Ioo l r) (hx' : x ∈ Ioo (-R) R) :
    0 ≤ ∫ t in Ioo l r, diff L l r x t :=
  (h.patch_sign hx hx').1

/-- A nonempty exterior tail makes the integral strictly positive. -/
theorem patch_pos (hx : x ∈ Ioo l r) (hx' : x ∈ Ioo (-R) R) (he : l < -R ∨ R < r) :
    0 < ∫ t in Ioo l r, diff L l r x t :=
  (h.patch_sign hx hx').2 he

end Krzyz.Average.Test
