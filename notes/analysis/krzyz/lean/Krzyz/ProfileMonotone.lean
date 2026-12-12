module

public import Krzyz.ProfilePrimitive
public import Krzyz.GapMonotone

/-!
# Increase of the model primitive through and beyond the gap

In the gap the real coordinate of the primary trace lies where cosine
is nonpositive. For the short continuation reflect the primary point
about π and use its boundary equation in the central interval. The
exterior root is supplied in both cases by the same slit branch.
-/

open Set Real
@[expose] public section
noncomputable section
namespace Krzyz.Profile

open Krzyz.Phase

variable {g : Graph atoms 1} {q : ℝ}

private lemma cos_primary_reflected (g : Graph atoms 1) (q : ℝ) :
    (Complex.cos (g.X₀ (2 * π - q))).re = (Complex.cos (g.X₀ q)).re := by
  rw [show 2 * π - q = -q + 2 * π by ring, X₀_translate, Complex.cos_add_two_pi, X₀_odd,
    Complex.cos_neg, Complex.cos_conj, Complex.conj_re]

private lemma cos_primary_half_gap (g : Graph atoms 1) (hq : q ∈ Icc R π) :
    (Complex.cos (g.X₀ q)).re ≤ 0 := by
  have hleft : π / 2 ≤ g.χ.symm q := by
    apply g.χ.le_iff_le.mp
    rw [chi_pos_endpoint, OrderIso.apply_symm_apply]
    exact hq.1
  have hright : g.χ.symm q ≤ π := by
    apply g.χ.le_iff_le.mp
    rw [chi_pi, OrderIso.apply_symm_apply]
    exact hq.2
  have hc : cos (g.χ.symm q) ≤ 0 :=
    cos_nonpos_of_pi_div_two_le_of_le hleft (by linarith [pi_pos])
  have heq : (g.X₀ q).re = g.χ.symm q := by simp [Graph.X₀, graphPoint]
  rw [Profile.cos_re, heq]
  exact mul_nonpos_of_nonpos_of_nonneg hc (cosh_pos _).le

private lemma cos_primary_gap (g : Graph atoms 1) (hq : q ∈ Ioo R (2 * π - R)) :
    (Complex.cos (g.X₀ q)).re ≤ 0 := by
  rcases le_total q π with h | h
  · exact cos_primary_half_gap g ⟨hq.1.le, h⟩
  rw [← cos_primary_reflected g q]
  exact cos_primary_half_gap g ⟨by linarith [hq.2], by linarith⟩

private lemma primary_near_endpoint (g : Graph atoms 1)
    (hq : q ∈ Ioo (2 * π - R) (2 * π - R + 3 / 10)) :
    (g.X₀ (2 * π - q)).re ∈ Icc 0 (π / 2) ∧ 0 < (g.X₀ (2 * π - q)).im := by
  have hu : 2 * π - q < R := by linarith [hq.1]
  have hl : 0 < 2 * π - q := by
    have hr : 3 / 10 < R := by unfold R; linarith [pi_pos]
    linarith [hq.2]
  have hz : g.χ 0 = 0 := by
    have h := chi_odd g 0
    rw [neg_zero] at h
    linarith
  constructor
  · have heq : (g.X₀ (2 * π - q)).re = g.χ.symm (2 * π - q) := by
      simp [Graph.X₀, graphPoint]
    rw [heq]
    constructor
    · apply g.χ.le_iff_le.mp
      rw [hz, OrderIso.apply_symm_apply]
      exact hl.le
    · apply g.χ.le_iff_le.mp
      rw [chi_pos_endpoint, OrderIso.apply_symm_apply]
      exact hu.le
  · apply (X₀_im_pos_iff g _).mpr
    refine ⟨0, ?_⟩
    rw [Int.cast_zero, zero_mul, sub_zero]
    exact ⟨by linarith [R_pos], hu⟩

variable (s : g.SlitData (-(π / 2)) 0 (π / 2) 0)

private lemma derivative_right (hq : R < q) :
    deriv (L s) q = (1 - (Complex.cos (g.X₀ q)).re) / exp 1 -
      (1 - cos (s.Z q).re) / exp 1 := by
  rw [(hasDerivAt_L_right s hq).deriv]
  ring

/-- The exact monotonicity input to the model comparison test. -/
theorem L_increasing : StrictMonoOn (L s) (Icc R (2 * π - R + 3 / 10)) := by
  apply Gap.strictMonoOn_of_branches (L_continuous s).continuousOn
  · intro q hq
    refine ⟨(1 - (Complex.cos (g.X₀ q)).re) / exp 1, (s.Z q).re, ?_,
      (Z_right s hq.1).2.1, derivative_right s hq.1⟩
    exact div_le_div_of_nonneg_right (by linarith [cos_primary_gap g hq]) (exp_pos _).le
  · intro q hq
    have hr : R < q := by linarith [hq.1, R_lt_pi]
    obtain ⟨hrx, hix⟩ := primary_near_endpoint g hq
    obtain ⟨_, hξ, hroot⟩ := Z_right s hr
    refine ⟨g.X₀ (2 * π - q), (s.Z q).re, hrx, hix, g.X₀_value _, hξ, hroot, ?_⟩
    rw [cos_primary_reflected, derivative_right s hr]

end Krzyz.Profile
