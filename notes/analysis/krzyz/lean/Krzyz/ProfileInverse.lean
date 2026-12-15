module

public import Krzyz.ProfileOrder
public import Krzyz.Radial
public import Krzyz.Matching

@[expose] public section
noncomputable section

open Set Complex
open scoped Real

namespace Krzyz.Profile

open Krzyz.Phase
open Krzyz.Slit (upper)

/-- The graph boundary trace is the boundary value of an Abel model inverse. -/
theorem exists_model_inverse (g : Graph atoms 1) :
    ∃ X : ℂ → ℂ, Abel.ModelInverse X ∧ ∀ t : ℝ, X t = g.X₀ t := by
  obtain ⟨X, hX⟩ := primary atoms g.hn
  let Y : ℂ → ℂ := Slit.extend X g.X₀
  have hY : Abel.ModelInverse Y := by
    refine ⟨g.extended_primary hX, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Slit.continuousOn_extend hX.1.continuousOn (g.X₀_approach hX)
    · intro q hq
      by_cases hpos : 0 < q.im
      · have hmem : q ∈ upper := by simpa [upper] using hpos
        change 0 ≤ (Slit.extend X g.X₀ q).im
        rw [Slit.extend_of_mem X g.X₀ hmem]
        exact ((hX.2 q hmem).1).le
      · have hzero : q.im = 0 := le_antisymm (le_of_not_gt hpos) hq
        have hreal : q = (q.re : ℂ) := Complex.ext rfl hzero
        change 0 ≤ (Slit.extend X g.X₀ q).im
        rw [hreal, Slit.extend_ofReal]
        simpa [Graph.X₀, graphPoint] using (g.nonneg (g.χ.symm q.re))
    · intro q hq
      by_cases hpos : 0 < q.im
      · have hmem : q ∈ upper := by simpa [upper] using hpos
        change Q atoms 1 (Slit.extend X g.X₀ q) = q
        rw [Slit.extend_of_mem X g.X₀ hmem]
        exact (hX.2 q hmem).2.1
      · have hzero : q.im = 0 := le_antisymm (le_of_not_gt hpos) hq
        have hreal : q = (q.re : ℂ) := Complex.ext rfl hzero
        change Q atoms 1 (Slit.extend X g.X₀ q) = q
        rw [hreal, Slit.extend_ofReal]
        exact g.X₀_value q.re
    · intro q hq
      by_cases hpos : 0 < q.im
      · have hmem : q ∈ upper := by simpa [upper] using hpos
        change RegularAt atoms 1 (Slit.extend X g.X₀ q)
        rw [Slit.extend_of_mem X g.X₀ hmem]
        have hXupper : 0 < (X q).im := by
          simpa [upper] using (hX.2 q hmem).1
        apply regular_nonreal atoms g.hn
        exact ne_of_gt hXupper
      · have hzero : q.im = 0 := le_antisymm (le_of_not_gt hpos) hq
        have hreal : q = (q.re : ℂ) := Complex.ext rfl hzero
        change RegularAt atoms 1 (Slit.extend X g.X₀ q)
        rw [hreal, Slit.extend_ofReal]
        exact g.X₀_regular q.re
    · have hsymm : g.χ.symm π = π := by
        apply g.χ.injective
        rw [g.χ.apply_symm_apply, chi_pi]
      have hreg : RegularAt atoms 1 π :=
        (Profile.regular_real_iff π).mpr (by norm_num [Real.cos_pi])
      have hslope : realSlope atoms 1 π ≤ 0 := by
        have hneg : realSlope atoms 1 π < 0 :=
          (Profile.realSlope_neg_iff hreg).mpr (by simp)
        exact hneg.le
      have hw : g.w π = 0 := (g.inactive π).mpr ⟨hreg, hslope⟩
      change Slit.extend X g.X₀ (π : ℂ) = (π : ℂ)
      rw [Slit.extend_ofReal]
      simp [Graph.X₀, hsymm, graphPoint, hw]
    · intro t ht
      have hzero : g.χ 0 = 0 := by
        have h : g.χ 0 = -g.χ 0 := by simpa using chi_odd g 0
        linarith
      have hleft : 0 ≤ g.χ.symm t := by
        have harg : g.χ 0 ≤ t := by simpa [hzero] using ht.1
        have h := g.χ.symm.monotone harg
        simpa using h
      have hright : g.χ.symm t ≤ π := by
        have harg : t ≤ g.χ π := by simpa [chi_pi] using ht.2
        have h := g.χ.symm.monotone harg
        simpa using h
      change (Slit.extend X g.X₀ t).re ∈ Icc 0 π
      simpa [Slit.extend_ofReal, Graph.X₀, graphPoint] using
        (show g.χ.symm t ∈ Icc 0 π from ⟨hleft, hright⟩)
  exact ⟨Y, hY, fun t => by simp [Y, Slit.extend_ofReal]⟩

/-- On [R, π], the first half of the gap to the right of the central model
interval, the inverse trace is real and satisfies the cotangent equation. -/
theorem X₀_gap (g : Graph atoms 1) {t : ℝ} (ht : t ∈ Icc R π) :
    (g.X₀ t).im = 0 ∧
      (g.X₀ t).re ∈ Icc (π / 2) π ∧
      t = (g.X₀ t).re + Real.cot ((g.X₀ t).re / 2) := by
  have hχ : π / 2 ≤ g.χ.symm t ∧ g.χ.symm t ≤ π := by
    constructor
    · have harg : g.χ (π / 2) ≤ t := by
        simpa [chi_pos_endpoint] using ht.1
      have h := g.χ.symm.monotone harg
      simpa using h
    · have harg : t ≤ g.χ π := by
        simpa [chi_pi] using ht.2
      have h := g.χ.symm.monotone harg
      simpa using h
  have hcos : Real.cos (g.χ.symm t) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le hχ.1 (by linarith [hχ.2])
  have hreg : RegularAt atoms 1 (g.χ.symm t) := by
    apply (Profile.regular_real_iff _).mpr
    intro heq
    rw [heq] at hcos
    norm_num at hcos
  have hslope : realSlope atoms 1 (g.χ.symm t) ≤ 0 := by
    by_contra h
    have hpos : 0 < realSlope atoms 1 (g.χ.symm t) := lt_of_not_ge h
    have hcpos := (Profile.realSlope_pos_iff hreg).mp hpos
    linarith
  have hw : g.w (g.χ.symm t) = 0 :=
    (g.inactive (g.χ.symm t)).mpr ⟨hreg, hslope⟩
  have him : (g.X₀ t).im = 0 := by simpa [Graph.X₀_im] using hw
  have hre : (g.X₀ t).re ∈ Icc (π / 2) π := by
    simpa [Graph.X₀, graphPoint] using hχ
  have hreal : g.X₀ t = (g.χ.symm t : ℂ) := Graph.X₀_real g him
  have hval := g.X₀_value t
  rw [hreal, Profile.Q_eq] at hval
  have hrealval := congrArg Complex.re hval
  have harg : (g.χ.symm t : ℂ) / 2 = ((g.χ.symm t / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg, ← ofReal_cot] at hrealval
  have hfinal : (g.χ.symm t) + Real.cot (g.χ.symm t / 2) = t := by
    simpa only [add_re, ofReal_re] using hrealval
  refine ⟨him, hre, ?_⟩
  simpa [Graph.X₀, graphPoint] using hfinal.symm

end Krzyz.Profile
end
