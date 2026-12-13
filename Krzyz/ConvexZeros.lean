module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Tactic

@[expose] public section

namespace Krzyz.Phase

open Set

private lemma strictConvex_ordered_zeros {a b : ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ (Ioo a b) f) {x y z : ℝ}
    (hx : x ∈ Ioo a b) (hz : z ∈ Ioo a b) (hxy : x < y) (hyz : y < z)
    (hfx : f x = 0) (hfy : f y = 0) (hfz : f z = 0) : False := by
  have hs := hf.slope_strict_mono_adjacent hx hz hxy hyz
  have hs' : (f y - f x) / (y - x) < (f z - f y) / (z - y) := by
    simpa [slope_def_field] using hs
  rw [hfx, hfy, hfz] at hs'
  norm_num at hs'

/-- A strictly convex real function has at most two zeros in an interval. -/
theorem strictConvex_zeros {a b : ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ (Ioo a b) f) {x y z : ℝ}
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (hz : z ∈ Ioo a b)
    (hfx : f x = 0) (hfy : f y = 0) (hfz : f z = 0) :
    x = y ∨ x = z ∨ y = z := by
  by_contra h
  have hxyne : x ≠ y := by
    intro heq
    exact h (Or.inl heq)
  have hxzne : x ≠ z := by
    intro heq
    exact h (Or.inr (Or.inl heq))
  have hyzne : y ≠ z := by
    intro heq
    exact h (Or.inr (Or.inr heq))
  rcases lt_or_gt_of_ne hxyne with hxy | hyx
  · rcases lt_or_gt_of_ne hyzne with hyz | hzy
    · exact strictConvex_ordered_zeros hf hx hz hxy hyz hfx hfy hfz
    · rcases lt_or_gt_of_ne hxzne with hxz | hzx
      · exact strictConvex_ordered_zeros hf hx hy hxz hzy hfx hfz hfy
      · exact strictConvex_ordered_zeros hf hz hy hzx hxy hfz hfx hfy
  · rcases lt_or_gt_of_ne hxzne with hxz | hzx
    · exact strictConvex_ordered_zeros hf hy hz hyx hxz hfy hfx hfz
    · rcases lt_or_gt_of_ne hyzne with hyz | hzy
      · exact strictConvex_ordered_zeros hf hy hx hyz hzx hfy hfz hfx
      · exact strictConvex_ordered_zeros hf hz hx hzy hyx hfz hfy hfx

/-- If a zero of a strictly convex function is stationary, it is its only zero
in the interval. -/
theorem strictConvex_stationary_zero {a b : ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ (Ioo a b) f) {x y : ℝ}
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b)
    (hfx : f x = 0) (hfy : f y = 0) (hstationary : HasDerivAt f 0 x) :
    x = y := by
  rcases lt_trichotomy x y with hxy | hxy | hyx
  · have hs := hf.lt_slope_of_hasDerivAt hx hy hxy hstationary
    have hzero : slope f x y = 0 := by simp [slope_def_field, hfx, hfy]
    simp [hzero] at hs
  · exact hxy
  · have hs := hf.slope_lt_of_hasDerivAt hy hx hyx hstationary
    have hzero : slope f y x = 0 := by simp [slope_def_field, hfx, hfy]
    simp [hzero] at hs

/-- On a zero to zero chord of a strictly convex function, the derivative is
negative at the left zero and positive at the right zero. -/
theorem strictConvex_deriv_boundary {a b : ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ (Ioo a b) f) {x y : ℝ}
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (hxy : x < y)
    (hfx : f x = 0) (hfy : f y = 0)
    (hdx : DifferentiableAt ℝ f x) (hdy : DifferentiableAt ℝ f y) :
    deriv f x < 0 ∧ 0 < deriv f y := by
  have hleft := hf.deriv_lt_slope hx hy hxy hdx
  have hright := hf.slope_lt_deriv hx hy hxy hdy
  have hzero : slope f x y = 0 := by simp [slope_def_field, hfx, hfy]
  constructor
  · rw [hzero] at hleft
    exact hleft
  · rw [hzero] at hright
    exact hright

end Krzyz.Phase

end
