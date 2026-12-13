module

public import Krzyz.GapEstimates
public import Krzyz.ProfileShape

/-!
# Positive derivative on the short overlap at the far end of a gap

At the reflected point q′ = 2π − q the height equation and the bound
on displacement force y < 1. The primary contribution then dominates
the contribution from the real inverse. Only the indicated equations
for the roots are needed.
-/

open Set Real
@[expose] public section
noncomputable section
namespace Krzyz.Gap

open Krzyz.Profile (shape R)

variable {x y q ξ : ℝ}

/-- A point within 3/10 of the endpoint cannot have height at least one. -/
theorem height_lt_one (hx : x ∈ Icc 0 (π / 2)) (hy : 0 < y) (hxy : cos x = shape y)
    (hq : R - 3 / 10 ≤ x + y * sin x / sinh y) : y < 1 := by
  have hc := cos_lt_of_near_end hx hy hq
  have hs : shape 1 = exp (-1) := by rw [shape, div_one, cosh_sub_sinh]
  by_contra! h
  have hh := Profile.shape_strictMonoOn.monotoneOn (show (1 : ℝ) ∈ Ioi 0 from zero_lt_one)
    (show y ∈ Ioi 0 from hy) h
  rw [hs, ← hxy] at hh
  exact hc.not_ge hh

/-- Lower bound for the primary term e A* at the reflected point. -/
theorem primary_near_end (hx : x ∈ Icc 0 (π / 2)) (hy : 0 < y)
    (hxy : cos x = shape y) (hq : R - 3 / 10 ≤ x + y * sin x / sinh y) :
    3 / 7 < 1 - cos x * cosh y :=
  primary_margin ⟨hy.le, (height_lt_one hx hy hxy hq).le⟩ (cos_lt_of_near_end hx hy hq).le

/-- Positivity in the last subinterval in §5, using the scalar root equations. -/
theorem slope_near_end (hq : q ∈ Icc (2 * π - R) (2 * π - R + 3 / 10))
    (hx : x ∈ Icc 0 (π / 2)) (hy : 0 < y)
    (hxy : cos x = shape y) (hcoord : 2 * π - q = x + y * sin x / sinh y)
    (hξ : ξ ∈ Ioo 0 (π / 2)) (hroot : q = ξ + cot (ξ / 2)) :
    0 < (1 - cos x * cosh y) / exp 1 - (1 - cos ξ) / exp 1 := by
  have hnear : R - 3 / 10 ≤ x + y * sin x / sinh y := by rw [← hcoord]; linarith [hq.2]
  have hπ : π ≤ q := by linarith [hq.1, Profile.R_lt_pi]
  exact slope_of_margins (primary_near_end hx hy hxy hnear) (real_margin hξ hπ hroot)

/-- The same bound directly from a primary point z at 2π − q. -/
theorem slope_of_boundary {z : ℂ} (hq : q ∈ Icc (2 * π - R) (2 * π - R + 3 / 10))
    (hx : z.re ∈ Icc 0 (π / 2)) (hy : 0 < z.im)
    (hz : Phase.Q Profile.atoms 1 z = ((2 * π - q : ℝ) : ℂ))
    (hξ : ξ ∈ Ioo 0 (π / 2)) (hroot : q = ξ + cot (ξ / 2)) :
    0 < (1 - (Complex.cos z).re) / exp 1 - (1 - cos ξ) / exp 1 := by
  obtain ⟨hxy, hcoord⟩ := Profile.boundary_coords hy (by rw [hz]; rfl)
  rw [hz, Complex.ofReal_re] at hcoord
  rw [Profile.cos_re]
  exact slope_near_end hq hx hy hxy hcoord hξ hroot

end Krzyz.Gap
