module

public import Krzyz.RayDeform
public import Krzyz.RayPi

/-! # The combined bound on both rays in the Abel estimate -/

open Real MeasureTheory
@[expose] public section
noncomputable section
namespace Krzyz.Abel

variable {V : ℂ → ℂ} {b : ℝ}

/-- The bound at π using the regularity needed for contour deformation. -/
theorem ray_pi_lower_of_diff (ha : DiffContOnCl ℂ V Slit.upper) (hv : Bounds V)
    (hb : 7.5 ≤ b) : 1.07 < -(ray V b π).re :=
  ray_pi_lower hv hb (integrable_ray ha hv (by linarith : 0 ≤ b) pi_pos.le)

/-- The b ray is subtracted in the orientation of the deformed interval. -/
theorem trace_weight_lt {p : ℝ → ℝ} (ha : DiffContOnCl ℂ V Slit.upper) (hv : Bounds V)
    (hp : ∀ t : ℝ, (V t).re = p t) (hb : 7.5 ≤ b) :
    (∫ t in π..b, p t * k b t) < 1.89 := by
  rw [ray_deform ha hv hp hb, Complex.sub_re]
  have hr := (Complex.abs_re_le_norm (ray V b b)).trans_lt (norm_ray_self_lt hv b)
  linarith [(abs_lt.mp hr).1, ray_pi_lower_of_diff ha hv hb]

end Krzyz.Abel
