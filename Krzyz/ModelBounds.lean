module

public import Krzyz.RadialIntegral
public import Krzyz.RatioConvex
public import Krzyz.MajorW
public import Krzyz.VBounds
public import Krzyz.ModelMean

/-!
# The model estimates for the Abel contour

The inverse radius on the negative axis attains the bound for the
modulus of `w`. Strict monotonicity of `T` then compares all directions
with that radius.
-/

open Set Real

@[expose] public section

noncomputable section
namespace Krzyz.Abel.ModelInverse

variable {X : ℂ → ℂ} (hX : ModelInverse X)

include hX

/-- The inverse equation and the modulus bound give the radial
integral on the closed upper half-plane. -/
theorem v_integral {q : ℂ} (hq : 0 ≤ q.im) :
    v X q = (exp 1 : ℂ) / 2 * z q + ∫ t in (0 : ℝ)..1, w X (radial q t) :=
  radial_integral hX (fun _ hp => hX.w_eq hp) (fun _ hp => hX.norm_w_le hp) hq

theorem norm_w_le_U {q : ℂ} (hq : 0 ≤ q.im) : ‖w X q‖ ≤ U X ‖z q‖ := by
  have hz : ‖z q‖ ∈ Icc (0 : ℝ) 1 := by
    refine ⟨norm_nonneg _, ?_⟩
    rw [z, Complex.norm_exp, Complex.I_mul_re, exp_le_one_iff]
    exact neg_nonpos.mpr hq
  have hw : ‖w X q‖ ∈ Icc (0 : ℝ) 1 := ⟨norm_nonneg _, hX.norm_w_le_one hq⟩
  apply (strictMonoOn_T.le_iff_le hw (hX.U_mem hz)).mp
  rw [hX.T_U hz]
  exact hX.T_norm_w_le hq

/-- The two-term exponential majorant and both estimates at π. -/
theorem bounds : Bounds (V X) := by
  have hu : ∀ r ∈ Icc (0 : ℝ) 1, U X r ∈ Icc (0 : ℝ) 1 := fun _ hr => hX.U_mem hr
  have ht : ∀ r ∈ Icc (0 : ℝ) 1, T (U X r) = r := fun _ hr => hX.T_U hr
  exact bounds_V hX (fun _ hq => hX.v_integral hq) (fun _ hq => hX.norm_w_le_U hq)
    (fun _ hr => hX.w_radial_pi hr) (by simp [U]) (continuousOn_u hu ht)
    (monotoneOn_quotient_u hu ht) (convexOn_quotient_u hu ht)
    (fun _ hr => u_eq_mul_quotient ht hr)

/-- Lower comparison with the sine on the first half-period. -/
theorem sine_lower :
    ∀ t ∈ Icc (0 : ℝ) π, exp 1 / 2 * sin t ≤ (Complex.sin (X t)).re :=
  sin_re_lower (fun _ hq => hX.v_integral hq)
    (fun _ hq => intervalIntegrable_w_radial hX hq)
    (fun _ ht _ hr => hX.im_w_radial_nonneg ht hr)

theorem regular_V : DiffContOnCl ℂ (V X) Slit.upper := by
  have hx : DiffContOnCl ℂ X Slit.upper := ⟨hX.primary.1.differentiableOn, hX.cont⟩
  have hc := Complex.differentiable_cos.const_mul (Complex.I * (exp 1 : ℂ))
  exact ((Complex.differentiable_sin.comp_diffContOnCl hx).sub hc.diffContOnCl).sub
    (differentiable_const Complex.I).diffContOnCl

end Krzyz.Abel.ModelInverse
