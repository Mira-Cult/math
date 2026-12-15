module

public import Krzyz.AbelData
public import Krzyz.LineLimit
public import Krzyz.RayBound
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Deforming the Abel integral to two vertical rays

Use a rectangle whose base is a positive distance above the real
axis. First let the top tend to infinity. The two remaining vertical
integrals converge absolutely down to height zero, and the horizontal
integral has an integrable inverse square-root singularity at b.
-/

open Set MeasureTheory Filter Topology Asymptotics Complex
open scoped Real

@[expose] public section
noncomputable section
namespace Krzyz.Abel
open Krzyz.Slit (upper)

variable {V : ℂ → ℂ} {b x y : ℝ}

private lemma shift_ne_zero {x : ℝ} (hx : 0 ≤ x) : (x : ℂ) + 4 ≠ 0 := by
  rw [← ofReal_ofNat 4, ← ofReal_add]
  exact ofReal_ne_zero.mpr (by positivity)

private lemma kernel_diff {z : ℂ} (hz : z + 4 ≠ 0) (hs : (b : ℂ) - z ∈ slitPlane) :
    DifferentiableAt ℂ (kernel b) z := by
  have hd : DifferentiableAt ℂ (fun w : ℂ => ((b : ℂ) - w) ^ (1 / 2 : ℂ)) z :=
    (differentiableAt_id.const_sub (b : ℂ)).cpow_const hs
  exact (differentiableAt_const _).div ((differentiableAt_id.add_const 4).mul hd)
    (mul_ne_zero hz (cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero hs))))

private lemma kernel_upper (b : ℝ) : DifferentiableOn ℂ (kernel b) upper := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  apply kernel_diff
  · intro he
    exact (show 0 < z.im from hz).ne' (by simpa using congrArg im he)
  · apply mem_slitPlane_iff.mpr
    exact Or.inr (by simpa using (show 0 < z.im from hz).ne')

/-- The principal power is positive on the open base interval. -/
lemma kernel_ofReal {t : ℝ} (ht : t ≤ b) : kernel b t = k b t := by
  rw [kernel, k, Real.sqrt_eq_rpow, ofReal_div, ofReal_mul,
    ofReal_cpow (sub_nonneg.mpr ht)]
  push_cast
  rfl

private lemma norm_kernel (hb : 0 ≤ b) (z : ℂ) :
    ‖kernel b z‖ = (b + 4) / (‖z + 4‖ * Real.sqrt ‖z - b‖) := by
  rw [kernel, norm_div, norm_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    norm_cpow_real, ← Real.sqrt_eq_rpow, norm_sub_rev (b : ℂ) z,
    show (b : ℂ) + 4 = ((b + 4 : ℝ) : ℂ) by simp, norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ b + 4)]

/-- A common upper bound for all vertical lines to the right of zero. -/
theorem norm_kernel_le (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 < y) :
    ‖kernel b ((x : ℂ) + y * I)‖ ≤ (b + 4) / Real.sqrt y := by
  have h₁ : 1 ≤ ‖(x : ℂ) + y * I + 4‖ := by
    apply le_trans _ (re_le_norm _)
    simp
    linarith
  have h₂ : y ≤ ‖(x : ℂ) + y * I - b‖ := by
    simpa using im_le_norm ((x : ℂ) + y * I - b)
  rw [norm_kernel hb]
  exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hy)
    ((Real.sqrt_le_sqrt h₂).trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) h₁))

private def product (V : ℂ → ℂ) (b : ℝ) (z : ℂ) := V z * kernel b z

private lemma product_diff (ha : DiffContOnCl ℂ V upper) (b : ℝ) :
    DifferentiableOn ℂ (product V b) upper :=
  ha.differentiableOn.mul (kernel_upper b)

private lemma product_bound (hv : Bounds V) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 < y) :
    ‖product V b ((x : ℂ) + y * I)‖ ≤ majorant y * ((b + 4) / Real.sqrt y) := by
  have he := hv.norm x y hy.le
  rw [product, norm_mul]
  exact mul_le_mul he (norm_kernel_le hb hx hy) (norm_nonneg _) ((norm_nonneg _).trans he)

/-- In particular, the integrals defining both rays at π and b are
absolutely convergent at zero and at infinity. -/
theorem integrable_ray (ha : DiffContOnCl ℂ V upper) (hv : Bounds V)
    (hb : 0 ≤ b) (hx : 0 ≤ x) :
    IntegrableOn (fun y : ℝ => V ((x : ℂ) + y * I) * kernel b ((x : ℂ) + y * I) * I)
      (Ioi (0 : ℝ)) := by
  have hc : ContinuousOn (fun y : ℝ => product V b ((x : ℂ) + y * I)) (Ioi 0) := by
    apply (product_diff ha b).continuousOn.comp
      (f := fun y : ℝ => (x : ℂ) + y * I) (by fun_prop)
    intro y hy
    simpa [upper] using hy
  refine Integrable.mono' (integrable_majorant_div_sqrt.integrable.const_mul (b + 4))
    ((hc.mul continuousOn_const).aestronglyMeasurable measurableSet_Ioi) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => ?_
  rw [norm_mul, norm_I, mul_one]
  exact (product_bound hv hb hx hy).trans_eq (by ring)

private lemma tends_majorant : Tendsto majorant atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => Real.exp (-2 * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).mpr tendsto_id)
  unfold majorant
  simpa only [mul_zero, add_zero] using!
    (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C).add (h.const_mul (Real.exp 1 - 1 - C))

private def horizontal (V : ℂ → ℂ) (b Y : ℝ) : ℂ :=
  ∫ t in π..b, product V b (t + Y * I)

private lemma top_limit (hv : Bounds V) (hb : π ≤ b) :
    Tendsto (horizontal V b) atTop (𝓝 0) := by
  have hb₀ := Real.pi_pos.le.trans hb
  have he : Tendsto (fun Y => majorant Y * (b + 4) * |b - π|) atTop (𝓝 0) := by
    simpa using (tends_majorant.mul_const (b + 4)).mul_const |b - π|
  apply squeeze_zero_norm' _ he
  filter_upwards [eventually_ge_atTop 1] with Y hY
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [uIoc_of_le hb] at hx
  have hx₀ := Real.pi_pos.le.trans hx.1.le
  have hy := zero_lt_one.trans_le hY
  have hm := (norm_nonneg _).trans (hv.norm x Y hy.le)
  exact (product_bound hv hb₀ hx₀ hy).trans (mul_le_mul_of_nonneg_left
    (div_le_self (by positivity) (Real.one_le_sqrt.mpr hY)) hm)

private lemma v_limit (ha : DiffContOnCl ℂ V upper) (t : ℝ) :
    Tendsto V (𝓝[upper] (t : ℂ)) (𝓝 (V t)) := by
  have hm : (t : ℂ) ∈ closure upper := by
    rw [upper, closure_setOfPred_lt_im]
    exact le_of_eq (ofReal_im t).symm
  exact ((ha.continuousOn _ hm).mono subset_closure).tendsto

private lemma product_end (ha : DiffContOnCl ℂ V upper) (hb : 0 ≤ b) :
    product V b =O[𝓝[upper] (b : ℂ)] (fun z => ‖z - b‖ ^ (-1 / 2 : ℝ)) := by
  have h : kernel b =O[𝓝 (b : ℂ)] (fun z => ‖z - b‖ ^ (-1 / 2 : ℝ)) := by
    have hc : ContinuousAt (fun z : ℂ => (b + 4) / ‖z + 4‖) b :=
      continuousAt_const.div ((continuousAt_id.add_const 4).norm)
        (norm_ne_zero_iff.mpr (shift_ne_zero hb))
    apply IsBigO.of_norm_left
    apply ((hc.tendsto.isBigO_one ℝ).mul
      (isBigO_refl (fun z : ℂ => ‖z - b‖ ^ (-1 / 2 : ℝ)) _)).congr
    · intro z
      rw [norm_kernel hb, div_mul_eq_div_div, Real.sqrt_eq_rpow, neg_div,
        Real.rpow_neg (norm_nonneg _), ← div_eq_mul_inv]
    · intro z
      rw [one_mul]
  simpa only [one_mul] using!
    ((v_limit ha b).isBigO_one ℝ).mul (h.mono nhdsWithin_le_nhds)

/-- Moving the base down to the real segment. There is only one
exception to pointwise continuity of the integrand, at b. -/
private lemma base_limit (ha : DiffContOnCl ℂ V upper) (hb : π ≤ b) :
    IntervalIntegrable (fun t : ℝ => V t * (k b t : ℂ)) volume π b ∧
      Tendsto (horizontal V b) (𝓝[>] 0) (𝓝 (∫ t : ℝ in π..b, V t * (k b t : ℂ))) := by
  apply Slit.line_limit_interval (product_diff ha b).continuousOn {b} π b
  · intro t ht hn
    rw [uIcc_of_le hb] at ht
    rw [Finset.mem_singleton] at hn
    have hs : (b : ℂ) - t ∈ slitPlane := by
      apply mem_slitPlane_iff.mpr
      left
      rw [sub_re, ofReal_re, ofReal_re]
      exact sub_pos.mpr (ht.2.lt_of_ne hn)
    have hk := kernel_diff (shift_ne_zero (Real.pi_pos.le.trans ht.1)) hs
    rw [← kernel_ofReal ht.2]
    exact (v_limit ha t).mul hk.continuousAt.continuousWithinAt.tendsto
  · intro t _ hm
    rw [Finset.mem_singleton] at hm
    subst t
    exact ⟨-1 / 2, by norm_num, product_end ha (Real.pi_pos.le.trans hb)⟩

private def vertical (V : ℂ → ℂ) (b x y : ℝ) : ℂ :=
  product V b ((x : ℂ) + y * I) * I

/-- Bottom equals top plus the left upward integral minus the right
upward integral. The closed rectangle is contained in the open half-plane. -/
private lemma rectangle (ha : DiffContOnCl ℂ V upper) (b : ℝ) (hy : 0 < y)
    {Y : ℝ} (hY : y ≤ Y) :
    horizontal V b y = horizontal V b Y +
      ((∫ u in y..Y, vertical V b π u) - ∫ u in y..Y, vertical V b b u) := by
  have hc := integral_boundary_rect_eq_zero_of_differentiableOn (product V b)
    (⟨π, y⟩ : ℂ) (⟨b, Y⟩ : ℂ) ((product_diff ha b).mono (by
      intro z hz
      have hi : z.im ∈ uIcc y Y := hz.2
      rw [uIcc_of_le hY] at hi
      exact hy.trans_le hi.1))
  unfold horizontal vertical
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  simp only [smul_eq_mul] at hc
  linear_combination hc

private lemma raised_base (ha : DiffContOnCl ℂ V upper) (hv : Bounds V)
    (hb : π ≤ b) (hy : 0 < y) :
    horizontal V b y =
      (∫ u in Ioi y, vertical V b π u) - ∫ u in Ioi y, vertical V b b u := by
  have hb₀ := Real.pi_pos.le.trans hb
  have side (x : ℝ) (hx : 0 ≤ x) :
      Tendsto (fun Y : ℝ => ∫ u in y..Y, vertical V b x u) atTop
        (𝓝 (∫ u in Ioi y, vertical V b x u)) := by
    have hi : IntegrableOn (vertical V b x) (Ioi 0) := integrable_ray ha hv hb₀ hx
    exact intervalIntegral_tendsto_integral_Ioi y
      (hi.mono_set (Ioi_subset_Ioi hy.le)) tendsto_id
  have hh := (top_limit hv hb).add ((side π Real.pi_pos.le).sub (side b hb₀))
  rw [zero_add] at hh
  apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hh
  filter_upwards [eventually_ge_atTop y] with Y hY
  exact rectangle ha b hy hY

/-- The complex deformation is valid for every endpoint b ≥ π.
The square-root weight on the real interval is the positive one. -/
theorem complex_ray_deform (ha : DiffContOnCl ℂ V upper) (hv : Bounds V)
    (hb : π ≤ b) :
    (∫ t : ℝ in π..b, V t * (k b t : ℂ)) = ray V b π - ray V b b := by
  have hb₀ := Real.pi_pos.le.trans hb
  have side (x : ℝ) (hx : 0 ≤ x) :
      Tendsto (fun y => ∫ u in Ioi y, vertical V b x u) (𝓝[>] 0) (𝓝 (ray V b x)) := by
    have hi : IntegrableOn (vertical V b x) (Ioi 0) := integrable_ray ha hv hb₀ hx
    exact (hi.continuousWithinAt_Ici_primitive_Ioi.mono Ioi_subset_Ici_self).tendsto
  apply tendsto_nhds_unique_of_eventuallyEq (base_limit ha hb).2
    ((side π Real.pi_pos.le).sub (side b hb₀))
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact raised_base ha hv hb hy

theorem intervalIntegrable_trace_weight (ha : DiffContOnCl ℂ V upper) {p : ℝ → ℝ}
    (hp : ∀ t : ℝ, (V t).re = p t) (hb : π ≤ b) :
    IntervalIntegrable (fun t => p t * k b t) volume π b := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp (base_limit ha hb).1
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
  simpa [IntegrableOn, RCLike.re_eq_complex_re, hp] using hi.integrable.re

/-- The identity used for the last range of the Abel estimate. -/
theorem ray_deform {p : ℝ → ℝ} (ha : DiffContOnCl ℂ V upper) (hv : Bounds V)
    (hp : ∀ t : ℝ, (V t).re = p t) (hb : 7.5 ≤ b) :
    (∫ t in π..b, p t * k b t) = (ray V b π - ray V b b).re := by
  have hπ : π ≤ b := by linarith [Real.pi_lt_four]
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hπ).mp (base_limit ha hπ).1
  rw [← complex_ray_deform ha hv hπ, intervalIntegral.integral_of_le hπ,
    intervalIntegral.integral_of_le hπ]
  simpa [RCLike.re_eq_complex_re, hp] using integral_re hi.integrable

end Krzyz.Abel
