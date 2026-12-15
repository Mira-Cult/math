module

public import Krzyz.Interval
public import Krzyz.Boundary
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The normalized square root of the interval polynomial

For the product of two principal square roots in `B`, use the coordinate
formula on the closed upper half-plane to read off the trace. To fix the
sign at infinity, the principal square roots of `z - a` and `z`, for real
`a`, lie in a common closed quadrant. Their quotient has nonnegative real
part, so convergence of its square to one suffices.
-/

open Set Filter Topology Bornology Asymptotics

@[expose] public section

noncomputable section
namespace Krzyz.Average

private def root (z : ℂ) : ℂ := z ^ (1 / 2 : ℂ)

private lemma root_sq (z : ℂ) : root z ^ 2 = z := by
  rw [root, one_div, Complex.cpow_ofNat_inv_pow]

private lemma root_norm (z : ℂ) : ‖root z‖ = √‖z‖ := by
  rw [Real.sqrt_eq_rpow, ← Complex.norm_cpow_real]
  simp [root]

private lemma slit_sub_real {z : ℂ} (hz : z ∈ Slit.upper) (a : ℝ) :
    z - a ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.mpr (Or.inr ?_)
  simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
    (show 0 < z.im from hz).ne'

theorem analyticOnNhd_B (l r : ℝ) : AnalyticOnNhd ℂ (B l r) Slit.upper := by
  refine DifferentiableOn.analyticOnNhd ?_ Slit.upper_open
  intro z hz
  have hd (a : ℝ) : DifferentiableAt ℂ (fun w : ℂ => root (w - a)) z :=
    (differentiableAt_id.sub_const (a : ℂ)).cpow_const (slit_sub_real hz a)
  exact ((hd l).mul (hd r)).differentiableWithinAt

theorem B_sq (l r : ℝ) (z : ℂ) : B l r z ^ 2 = (z - l) * (z - r) := by
  change (root (z - l) * root (z - r)) ^ 2 = _
  rw [mul_pow, root_sq, root_sq]

theorem B_ne_zero (l r : ℝ) {z : ℂ} (hz : z ∈ Slit.upper) : B l r z ≠ 0 := by
  have hn (a : ℝ) := Complex.slitPlane_ne_zero (slit_sub_real hz a)
  intro h
  exact mul_ne_zero (hn l) (hn r) (by rw [← B_sq, h, sq, zero_mul])

theorem norm_B (l r : ℝ) (z : ℂ) :
    ‖B l r z‖ = √‖z - l‖ * √‖z - r‖ := by
  change ‖root (z - l) * root (z - r)‖ = _
  rw [norm_mul, root_norm, root_norm]

private def upperRoot (z : ℂ) : ℂ :=
  (√((‖z‖ + z.re) / 2) : ℂ) + (√((‖z‖ - z.re) / 2) : ℂ) * Complex.I

private lemma root_eq_upperRoot {z : ℂ} (hz : 0 ≤ z.im) : root z = upperRoot z := by
  rw [root, one_div, ← Complex.re_add_im (z ^ (2⁻¹ : ℂ)), Complex.cpow_inv_two_re,
    Complex.cpow_inv_two_im_eq_sqrt hz]
  rfl

private lemma root_of_nonneg {a : ℝ} (ha : 0 ≤ a) : root a = (√a : ℂ) := by
  rw [root_eq_upperRoot (by simp), upperRoot]
  simp [abs_of_nonneg ha, ← two_mul]

private lemma root_of_nonpos {a : ℝ} (ha : a ≤ 0) : root a = (√(-a) : ℂ) * Complex.I := by
  rw [root_eq_upperRoot (by simp), upperRoot]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos ha, Complex.ofReal_re,
    show (-a - a) / 2 = -a by ring]
  simp

private lemma tendsto_root_sub (a t : ℝ) :
    Tendsto (fun z : ℂ => root (z - a)) (𝓝[Slit.upper] (t : ℂ)) (𝓝 (root (t - a))) := by
  have hc : Continuous (fun z : ℂ => upperRoot (z - a)) := by
    unfold upperRoot
    fun_prop
  rw [root_eq_upperRoot (z := (t : ℂ) - a) (by simp)]
  refine (hc.continuousWithinAt (x := (t : ℂ)) (s := Slit.upper)).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (root_eq_upperRoot (z := z - a) (by
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
      (show 0 < z.im from hz).le)).symm

/-- The actual value at a real argument equals the upper trace, including
the endpoints where both vanish. -/
theorem B_ofReal {l r : ℝ} (hlr : l ≤ r) (t : ℝ) : B l r t = traceB l r t := by
  change root ((t : ℂ) - l) * root ((t : ℂ) - r) = _
  rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, traceB]
  split_ifs with hleft hright
  · have hl := sub_nonpos.mpr hleft.le
    have hr := sub_nonpos.mpr (hleft.le.trans hlr)
    rw [root_of_nonpos hl, root_of_nonpos hr, S, ← neg_mul_neg (t - l) (t - r),
      Real.sqrt_mul (neg_nonneg.mpr hl), Complex.ofReal_mul]
    calc
      _ = ((√(-(t - l)) : ℂ) * (√(-(t - r)) : ℂ)) * Complex.I ^ 2 := by ring
      _ = _ := by rw [Complex.I_sq, mul_neg_one]
  · have hl := sub_nonneg.mpr (hlr.trans hright.le)
    have hr := sub_nonneg.mpr hright.le
    rw [root_of_nonneg hl, root_of_nonneg hr, S, Real.sqrt_mul hl, Complex.ofReal_mul]
  · have hl := sub_nonneg.mpr (le_of_not_gt hleft)
    have hr := sub_nonpos.mpr (le_of_not_gt hright)
    rw [root_of_nonneg hl, root_of_nonpos hr, neg_sub, W, Real.sqrt_mul hl,
      Complex.ofReal_mul, mul_assoc]

theorem tendsto_B_ofReal (l r t : ℝ) :
    Tendsto (B l r) (𝓝[Slit.upper] (t : ℂ)) (𝓝 (B l r t)) :=
  (tendsto_root_sub l t).mul (tendsto_root_sub r t)

theorem tendsto_B {l r : ℝ} (hlr : l ≤ r) (t : ℝ) :
    Tendsto (B l r) (𝓝[Slit.upper] (t : ℂ)) (𝓝 (traceB l r t)) := by
  rw [← B_ofReal hlr]
  exact tendsto_B_ofReal l r t

theorem B_of_mem_Ioo {l r x : ℝ} (hx : x ∈ Ioo l r) :
    B l r x = (W l r x : ℂ) * Complex.I := by
  rw [B_ofReal (hx.1.trans hx.2).le, traceB, ite_eq_right hx.1.not_gt, ite_eq_right hx.2.not_gt]

theorem B_ne_zero_ofReal {l r x : ℝ} (hl : x ≠ l) (hr : x ≠ r) : B l r x ≠ 0 := by
  intro h
  have he := B_sq l r x
  rw [h, sq, zero_mul, eq_comm] at he
  exact mul_ne_zero (sub_ne_zero.mpr (mt Complex.ofReal_inj.mp hl))
    (sub_ne_zero.mpr (mt Complex.ofReal_inj.mp hr)) he

/-- Translating horizontally keeps the principal roots in one closed quadrant. -/
private lemma root_div_re_nonneg (a : ℝ) (z : ℂ) :
    0 ≤ (root (z - a) / root z).re := by
  rw [Complex.div_re, root, root, one_div, Complex.cpow_inv_two_re,
    Complex.cpow_inv_two_re]
  refine add_nonneg (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (Complex.normSq_nonneg _)) (div_nonneg ?_ (Complex.normSq_nonneg _))
  rcases le_or_gt 0 z.im with hi | hi
  · have hi' : 0 ≤ (z - a).im := by simpa using hi
    rw [Complex.cpow_inv_two_im_eq_sqrt hi', Complex.cpow_inv_two_im_eq_sqrt hi]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hi' : (z - a).im < 0 := by simpa using hi
  rw [Complex.cpow_inv_two_im_eq_neg_sqrt hi', Complex.cpow_inv_two_im_eq_neg_sqrt hi,
    neg_mul_neg]
  exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

private lemma tendsto_root_div (a : ℝ) :
    Tendsto (fun z : ℂ => root (z - a) / root z) (cobounded ℂ) (𝓝 1) := by
  have h : Tendsto (fun z : ℂ => ‖-(a : ℂ) * z⁻¹‖) (cobounded ℂ) (𝓝 0) := by
    simpa using (tendsto_inv₀_cobounded.const_mul (-(a : ℂ))).norm
  apply tendsto_sub_nhds_zero_iff.mp
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_ne_cobounded (0 : ℂ)] with z hz
  let q := root (z - a) / root z
  have hq : 1 ≤ ‖q + 1‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re, Complex.one_re]
    exact le_add_of_nonneg_left (root_div_re_nonneg a z)
  have he : (q - 1) * (q + 1) = -(a : ℂ) * z⁻¹ := by
    rw [show (q - 1) * (q + 1) = q ^ 2 - 1 by ring]
    dsimp [q]
    rw [div_pow, root_sq, root_sq]
    field_simp
    ring
  rw [← he, norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) hq

/-- The normalization holds in every direction, including along the real axis. -/
theorem tendsto_B_div (l r : ℝ) :
    Tendsto (fun z : ℂ => B l r z / z) (cobounded ℂ) (𝓝 1) := by
  have h := (tendsto_root_div l).mul (tendsto_root_div r)
  rw [one_mul] at h
  refine h.congr' (Eventually.of_forall fun z => ?_)
  rw [div_mul_div_comm, ← sq, root_sq]
  rfl

theorem tendsto_B_sub_id (l r : ℝ) :
    Tendsto (fun z : ℂ => B l r z - z) (cobounded ℂ) (𝓝 (-((l : ℂ) + r) / 2)) := by
  have hn : Tendsto (fun z : ℂ => (l : ℂ) * r * z⁻¹ - ((l : ℂ) + r))
      (cobounded ℂ) (𝓝 (-((l : ℂ) + r))) := by
    simpa using (tendsto_inv₀_cobounded.const_mul ((l : ℂ) * r)).sub_const ((l : ℂ) + r)
  have hd := (tendsto_B_div l r).add_const 1
  rw [one_add_one_eq_two] at hd
  refine (hn.div hd (by norm_num)).congr' ?_
  filter_upwards [eventually_ne_cobounded (0 : ℂ),
    hd.eventually_ne (show (2 : ℂ) ≠ 0 by norm_num)] with z hz hne
  rw [Pi.div_apply]
  apply (div_eq_iff hne).mpr
  field_simp
  linear_combination -(B_sq l r z)

theorem isBigO_B_sub_id (l r : ℝ) :
    (fun z : ℂ => B l r z - z) =O[cobounded ℂ] (fun _ => (1 : ℝ)) :=
  (tendsto_B_sub_id l r).isBigO_one ℝ

theorem isBigO_inv_B (l r : ℝ) :
    (fun z : ℂ => (B l r z)⁻¹) =O[cobounded ℂ] (fun z => ‖z‖⁻¹) := by
  have h : (fun z : ℂ => (B l r z)⁻¹) =O[cobounded ℂ] (fun z => z⁻¹) := by
    refine isBigO_of_div_tendsto_nhds ?_ (1 : ℂ) ?_
    · filter_upwards [eventually_ne_cobounded (0 : ℂ)] with z hz
      exact fun he => False.elim (inv_ne_zero hz he)
    · change Tendsto (fun z : ℂ => (B l r z)⁻¹ / z⁻¹) (cobounded ℂ) (𝓝 1)
      simpa [div_eq_mul_inv, mul_comm] using (tendsto_B_div l r).inv₀ one_ne_zero
  simpa only [norm_inv] using h.norm_right

/-- At an endpoint only one factor vanishes. The other factor and its
inverse have finite nonzero limiting norms. -/
private lemma endpoint_bounds {a b : ℝ} (hab : a ≠ b) :
    (B a b =O[𝓝 (a : ℂ)] (fun z => ‖z - a‖ ^ (1 / 2 : ℝ))) ∧
    ((fun z => (B a b z)⁻¹) =O[𝓝 (a : ℂ)] (fun z => ‖z - a‖ ^ (-1 / 2 : ℝ))) := by
  have h : Tendsto (fun z : ℂ => √‖z - b‖) (𝓝 (a : ℂ)) (𝓝 (√‖(a : ℂ) - b‖)) :=
    ((tendsto_id.sub_const (b : ℂ)).norm).sqrt
  have hne : √‖(a : ℂ) - b‖ ≠ 0 :=
    (Real.sqrt_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr (mt Complex.ofReal_inj.mp hab)))).ne'
  constructor
  · apply IsBigO.of_norm_left
    simp only [norm_B]
    simpa only [Real.sqrt_eq_rpow, mul_one] using
      (isBigO_refl (fun z : ℂ => √‖z - a‖) _).mul (h.isBigO_one ℝ)
  · apply IsBigO.of_norm_left
    simp only [norm_inv, norm_B, mul_inv, neg_div, Real.rpow_neg (norm_nonneg _)]
    simpa only [Real.sqrt_eq_rpow, mul_one] using
      (isBigO_refl (fun z : ℂ => (√‖z - a‖)⁻¹) _).mul ((h.inv₀ hne).isBigO_one ℝ)

theorem B_swap (l r : ℝ) : B l r = B r l := by
  funext z
  exact mul_comm _ _

theorem isBigO_B_left {l r : ℝ} (hlr : l < r) :
    B l r =O[𝓝 (l : ℂ)] (fun z => ‖z - l‖ ^ (1 / 2 : ℝ)) :=
  (endpoint_bounds hlr.ne).1

theorem isBigO_B_right {l r : ℝ} (hlr : l < r) :
    B l r =O[𝓝 (r : ℂ)] (fun z => ‖z - r‖ ^ (1 / 2 : ℝ)) := by
  rw [B_swap]
  exact (endpoint_bounds hlr.ne').1

theorem isBigO_inv_B_left {l r : ℝ} (hlr : l < r) :
    (fun z => (B l r z)⁻¹) =O[𝓝 (l : ℂ)] (fun z => ‖z - l‖ ^ (-1 / 2 : ℝ)) :=
  (endpoint_bounds hlr.ne).2

theorem isBigO_inv_B_right {l r : ℝ} (hlr : l < r) :
    (fun z => (B l r z)⁻¹) =O[𝓝 (r : ℂ)] (fun z => ‖z - r‖ ^ (-1 / 2 : ℝ)) := by
  rw [B_swap]
  exact (endpoint_bounds hlr.ne').2

/-- The difference quotient has a limit along the upper half-plane at
every real point other than the two endpoints. -/
theorem tendsto_B_slope {l r x : ℝ} (hl : x ≠ l) (hr : x ≠ r) :
    Tendsto (fun z : ℂ => (B l r z - B l r x) / (z - x)) (𝓝[Slit.upper] (x : ℂ))
      (𝓝 ((2 * (x : ℂ) - l - r) / (2 * B l r x))) := by
  have hid : Tendsto id (𝓝[Slit.upper] (x : ℂ)) (𝓝 (x : ℂ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hn := ((hid.add_const (x : ℂ)).sub_const (l : ℂ)).sub_const (r : ℂ)
  have hd := (tendsto_B_ofReal l r x).add_const (B l r x)
  rw [← two_mul] at hn hd
  have hne := mul_ne_zero (show (2 : ℂ) ≠ 0 by norm_num) (B_ne_zero_ofReal hl hr)
  refine (hn.div hd hne).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hd.eventually_ne hne] with z hz hden
  rw [Pi.div_apply, id_eq]
  apply (div_eq_div_iff hden (Complex.slitPlane_ne_zero (slit_sub_real hz x))).mpr
  linear_combination B_sq l r x - B_sq l r z

theorem isBigO_B_sub {l r x : ℝ} (hx : x ∈ Ioo l r) :
    (fun z : ℂ => B l r z - B l r x) =O[𝓝[Slit.upper] (x : ℂ)] (fun z => ‖z - x‖) := by
  apply IsBigO.norm_right
  refine isBigO_of_div_tendsto_nhds ?_ _ (tendsto_B_slope hx.1.ne' hx.2.ne)
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact fun he => False.elim (Complex.slitPlane_ne_zero (slit_sub_real hz x) he)

end Krzyz.Average
