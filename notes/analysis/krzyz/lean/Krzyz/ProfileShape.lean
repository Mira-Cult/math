module

public import Krzyz.Profile
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Shape of the upper arc of the model

The height equation is `cos x = shape y` for positive heights. We
compare values by differentiating after clearing denominators, avoiding
an integral representation and any truncation of a power series.
-/

open Set Real

@[expose] public section
noncomputable section
namespace Krzyz.Profile

open Krzyz.Phase

/-- The right hand side of the model height equation, used only for `y > 0`. -/
def shape (y : ℝ) : ℝ := cosh y - sinh y / y

private lemma pos_of_deriv (f : ℝ → ℝ) (h0 : f 0 = 0) (hc : Continuous f)
    (hd : ∀ t, 0 < t → 0 < deriv f t) {y : ℝ} (hy : 0 < y) : 0 < f y := by
  have hm : StrictMonoOn f (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) hc.continuousOn
    rwa [interior_Ici]
  simpa only [h0] using hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy.le) hy

lemma sinh_lt_mul_cosh {y : ℝ} (hy : 0 < y) : sinh y < y * cosh y := by
  apply sub_pos.mp
  refine pos_of_deriv (fun t => t * cosh t - sinh t) (by simp) (by fun_prop) ?_ hy
  intro t ht
  rw [(((hasDerivAt_id' t).fun_mul (hasDerivAt_cosh t)).fun_sub (hasDerivAt_sinh t)).deriv]
  linarith [mul_pos ht (sinh_pos_iff.mpr ht)]

theorem shape_pos {y : ℝ} (hy : 0 < y) : 0 < shape y := by
  rw [shape, sub_pos, div_lt_iff₀ hy, mul_comm]
  exact sinh_lt_mul_cosh hy

lemma sinh_div_hasDerivAt {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => sinh t / t) ((cosh y * y - sinh y) / y ^ 2) y := by
  simpa only [mul_one] using (hasDerivAt_sinh y).fun_div (hasDerivAt_id' y) hy.ne'

theorem sinh_div_strictMonoOn : StrictMonoOn (fun y : ℝ => sinh y / y) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact fun y hy => (sinh_div_hasDerivAt hy).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro y hy
    rw [(sinh_div_hasDerivAt hy).deriv, mul_comm (cosh y)]
    exact div_pos (sub_pos.mpr (sinh_lt_mul_cosh hy)) (sq_pos_of_pos hy)

theorem shape_hasDerivAt {y : ℝ} (hy : 0 < y) :
    HasDerivAt shape (sinh y - (cosh y * y - sinh y) / y ^ 2) y :=
  (hasDerivAt_cosh y).fun_sub (sinh_div_hasDerivAt hy)

theorem shape_deriv_pos {y : ℝ} (hy : 0 < y) : 0 < deriv shape y := by
  rw [(shape_hasDerivAt hy).deriv, sub_pos, div_lt_iff₀ (sq_pos_of_pos hy)]
  suffices h : 0 < (y ^ 2 + 1) * sinh y - y * cosh y by linarith
  refine pos_of_deriv (fun t => (t ^ 2 + 1) * sinh t - t * cosh t)
    (by simp) (by fun_prop) ?_ hy
  intro t ht
  have h := (((((hasDerivAt_id' t).fun_pow 2).add_const 1).fun_mul
    (hasDerivAt_sinh t)).fun_sub ((hasDerivAt_id' t).fun_mul (hasDerivAt_cosh t)))
  rw [h.deriv]
  norm_num
  nlinarith [mul_pos ht (sinh_pos_iff.mpr ht), mul_pos (sq_pos_of_pos ht) (cosh_pos t)]

theorem shape_strictMonoOn : StrictMonoOn shape (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact fun _ hy => (shape_hasDerivAt hy).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    exact fun _ hy => shape_deriv_pos hy

/-! ## A bound for the derivative in the contour estimate -/

private lemma twice_cosh_sub_two_lt {y : ℝ} (hy : 0 < y) :
    2 * cosh y - 2 < y * sinh y := by
  apply sub_pos.mp
  refine pos_of_deriv (fun t => t * sinh t - (2 * cosh t - 2)) (by simp) (by fun_prop) ?_ hy
  intro t ht
  rw [(((hasDerivAt_id' t).fun_mul (hasDerivAt_sinh t)).fun_sub
    (((hasDerivAt_cosh t).const_mul 2).sub_const 2)).deriv]
  linarith [sinh_lt_mul_cosh ht]

/-- The error after clearing denominators is positive. Its first derivative
is bounded below by the preceding inequality. -/
theorem sinh_div_lt {y : ℝ} (hy : 0 < y) : sinh y / y < 1 + shape y / 2 := by
  have he : 0 < y * (cosh y + 2) - 3 * sinh y := by
    refine pos_of_deriv (fun t => t * (cosh t + 2) - 3 * sinh t) (by simp) (by fun_prop) ?_ hy
    intro t ht
    rw [(((hasDerivAt_id' t).fun_mul ((hasDerivAt_cosh t).add_const 2)).fun_sub
      ((hasDerivAt_sinh t).const_mul 3)).deriv]
    linarith [twice_cosh_sub_two_lt ht]
  unfold shape
  field_simp
  linarith

theorem sinh_div_le {y : ℝ} (hy : 0 < y) : sinh y / y ≤ 1 + shape y / 2 :=
  (sinh_div_lt hy).le

theorem cosh_lt_of_shape {x y : ℝ} (hy : 0 < y) (hx : cos x = shape y) :
    cosh y < 1 + 3 * cos x / 2 := by
  have hs := sinh_div_lt hy
  unfold shape at hs hx
  linarith

/-- Both the upper and lower arc satisfy the same bound. For a real
preimage we can use `cosh 0 = 1` directly. -/
theorem cosh_lt_of_Q_real {z : ℂ} (hq : (Q atoms 1 z).im = 0) :
    cosh z.im < 5 / 2 := by
  have hu {w : ℂ} (hw : 0 < w.im) (he : (Q atoms 1 w).im = 0) : cosh w.im < 5 / 2 := by
    have hc := cosh_lt_of_shape hw (boundary_coords hw he).1
    linarith [cos_le_one w.re]
  rcases lt_trichotomy z.im 0 with hn | he | hp
  · simpa using hu (w := -z) (by simpa) (by simp [Q_neg, hq])
  · rw [he, cosh_zero]
    norm_num
  · exact hu hp hq

/-- The right hand side of `p' = Re cos X − 1` is bounded above by
`3 / 2` everywhere on the real trace, including its endpoints. -/
theorem p_slope_lt {z : ℂ} (hq : (Q atoms 1 z).im = 0) :
    (Complex.cos z).re - 1 < 3 / 2 := by
  rw [cos_re]
  have hl := mul_le_of_le_one_left (cosh_pos z.im).le (cos_le_one z.re)
  linarith [cosh_lt_of_Q_real hq]

theorem p_slope_le {z : ℂ} (hq : (Q atoms 1 z).im = 0) :
    (Complex.cos z).re - 1 ≤ 3 / 2 :=
  (p_slope_lt hq).le

open Filter Topology in
theorem hasDerivAt_re_sin_inverse {X : ℂ → ℂ} {q : ℝ}
    (hX : DifferentiableAt ℂ X q) (hz : RegularAt atoms 1 (X q))
    (hinv : Q atoms 1 ∘ X =ᶠ[𝓝 (q : ℂ)] id) :
    HasDerivAt (fun t : ℝ => (Complex.sin (X t)).re) ((Complex.cos (X q)).re - 1) q := by
  simpa only [Function.comp_apply, Complex.sub_re, Complex.one_re] using
    (hasDerivAt_sin_inverse hX hz hinv).real_of_complex

open Filter Topology in
theorem deriv_re_sin_le {X : ℂ → ℂ} {q : ℝ}
    (hX : DifferentiableAt ℂ X q) (hz : RegularAt atoms 1 (X q))
    (hinv : Q atoms 1 ∘ X =ᶠ[𝓝 (q : ℂ)] id) :
    deriv (fun t : ℝ => (Complex.sin (X t)).re) q ≤ 3 / 2 := by
  rw [(hasDerivAt_re_sin_inverse hX hz hinv).deriv]
  have hq : Q atoms 1 (X q) = q := hinv.self_of_nhds
  exact p_slope_le (by rw [hq, Complex.ofReal_im])

/-! ## Comparing two points on the right half of the model arc -/

/-- The first point may lie above the origin and the second may be the
right endpoint at height zero. -/
theorem arc_order {z w : ℂ} (hx : 0 ≤ z.re) (hxw : w.re ≤ π / 2) (h : z.re < w.re)
    (hy : 0 < z.im) (hyw : 0 ≤ w.im) (hz : (Q atoms 1 z).im = 0)
    (hw : (Q atoms 1 w).im = 0) :
    w.im < z.im ∧ (Complex.sin w).im < (Complex.sin z).im ∧
      (Complex.cos w).re < (Complex.cos z).re := by
  have hc : cos w.re < cos z.re :=
    cos_lt_cos_of_nonneg_of_le_pi hx (by linarith [pi_pos]) h
  have hcz : 0 < cos z.re := (boundary_coords hy hz).1.symm ▸ shape_pos hy
  have hcw : 0 ≤ cos w.re := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hxw⟩
  have hd : w.im < z.im := by
    rcases hyw.eq_or_lt with he | hp
    · rwa [← he]
    · have he : shape w.im < shape z.im := by
        rw [shape, shape, ← (boundary_coords hp hw).1, ← (boundary_coords hy hz).1]
        exact hc
      exact (shape_strictMonoOn.lt_iff_lt hp hy).mp he
  refine ⟨hd, ?_, ?_⟩
  · rw [sin_im, sin_im]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc.le (sinh_nonneg_iff.mpr hyw))
      (mul_lt_mul_of_pos_left (sinh_strictMono hd) hcz)
  · rw [cos_re, cos_re]
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (cosh_strictMonoOn hyw hy.le hd).le hcw)
      (mul_lt_mul_of_pos_right hc (cosh_pos z.im))

/-- The normalized quantities `ψ` and `A_*` of §4 move in opposite
directions along this half of the arc. -/
theorem arc_profile_order {z w : ℂ} (hx : 0 ≤ z.re) (hxw : w.re ≤ π / 2) (h : z.re < w.re)
    (hy : 0 < z.im) (hyw : 0 ≤ w.im) (hz : (Q atoms 1 z).im = 0)
    (hw : (Q atoms 1 w).im = 0) :
    (Complex.sin w).im / exp 1 < (Complex.sin z).im / exp 1 ∧
      (1 - (Complex.cos z).re) / exp 1 < (1 - (Complex.cos w).re) / exp 1 := by
  obtain ⟨_, hs, hc⟩ := arc_order hx hxw h hy hyw hz hw
  exact ⟨div_lt_div_of_pos_right hs (exp_pos _),
    div_lt_div_of_pos_right (sub_lt_sub_left hc _) (exp_pos _)⟩

end Krzyz.Profile
