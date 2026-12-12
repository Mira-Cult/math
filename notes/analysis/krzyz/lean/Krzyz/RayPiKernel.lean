module

public import Krzyz.AbelData
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith

/-!
# Real part of the Abel kernel on the vertical ray at π

Write a − i d for the principal square root of D − i y, with
D = b − π, and s for its modulus. The estimate h a + y d ≥ h s
for h = π + 4 replaces the tangent comparison in the contour proof.
-/

open Set Real
@[expose] public section
noncomputable section
namespace Krzyz.Abel.RayPi

variable {h D y a d s : ℝ}

private lemma angular_bound (hD : h ≤ 4 * D)
    (ha : 0 ≤ a) (hs : 0 < s) (hsq : s ^ 2 = a ^ 2 + d ^ 2)
    (hre : a ^ 2 - d ^ 2 = D) (him : 2 * a * d = y) :
    h * s ≤ h * a + y * d := by
  have hsa : a ≤ s := le_of_sq_le_sq (by nlinarith [sq_nonneg d]) hs.le
  have hbound : h ≤ 2 * a * (s + a) := by
    nlinarith [mul_le_mul_of_nonneg_left hsa ha, sq_nonneg d]
  have hs0 : 0 < s + a := by positivity
  apply (mul_le_mul_iff_left₀ hs0).mp
  calc
    _ = (s + a) * (h * a) + h * d ^ 2 := by rw [← mul_assoc]; nlinarith only [congrArg (h * ·) hsq]
    _ ≤ (s + a) * (h * a) + 2 * a * (s + a) * d ^ 2 :=
      add_le_add_right (mul_le_mul_of_nonneg_right hbound (sq_nonneg d)) _
    _ = _ := by rw [← him]; ring

/-- Loss from the distance to the vertical line through b. -/
private lemma root_loss (hD : 0 < D) (hb : 75 ≤ 4 * D ^ 2)
    (hs : 0 < s) (hsq : s ^ 2 = a ^ 2 + d ^ 2)
    (hre : a ^ 2 - d ^ 2 = D) (him : 2 * a * d = y) :
    1 - √D / s ≤ y ^ 2 / 75 := by
  have hr := sqrt_pos.mpr hD
  have hr2 := sq_sqrt hD.le
  have hrs : √D ≤ s := le_of_sq_le_sq (by nlinarith [sq_nonneg d]) hs.le
  have haux : (s - √D) * √D ≤ d ^ 2 := by nlinarith [sq_nonneg (s - √D)]
  have hbound : 75 ≤ 4 * a ^ 2 * D := by
    nlinarith [mul_le_mul_of_nonneg_right (show D ≤ a ^ 2 by nlinarith [sq_nonneg d]) hD.le]
  calc
    _ = (s - √D) / s := by rw [sub_div, div_self hs.ne']
    _ ≤ d ^ 2 / D := by
      apply (div_le_div_iff₀ hs hD).mpr
      calc
        _ = (s - √D) * √D * √D := by rw [mul_assoc, ← pow_two, hr2]
        _ ≤ d ^ 2 * √D := mul_le_mul_of_nonneg_right haux hr.le
        _ ≤ d ^ 2 * s := mul_le_mul_of_nonneg_left hrs (sq_nonneg _)
    _ ≤ _ := by
      apply (div_le_div_iff₀ hD (by norm_num : (0 : ℝ) < 75)).mpr
      rw [← him]
      nlinarith only [mul_le_mul_of_nonneg_right hbound (sq_nonneg d)]

private lemma line_loss (hh : 50 ≤ h ^ 2) (y : ℝ) :
    1 - h ^ 2 / (h ^ 2 + y ^ 2) ≤ y ^ 2 / 50 := by
  have hs : 50 ≤ h ^ 2 + y ^ 2 := by linarith [sq_nonneg y]
  have hp : 0 < h ^ 2 + y ^ 2 := by linarith
  calc
    _ = y ^ 2 / (h ^ 2 + y ^ 2) := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hs

/-- The two loss bounds can be added because both ratios are at most one. -/
private lemma factor_bound (hh : 50 ≤ h ^ 2) (hD : 0 < D) (hb : 75 ≤ 4 * D ^ 2)
    (hs : 0 < s) (hsq : s ^ 2 = a ^ 2 + d ^ 2)
    (hre : a ^ 2 - d ^ 2 = D) (him : 2 * a * d = y) :
    1 - y ^ 2 / 30 ≤ h ^ 2 / (h ^ 2 + y ^ 2) * (√D / s) := by
  have hl : 0 ≤ 1 - h ^ 2 / (h ^ 2 + y ^ 2) :=
    sub_nonneg.mpr ((div_le_one (by linarith [sq_nonneg y])).mpr (by linarith [sq_nonneg y]))
  have hr : 0 ≤ 1 - √D / s :=
    sub_nonneg.mpr ((div_le_one hs).mpr (le_of_sq_le_sq
      (by rw [sq_sqrt hD.le]; nlinarith [sq_nonneg d]) hs.le))
  nlinarith only [line_loss hh y, root_loss hD hb hs hsq hre him, mul_nonneg hl hr]

private lemma cosh_lower : 77 / 50 ≤ C := by
  have he : (2.718 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  have hi : (0.367 : ℝ) ≤ (exp 1)⁻¹ := by
    rw [← one_div, le_div_iff₀ (exp_pos _)]
    linarith [exp_one_lt_d9]
  rw [C, cosh_eq, exp_neg]
  linarith

/-- A common lower bound for the positive prefactor uses D + h ≥ 2√D√h. -/
private lemma prefactor (hD : 0 < D) (hh : 0 < h) (hb : h ≤ 7.15) :
    23 / 20 ≤ C * (D + h) / (h * √D) := by
  have hd := sqrt_pos.mpr hD
  have hr := sqrt_pos.mpr hh
  have hs : √h ≤ 107 / 40 := (sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩
  have hconst : 23 / 20 * √h ≤ 2 * C := by linarith [cosh_lower]
  have hmean : 2 * √h * √D ≤ D + h := by
    nlinarith [sq_nonneg (√h - √D), sq_sqrt hh.le, sq_sqrt hD.le]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = 23 / 20 * √h * (√h * √D) := by
      linarith only [congrArg (fun t => t * √D) (sq_sqrt hh.le)]
    _ ≤ 2 * C * (√h * √D) := mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = C * (2 * √h * √D) := by ring
    _ ≤ C * (D + h) := mul_le_mul_of_nonneg_left hmean (cosh_pos 1).le

private lemma real_bound (hh : 0 < h) (hD : 0 < D) (hwidth : h ≤ 4 * D)
    (hh2 : 50 ≤ h ^ 2) (hD2 : 75 ≤ 4 * D ^ 2) (hhigh : h ≤ 7.15)
    (ha : 0 ≤ a) (hs : 0 < s) (hsq : s ^ 2 = a ^ 2 + d ^ 2)
    (hre : a ^ 2 - d ^ 2 = D) (him : 2 * a * d = y) :
    0 ≤ (D + h) * (h * a + y * d) / ((h ^ 2 + y ^ 2) * s ^ 2) ∧
    23 / 20 * (1 - y ^ 2 / 30) ≤ C * ((D + h) * (h * a + y * d) /
      ((h ^ 2 + y ^ 2) * s ^ 2)) := by
  have hangle := angular_bound hwidth ha hs hsq hre him
  have hn : 0 ≤ h * a + y * d := (mul_pos hh hs).le.trans hangle
  have hr := sqrt_pos.mpr hD
  have hc : 0 < C := cosh_pos 1
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ 23 / 20 * (h ^ 2 / (h ^ 2 + y ^ 2) * (√D / s)) :=
      mul_le_mul_of_nonneg_left (factor_bound hh2 hD hD2 hs hsq hre him) (by norm_num)
    _ ≤ C * (D + h) / (h * √D) * (h ^ 2 / (h ^ 2 + y ^ 2) * (√D / s)) :=
      mul_le_mul_of_nonneg_right (prefactor hD hh hhigh) (by positivity)
    _ = C * ((D + h) * (h * s) / ((h ^ 2 + y ^ 2) * s ^ 2)) := by field_simp
    _ ≤ _ := by gcongr

private lemma widths {b : ℝ} (hb : 7.5 ≤ b) :
    0 < π + 4 ∧ 0 < b - π ∧ π + 4 ≤ 4 * (b - π) ∧
    50 ≤ (π + 4) ^ 2 ∧ 75 ≤ 4 * (b - π) ^ 2 ∧ π + 4 ≤ 7.15 := by
  have ha := pi_lt_d2
  have hd : 4.35 ≤ b - π := by linarith
  have hp := pi_gt_d2
  exact ⟨by linarith, by linarith, by linarith, by nlinarith, by nlinarith, by linarith⟩

/-- Real-part lower bound with a uniform quadratic loss for every b ≥ 7.5. -/
theorem kernel_lower {b : ℝ} (hb : 7.5 ≤ b) (y : ℝ) :
    0 ≤ (kernel b ((π : ℂ) + y * Complex.I)).re ∧
    23 / 20 * (1 - y ^ 2 / 30) ≤ C * (kernel b ((π : ℂ) + y * Complex.I)).re := by
  let z := ((b : ℂ) - ((π : ℂ) + y * Complex.I)) ^ (1 / 2 : ℂ)
  have hz : z ^ 2 = (b : ℂ) - ((π : ℂ) + y * Complex.I) := by
    unfold z
    rw [← Complex.cpow_mul_nat]
    norm_num
  have ha : 0 ≤ z.re := by
    unfold z
    rw [one_div, Complex.cpow_inv_two_re]
    exact sqrt_nonneg _
  have hre : z.re ^ 2 - (-z.im) ^ 2 = b - π := by
    have h := congrArg Complex.re hz
    simp [pow_two, Complex.mul_re] at h
    linarith
  have him : 2 * z.re * (-z.im) = y := by
    have h := congrArg Complex.im hz
    simp [pow_two, Complex.mul_im] at h
    linarith
  have hsq : ‖z‖ ^ 2 = z.re ^ 2 + (-z.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  obtain ⟨hh, hD, hwidth, hh2, hD2, hhigh⟩ := widths hb
  have hs : 0 < ‖z‖ := norm_pos_iff.mpr (by
    intro he
    rw [he] at hre
    simp at hre
    linarith)
  have heq : (kernel b ((π : ℂ) + y * Complex.I)).re =
      (b - π + (π + 4)) * ((π + 4) * z.re + y * (-z.im)) /
        (((π + 4) ^ 2 + y ^ 2) * ‖z‖ ^ 2) := by
    change (((b : ℂ) + 4) / ((((π : ℂ) + y * Complex.I) + 4) * z)).re = _
    rw [Complex.div_re, Complex.normSq_mul, Complex.normSq_eq_norm_sq z,
      Complex.normSq_apply]
    norm_num [Complex.mul_re, Complex.mul_im]
    ring
  rw [heq]
  exact real_bound hh hD hwidth hh2 hD2 hhigh ha hs hsq hre him

end Krzyz.Abel.RayPi
