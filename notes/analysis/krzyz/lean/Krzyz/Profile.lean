module

public import Krzyz.Recover
public import Krzyz.Curvature
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The one-atom phase for the model profile

Section 4 of the inverse phase argument uses the unit mass at angle zero.
We compute its critical points and the image of the central interval's
endpoints. The derivative of the sine of a local inverse involves no
division by a cosine, including arbitrarily near a critical value.
-/

open Complex Filter Topology Set
open scoped Real

@[expose] public section
noncomputable section
namespace Krzyz.Profile

open Krzyz.Phase
open Krzyz.Slit (upper upper_open)

/-- The model of period `2π`, with a single atom of mass one. -/
abbrev atoms : Atoms 1 (exampleFn 1) := modelAtoms (by decide)

/-- Half the length of the image interval in §4. -/
def R : ℝ := 1 + π / 2

theorem R_pos : 0 < R := by unfold R; positivity

theorem R_lt_pi : R < π := by unfold R; linarith [Real.pi_gt_three]

lemma node_eq (j : Fin 1) : atoms.node j = 1 := by
  simpa [atoms, modelAtoms] using root_pow (n := 1) (by decide) j

lemma mass_eq (j : Fin 1) : atoms.mass j = 1 := by
  simp [atoms, modelAtoms]

/-- Both sides use totalized division. For derivatives we require regularity. -/
theorem Y_eq (z : ℂ) : Y atoms 1 z = -cot (z / 2) := by
  simp only [Y, Fin.sum_univ_one, mass_eq, ofReal_one, one_mul, node_eq, term, herglotz,
    Phase.lift, Nat.cast_one, div_one]
  rw [cot_eq_exp_ratio, show 2 * I * (z / 2) = I * z by ring, div_mul_eq_div_div,
    div_I, add_comm _ (1 : ℂ)]
  ring

theorem Q_eq (z : ℂ) : Q atoms 1 z = z + cot (z / 2) := by
  rw [Q, Y_eq, sub_neg_eq_add]

theorem Q_neg (z : ℂ) : Q atoms 1 (-z) = -Q atoms 1 z := by
  rw [Q_eq, Q_eq, neg_div, cot, cot, cos_neg, sin_neg, div_neg]
  ring

theorem pole_iff (z : ℂ) :
    ¬ RegularAt atoms 1 z ↔ ∃ k : ℤ, (k : ℂ) * (2 * π) = z := by
  simp only [RegularAt, node_eq, one_mul, Phase.lift, Nat.cast_one, div_one,
    forall_const, Ne, not_not, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, mul_right_cancel₀ I_ne_zero (by rw [mul_comm z I, hk]; ring)⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by ring⟩

theorem regular_iff (z : ℂ) : RegularAt atoms 1 z ↔ cos z ≠ 1 := by
  rw [Ne, Complex.cos_eq_one_iff, ← pole_iff, not_not]

theorem regular_real_iff (x : ℝ) : RegularAt atoms 1 x ↔ Real.cos x ≠ 1 := by
  rw [regular_iff, ← ofReal_cos, ← ofReal_one, Ne, ofReal_inj]

theorem pole_real_iff (x : ℝ) :
    ¬ RegularAt atoms 1 x ↔ ∃ k : ℤ, (k : ℝ) * (2 * π) = x := by
  rw [regular_real_iff, not_ne_iff, Real.cos_eq_one_iff]

lemma slope_eq (w : ℂ) : Phase.slope atoms 1 w = -2 * w / (1 - w) ^ 2 - 1 := by
  simp only [Phase.slope, Fin.sum_univ_one, node_eq, one_mul, mass_eq, ofReal_one, Nat.cast_one]

/-- The zero condition on the rational slope from §1 holds for the model. -/
theorem slope_roots (w : ℂ) (h : Phase.slope atoms 1 w = 0) : ‖w‖ = 1 := by
  rw [slope_eq, sub_eq_zero] at h
  have hw : 1 - w ≠ 0 := by
    intro he
    simp [he] at h
  have hsq : w ^ 2 = -1 := by
    have he := (div_eq_iff (pow_ne_zero 2 hw)).mp h
    linear_combination -he
  have he := congrArg norm hsq
  rw [norm_pow, norm_neg, norm_one] at he
  nlinarith [norm_nonneg w]

theorem nonreal_slope_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    Phase.slope atoms 1 (Phase.lift 1 z) ≠ 0 :=
  fun h => lift_norm_ne_one (by decide : 1 ≤ 1) hz (slope_roots _ h)

theorem nonreal_Q_deriv_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    deriv (Q atoms 1) z ≠ 0 :=
  nonreal_deriv_ne_zero atoms (by decide) slope_roots hz

private lemma cos_mul_lift (z : ℂ) :
    cos z * (2 * Phase.lift 1 z) = (Phase.lift 1 z) ^ 2 + 1 := by
  simp only [Phase.lift, Nat.cast_one, div_one, mul_comm I z, Complex.cos, neg_mul, exp_neg]
  field_simp

theorem slope_lift_eq {z : ℂ} (hz : RegularAt atoms 1 z) :
    Phase.slope atoms 1 (Phase.lift 1 z) = cos z / (1 - cos z) := by
  have hden : 1 - Phase.lift 1 z ≠ 0 := sub_ne_zero.mpr
    (show Phase.lift 1 z ≠ 1 by simpa only [node_eq, one_mul] using hz 0).symm
  have hc := sub_ne_zero.mpr ((regular_iff z).mp hz).symm
  rw [slope_eq]
  field_simp
  linear_combination cos_mul_lift z

theorem hasDerivAt_Q_model {z : ℂ} (hz : RegularAt atoms 1 z) :
    HasDerivAt (Q atoms 1) (-cos z / (1 - cos z)) z := by
  simpa only [slope_lift_eq hz, Nat.cast_one, div_one, neg_div] using
    hasDerivAt_Q atoms (by decide : 1 ≤ 1) hz

/-! ## The physical interval and its endpoints -/

theorem realSlope_eq {x : ℝ} (hx : RegularAt atoms 1 x) :
    realSlope atoms 1 x = Real.cos x / (1 - Real.cos x) := by
  apply ofReal_injective
  rw [ofReal_realSlope atoms hx, slope_lift_eq hx]
  push_cast
  rfl

lemma denom_pos {x : ℝ} (hx : RegularAt atoms 1 x) : 0 < 1 - Real.cos x :=
  sub_pos.mpr (lt_of_le_of_ne (Real.cos_le_one x) ((regular_real_iff x).mp hx))

theorem realSlope_pos_iff {x : ℝ} (hx : RegularAt atoms 1 x) :
    0 < realSlope atoms 1 x ↔ 0 < Real.cos x := by
  rw [realSlope_eq hx, lt_div_iff₀ (denom_pos hx), zero_mul]

theorem realSlope_neg_iff {x : ℝ} (hx : RegularAt atoms 1 x) :
    realSlope atoms 1 x < 0 ↔ Real.cos x < 0 := by
  rw [realSlope_eq hx, div_lt_iff₀ (denom_pos hx), zero_mul]

theorem realSlope_zero_iff {x : ℝ} (hx : RegularAt atoms 1 x) :
    realSlope atoms 1 x = 0 ↔ Real.cos x = 0 := by
  rw [realSlope_eq hx, div_eq_iff (denom_pos hx).ne', zero_mul]

/-- In the manuscript the poles count as part of `{s > 1}`. -/
theorem active_iff (x : ℝ) :
    (¬ RegularAt atoms 1 x ∨ 0 < realSlope atoms 1 x) ↔ 0 < Real.cos x := by
  by_cases hx : RegularAt atoms 1 x
  · rw [realSlope_pos_iff hx, or_iff_right (not_not.mpr hx)]
  · have hc : Real.cos x = 1 := not_ne_iff.mp (mt (regular_real_iff x).mpr hx)
    simp [hx, hc]

theorem active_central {x : ℝ} (hx : x ∈ Ioo (-(π / 2)) (π / 2)) :
    ¬ RegularAt atoms 1 x ∨ 0 < realSlope atoms 1 x :=
  (active_iff x).mpr (Real.cos_pos_of_mem_Ioo hx)

/-- Every positive physical interval is a translate of the central one. -/
theorem active_iff_translate (x : ℝ) :
    (¬ RegularAt atoms 1 x ∨ 0 < realSlope atoms 1 x) ↔
      ∃ k : ℤ, x - k * (2 * π) ∈ Ioo (-(π / 2)) (π / 2) := by
  rw [active_iff]
  constructor
  · intro hp
    obtain ⟨k, hk, _⟩ := existsUnique_sub_zsmul_mem_Ico
      (show 0 < 2 * π by positivity) x (-(π / 2))
    rw [zsmul_eq_mul] at hk
    rw [← Real.cos_sub_int_mul_two_pi x k] at hp
    refine ⟨k, lt_of_le_of_ne hk.1 ?_, ?_⟩
    · intro he
      rw [← he, Real.cos_neg, Real.cos_pi_div_two] at hp
      exact (lt_irrefl _ hp)
    · by_contra! he
      exact hp.not_ge (Real.cos_nonpos_of_pi_div_two_le_of_le he (by linarith [hk.2]))
  · rintro ⟨k, hk⟩
    rw [← Real.cos_sub_int_mul_two_pi x k]
    exact Real.cos_pos_of_mem_Ioo hk

theorem pole_zero : ¬ RegularAt atoms 1 0 := by
  simp [regular_iff]

theorem pole_zero_node : atoms.node 0 * Phase.lift 1 0 = 1 := by
  simp [node_eq, Phase.lift]

theorem regular_central_iff {x : ℝ} (hx : x ∈ Icc (-(π / 2)) (π / 2)) :
    RegularAt atoms 1 x ↔ x ≠ 0 := by
  rw [regular_real_iff, Ne, Real.cos_eq_one_iff_of_lt_of_lt
    (by linarith [hx.1, Real.pi_pos]) (by linarith [hx.2, Real.pi_pos])]

theorem one_pole :
    ∃! x : ℝ, x ∈ Ioo (-(π / 2)) (π / 2) ∧ ¬ RegularAt atoms 1 x := by
  have hp : 0 < π / 2 := by positivity
  refine ⟨0, ⟨⟨neg_lt_zero.mpr hp, hp⟩, by simpa using pole_zero⟩, ?_⟩
  rintro x ⟨hx, hn⟩
  exact not_ne_iff.mp (mt (regular_central_iff (Ioo_subset_Icc_self hx)).mpr hn)

theorem regular_pi_div_two : RegularAt atoms 1 ((π / 2 : ℝ) : ℂ) := by
  simp [regular_iff]

theorem regular_neg_pi_div_two : RegularAt atoms 1 ((-(π / 2) : ℝ) : ℂ) := by
  simp [regular_iff]

theorem realSlope_pi_div_two : realSlope atoms 1 (π / 2) = 0 := by
  exact (realSlope_zero_iff regular_pi_div_two).mpr Real.cos_pi_div_two

theorem realSlope_neg_pi_div_two : realSlope atoms 1 (-(π / 2)) = 0 := by
  rw [realSlope_zero_iff regular_neg_pi_div_two, Real.cos_neg, Real.cos_pi_div_two]

theorem Q_pi_div_two : Q atoms 1 ((π / 2 : ℝ) : ℂ) = R := by
  have ht : Real.cot (π / 4) = 1 := by
    rw [← Real.tan_inv_eq_cot, Real.tan_pi_div_four, inv_one]
  rw [Q_eq, show (((π / 2 : ℝ) : ℂ) / 2) = ((π / 4 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cot, ht, R]
  push_cast
  ring

theorem Q_neg_pi_div_two : Q atoms 1 ((-(π / 2) : ℝ) : ℂ) = -(R : ℂ) := by
  rw [ofReal_neg, Q_neg, Q_pi_div_two]

/-! ## Differentiation along either inverse branch -/

/-- Differentiating `Q ∘ X = id` gives the derivative of `sin ∘ X`
directly. This applies both to the primary inverse and to a local
inverse over the slit plane. -/
theorem hasDerivAt_sin_inverse {X : ℂ → ℂ} {q : ℂ}
    (hX : DifferentiableAt ℂ X q) (hz : RegularAt atoms 1 (X q))
    (hinv : Q atoms 1 ∘ X =ᶠ[𝓝 q] id) :
    HasDerivAt (sin ∘ X) (cos (X q) - 1) q := by
  have h := (((hasDerivAt_Q_model hz).comp q hX.hasDerivAt).congr_of_eventuallyEq
    hinv.symm).unique (hasDerivAt_id q)
  rw [div_mul_eq_mul_div, div_eq_iff (sub_ne_zero.mpr ((regular_iff _).mp hz).symm),
    one_mul, neg_mul] at h
  have he : cos (X q) * deriv X q = cos (X q) - 1 := by linear_combination -h
  rw [← he]
  exact (Complex.hasDerivAt_sin (X q)).comp q hX.hasDerivAt

theorem hasDerivAt_sin_primary {X : ℂ → ℂ} (hX : IsPrimary atoms 1 X)
    {q : ℂ} (hq : q ∈ upper) :
    HasDerivAt (sin ∘ X) (cos (X q) - 1) q := by
  refine hasDerivAt_sin_inverse (hX.1 q hq).differentiableAt
    (regular_nonreal atoms (by decide) (ne_of_gt (hX.2 q hq).1)) ?_
  filter_upwards [upper_open.mem_nhds hq] with w hw using (hX.2 w hw).2.1

/-! ## Real coordinates on the boundary graph -/

theorem sin_re (z : ℂ) : (sin z).re = Real.sin z.re * Real.cosh z.im := by
  rw [Complex.sin_eq]
  simp [sin_ofReal_re]

theorem sin_im (z : ℂ) : (sin z).im = Real.cos z.re * Real.sinh z.im := by
  rw [Complex.sin_eq]
  simp [cos_ofReal_re, sinh_ofReal_re]

theorem cos_re (z : ℂ) : (cos z).re = Real.cos z.re * Real.cosh z.im := by
  rw [Complex.cos_eq]
  simp [cos_ofReal_re]

theorem cos_im (z : ℂ) : (cos z).im = -(Real.sin z.re * Real.sinh z.im) := by
  rw [Complex.cos_eq]
  simp [sin_ofReal_re, sinh_ofReal_re]

private lemma twice_normSq_sin (z : ℂ) :
    2 * normSq (sin z) = Real.cosh (2 * z.im) - Real.cos (2 * z.re) := by
  rw [normSq_apply, sin_re, sin_im, Real.cosh_two_mul, Real.cos_two_mul,
    Real.cosh_sq, Real.cos_sq']
  linear_combination
    2 * Real.sin z.re ^ 2 * Real.cosh_sq_sub_sinh_sq z.im +
    2 * Real.sinh z.im ^ 2 * Real.sin_sq_add_cos_sq z.re

private lemma cot_re (z : ℂ) :
    (cot z).re = Real.sin (2 * z.re) / (Real.cosh (2 * z.im) - Real.cos (2 * z.re)) := by
  rw [cot, div_re, ← add_div, ← mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0),
    twice_normSq_sin, sin_re, sin_im, cos_re, cos_im, Real.sin_two_mul]
  congr 1
  linear_combination 2 * Real.sin z.re * Real.cos z.re * Real.cosh_sq_sub_sinh_sq z.im

private lemma cot_im (z : ℂ) :
    (cot z).im = -Real.sinh (2 * z.im) / (Real.cosh (2 * z.im) - Real.cos (2 * z.re)) := by
  rw [cot, div_im, ← sub_div, ← mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0),
    twice_normSq_sin, sin_re, sin_im, cos_re, cos_im, Real.sinh_two_mul]
  congr 1
  linear_combination -2 * Real.sinh z.im * Real.cosh z.im * Real.sin_sq_add_cos_sq z.re

theorem Q_re (z : ℂ) :
    (Q atoms 1 z).re = z.re + Real.sin z.re / (Real.cosh z.im - Real.cos z.re) := by
  rw [Q_eq, add_re, cot_re]
  simp [← ofReal_ofNat, div_ofReal_re, div_ofReal_im, two_mul, add_halves]

theorem Q_im (z : ℂ) :
    (Q atoms 1 z).im = z.im - Real.sinh z.im / (Real.cosh z.im - Real.cos z.re) := by
  rw [Q_eq, add_im, cot_im, neg_div, ← sub_eq_add_neg]
  simp [← ofReal_ofNat, div_ofReal_re, div_ofReal_im, two_mul, add_halves]

/-- The height equation in §4, characterized by the reality of the image. -/
theorem Q_im_zero_iff {z : ℂ} (hy : 0 < z.im) :
    (Q atoms 1 z).im = 0 ↔ Real.cos z.re = Real.cosh z.im - Real.sinh z.im / z.im := by
  have hd := (sub_pos.mpr ((Real.cos_le_one z.re).trans_lt
    (Real.one_lt_cosh.mpr hy.ne'))).ne'
  rw [Q_im, sub_eq_zero, eq_div_iff hd, eq_sub_iff_add_eq, add_comm (Real.cos z.re),
    ← eq_sub_iff_add_eq, div_eq_iff hy.ne', mul_comm z.im, eq_comm]

theorem boundary_coords {z : ℂ} (hy : 0 < z.im) (hq : (Q atoms 1 z).im = 0) :
    Real.cos z.re = Real.cosh z.im - Real.sinh z.im / z.im ∧
    (Q atoms 1 z).re = z.re + z.im * Real.sin z.re / Real.sinh z.im := by
  have he := (Q_im_zero_iff hy).mp hq
  refine ⟨he, ?_⟩
  rw [Q_re, he, sub_sub_cancel, div_div_eq_mul_div, mul_comm (Real.sin _)]

theorem boundary_eqs {x y : ℝ} (hy : 0 < y)
    (hq : (Q atoms 1 ((x : ℂ) + (y : ℂ) * I)).im = 0) :
    Real.cos x = Real.cosh y - Real.sinh y / y ∧
    (Q atoms 1 ((x : ℂ) + (y : ℂ) * I)).re = x + y * Real.sin x / Real.sinh y := by
  simpa using boundary_coords (by simpa using hy) hq

end Krzyz.Profile
