module

public import Krzyz.Interval
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith

/-!
# Bounds on the interval density of §5

The logarithmic derivative of the density is the difference between
the logarithmic derivatives of the numerator and of the distance from t.
It is bounded, uniformly for exterior t, by half the sum of the reciprocal
distances to the two ends.
-/

open Set Filter Topology MeasureTheory
@[expose] public section
noncomputable section
namespace Krzyz.Average.Regularity

variable {l r x y t : ℝ}

lemma weight_pos (hx : x ∈ Ioo l r) : 0 < W l r x :=
  Real.sqrt_pos.2 (mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))

lemma exterior_pos (hlr : l < r) (ht : t ∈ outside l r) : 0 < S l r t := by
  apply Real.sqrt_pos.2
  rcases ht with h | h
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (lt_trans h hlr))
  · exact mul_pos (sub_pos.mpr (lt_trans hlr h)) (sub_pos.mpr h)

lemma separated (hx : x ∈ Ioo l r) (ht : t ∈ outside l r) : x - t ≠ 0 := by
  rcases ht with h | h
  · exact (sub_pos.mpr (lt_trans h hx.1)).ne'
  · exact (sub_neg.mpr (lt_trans hx.2 h)).ne

lemma positive (hx : x ∈ Ioo l r) (ht : t ∈ outside l r) : 0 < density l r x t :=
  div_pos (weight_pos hx) (mul_pos (mul_pos Real.pi_pos (abs_pos.mpr (separated hx ht)))
    (exterior_pos (lt_trans hx.1 hx.2) ht))

lemma ae_exterior : ∀ᵐ t ∂volume.restrict (outside l r), t ∈ outside l r :=
  ae_restrict_mem (measurableSet_Iio.union measurableSet_Ioi)

lemma integrable_of_mass (hm : ∫ t in outside l r, density l r x t = 1) :
    Integrable (density l r x) (volume.restrict (outside l r)) := by
  by_contra h
  exact zero_ne_one ((integral_undef h).symm.trans hm)

lemma integrable_mul {F : ℝ → ℝ} {M : ℝ}
    (hm : ∫ t in outside l r, density l r x t = 1)
    (hF : Continuous F) (hB : ∀ t, |F t| ≤ M) :
    Integrable (fun t => density l r x t * F t) (volume.restrict (outside l r)) :=
  (integrable_of_mass hm).mul_bdd (c := M) hF.aestronglyMeasurable
    (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hB t)

/-- Comparing at two interior points only requires controlling the
ratio of their distances from the exterior point. -/
lemma compare_density (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r) (ht : t ∈ outside l r)
    {C : ℝ} (hc : |y - t| ≤ C * |x - t|) :
    density l r x t ≤ (W l r x * C / W l r y) * density l r y t := by
  have hπ := Real.pi_pos
  have hs := exterior_pos (lt_trans hx.1 hx.2) ht
  have hxt := abs_pos.mpr (separated hx ht)
  have hyt := abs_pos.mpr (separated hy ht)
  have hwx := weight_pos hx
  have hwy := weight_pos hy
  unfold density
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hc hwx.le]

/-- Position-dependent logarithmic derivative bound. -/
def speed (l r x : ℝ) := (1 / (x - l) + 1 / (r - x)) / 2

/-- Logarithmic derivative of the numerator. -/
def drift (l r x : ℝ) := (1 / (x - l) - 1 / (r - x)) / 2

/-- Logarithmic derivative of the density. -/
def rate (l r x t : ℝ) := drift l r x + 1 / (t - x)

lemma speed_pos (hx : x ∈ Ioo l r) : 0 < speed l r x :=
  half_pos (add_pos (one_div_pos.mpr (sub_pos.mpr hx.1)) (one_div_pos.mpr (sub_pos.mpr hx.2)))

lemma abs_rate_le (hx : x ∈ Ioo l r) (ht : t ∈ outside l r) :
    |rate l r x t| ≤ speed l r x := by
  have ha : 0 < x - l := sub_pos.mpr hx.1
  have hb : 0 < r - x := sub_pos.mpr hx.2
  have h : -(1 / (x - l)) ≤ 1 / (t - x) ∧ 1 / (t - x) ≤ 1 / (r - x) := by
    rcases ht with h | h
    · have hc : x - l ≤ x - t := sub_le_sub_left (le_of_lt h) _
      rw [show t - x = -(x - t) by ring, div_neg]
      exact ⟨neg_le_neg (one_div_le_one_div_of_le ha hc),
        le_trans (neg_nonpos.mpr (one_div_pos.mpr (ha.trans_le hc)).le) (one_div_pos.mpr hb).le⟩
    · have hc : r - x ≤ t - x := sub_le_sub_right (le_of_lt h) _
      exact ⟨le_trans (neg_nonpos.mpr (one_div_pos.mpr ha).le)
        (one_div_pos.mpr (hb.trans_le hc)).le, one_div_le_one_div_of_le hb hc⟩
  unfold rate drift speed
  exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩

lemma weight_derivative (hx : x ∈ Ioo l r) :
    HasDerivAt (W l r) (W l r x * drift l r x) x := by
  have ha := sub_pos.mpr hx.1
  have hb := sub_pos.mpr hx.2
  have d := (((hasDerivAt_id' x).sub_const l).mul
    ((hasDerivAt_id' x).const_sub r)).sqrt (mul_pos ha hb).ne'
  have hw := weight_pos hx
  have hw2 : W l r x ^ 2 = (x - l) * (r - x) := Real.sq_sqrt (mul_pos ha hb).le
  convert! d using 1
  change W l r x * drift l r x = (1 * (r - x) + (x - l) * -1) / (2 * W l r x)
  unfold drift
  field_simp
  rw [hw2]
  ring

private lemma abs_derivative (hne : x - t ≠ 0) :
    HasDerivAt (fun y => |y - t|) (|x - t| / (x - t)) x := by
  rcases lt_or_gt_of_ne hne with h | h
  · have d := (hasDerivAt_abs_neg h).comp x ((hasDerivAt_id' x).sub_const t)
    simpa only [Function.comp_def, abs_of_neg h, neg_div, div_self hne, mul_one] using d
  · have d := (hasDerivAt_abs_pos h).comp x ((hasDerivAt_id' x).sub_const t)
    simpa [Function.comp_def, abs_of_pos h, hne] using d

lemma density_derivative (hx : x ∈ Ioo l r) (ht : t ∈ outside l r) :
    HasDerivAt (fun y => density l r y t) (density l r x t * rate l r x t) x := by
  have hne := separated hx ht
  let D (y : ℝ) := Real.pi * |y - t| * S l r t
  have hd : D x ≠ 0 := (mul_pos (mul_pos Real.pi_pos (abs_pos.mpr hne))
    (exterior_pos (lt_trans hx.1 hx.2) ht)).ne'
  have d : HasDerivAt D (D x / (x - t)) x := by
    convert ((abs_derivative hne).const_mul Real.pi).mul_const (S l r t) using 1
    unfold D
    ring
  convert! (weight_derivative hx).div d hd using 1
  change W l r x / D x * (drift l r x + 1 / (t - x)) =
    (W l r x * drift l r x * D x - W l r x * (D x / (x - t))) / D x ^ 2
  rw [show t - x = -(x - t) by ring]
  field_simp
  ring

end Krzyz.Average.Regularity
