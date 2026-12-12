module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section
noncomputable section

namespace Krzyz.Height

/-- The scalar summand in the inverse-phase boundary calculation. -/
def kernel (b a : ℝ) : ℝ := Real.sinh b / (b * (Real.cosh b - a))

lemma denominator_pos {b a : ℝ} (hb : 0 < b) (ha : a ≤ 1) :
    0 < b * (Real.cosh b - a) := by
  apply mul_pos hb
  have hcosh : 1 < Real.cosh b := (Real.one_lt_cosh).2 hb.ne'
  linarith

lemma kernel_hasDerivAt (a b : ℝ) (hb : 0 < b) (ha : a ≤ 1) :
    HasDerivAt (fun x : ℝ => kernel x a)
      (((Real.cosh b) * (b * (Real.cosh b - a)) -
        (Real.sinh b) * (Real.cosh b - a + b * Real.sinh b)) /
        (b * (Real.cosh b - a)) ^ 2) b := by
  have hnum := Real.hasDerivAt_sinh b
  have hden : HasDerivAt (fun x : ℝ => x * (Real.cosh x - a))
      (Real.cosh b - a + b * Real.sinh b) b := by
    convert (hasDerivAt_id b).mul ((Real.hasDerivAt_cosh b).sub_const a) using 1
    · funext x
      simp [id_eq]
    · simp [id_eq]
  have hden0 : b * (Real.cosh b - a) ≠ 0 := (denominator_pos hb ha).ne'
  have h := hnum.div hden hden0
  convert h using 1
  · funext x
    rfl

/-- The quotient-rule numerator, in the form used by the manuscript. -/
lemma kernel_deriv_formula (a b : ℝ) (hb : 0 < b) (ha : a ≤ 1) :
    deriv (fun x : ℝ => kernel x a) b =
      (b * (1 - a * Real.cosh b) - Real.sinh b * (Real.cosh b - a)) /
        (b * (Real.cosh b - a)) ^ 2 := by
  rw [(kernel_hasDerivAt a b hb ha).deriv]
  congr 1
  nlinarith [Real.cosh_sq_sub_sinh_sq b]

/-- The real kernel has strictly negative derivative on its natural domain. -/
lemma kernel_deriv_neg {a b : ℝ} (hb : 0 < b) (ha₀ : -1 ≤ a) (ha₁ : a ≤ 1) :
    deriv (fun x : ℝ => kernel x a) b < 0 := by
  rw [kernel_deriv_formula a b hb ha₁]
  have hcosh : 1 < Real.cosh b := (Real.one_lt_cosh).2 hb.ne'
  have hsinh : b < Real.sinh b := (Real.self_lt_sinh_iff).2 hb
  have hden : 0 < b * (Real.cosh b - a) := denominator_pos hb ha₁
  have hca : 0 < Real.cosh b - a := by linarith
  have hbase : 1 - a * Real.cosh b ≤ Real.cosh b - a := by
    have h1 : 0 ≤ 1 + a := by linarith
    have h2 : 0 ≤ Real.cosh b - 1 := by linarith
    have hmul := mul_nonneg h1 h2
    nlinarith
  have hnum : b * (1 - a * Real.cosh b) - Real.sinh b * (Real.cosh b - a) < 0 := by
    have hfirst : b * (1 - a * Real.cosh b) ≤ b * (Real.cosh b - a) :=
      mul_le_mul_of_nonneg_left hbase (le_of_lt hb)
    have hsecond : b * (Real.cosh b - a) < Real.sinh b * (Real.cosh b - a) :=
      mul_lt_mul_of_pos_right hsinh hca
    linarith
  exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos hden)

/-- Thus each scalar summand is strictly decreasing in `b>0`. -/
lemma kernel_strictAntiOn (a : ℝ) (ha₀ : -1 ≤ a) (ha₁ : a ≤ 1) :
    StrictAntiOn (fun b : ℝ => kernel b a) (Set.Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ))
  · intro b hb
    exact (kernel_hasDerivAt a b hb (by linarith)).continuousAt.continuousWithinAt
  · intro b hb
    have hb' : 0 < b := by simpa [Set.mem_Ioi] using hb
    exact kernel_deriv_neg hb' ha₀ ha₁

/-- The phase summand after the manuscript's scaling `b = y/n`. -/
def scaledKernel (n y a : ℝ) : ℝ := kernel (y / n) a / n

lemma scaledKernel_eq {n y a : ℝ} (hn : 0 < n) :
    scaledKernel n y a = Real.sinh (y / n) / (y * (Real.cosh (y / n) - a)) := by
  unfold scaledKernel kernel
  rw [div_div, div_mul_eq_mul_div, div_mul_cancel₀ _ hn.ne']

/-- A finite positive combination of the scaled phase terms.
In §2, each c i is cos ((x - uᵢ) / n) at the given x. -/
def weightedRatio {ι : Type*} (s : Finset ι) (weight c : ι → ℝ)
    (n y : ℝ) : ℝ := ∑ i ∈ s, weight i * scaledKernel n y (c i)

variable {ι : Type*} {s : Finset ι} {weight c : ι → ℝ} {n y : ℝ}

lemma weightedRatio_hasDerivAt (hn : 0 < n) (hy : 0 < y) (ha : ∀ i ∈ s, c i ≤ 1) :
    HasDerivAt (fun z : ℝ => weightedRatio s weight c n z)
      (∑ i ∈ s, weight i *
        ((deriv (fun b => kernel b (c i)) (y / n) * (1 / n)) / n)) y := by
  unfold weightedRatio
  apply HasDerivAt.fun_sum
  intro i hi
  have hd := (kernel_hasDerivAt (c i) (y / n) (div_pos hy hn) (ha i hi)).differentiableAt
  have hlin : HasDerivAt (fun z : ℝ => z / n) (1 / n) y :=
    (hasDerivAt_id' y).div_const n
  exact ((hd.hasDerivAt.comp y hlin).div_const n).const_mul (weight i)

lemma weightedRatio_deriv_neg (hs : s.Nonempty) (hn : 0 < n) (hy : 0 < y)
    (hw : ∀ i ∈ s, 0 < weight i)
    (ha₀ : ∀ i ∈ s, -1 ≤ c i) (ha₁ : ∀ i ∈ s, c i ≤ 1) :
    deriv (fun z => weightedRatio s weight c n z) y < 0 := by
  rw [(weightedRatio_hasDerivAt hn hy ha₁).deriv]
  apply Finset.sum_neg _ hs
  intro i hi
  have hk := kernel_deriv_neg (div_pos hy hn) (ha₀ i hi) (ha₁ i hi)
  exact mul_neg_of_pos_of_neg (hw i hi) (div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos hk (one_div_pos.mpr hn)) hn)

/-- At a positive solution Im Y(x+iy) = y, the vertical derivative of
y − Im Y(x+iy) is strictly positive. -/
theorem crossing_transverse_slope_pos (hs : s.Nonempty) (hn : 0 < n) (hy : 0 < y)
    (hw : ∀ i ∈ s, 0 < weight i)
    (ha₀ : ∀ i ∈ s, -1 ≤ c i) (ha₁ : ∀ i ∈ s, c i ≤ 1)
    (hc : weightedRatio s weight c n y = 1) :
    0 < deriv (fun z => z - z * weightedRatio s weight c n z) y := by
  have hr := (weightedRatio_hasDerivAt (weight := weight) hn hy ha₁).differentiableAt
  have hd := (hasDerivAt_id' y).fun_sub ((hasDerivAt_id' y).fun_mul hr.hasDerivAt)
  rw [hd.deriv, hc]
  linarith [mul_neg_of_pos_of_neg hy (weightedRatio_deriv_neg hs hn hy hw ha₀ ha₁)]

end Krzyz.Height
