module

public import Krzyz.GraphSlit
public import Krzyz.Profile

/-!
# Boundary derivatives of both model sines

On either inverse branch the derivative of its sine is the cosine minus
one. This identity on the open half-plane gives finite limits even at
the critical values, without a bound on the inverse derivative there.
We also locate the real inverse on each side of the central slit.
-/

open Set Filter Topology Complex Asymptotics
open scoped Real

@[expose] public section
noncomputable section
namespace Krzyz.Profile

open Krzyz.Phase
open Krzyz.Slit (upper upper_open)

private lemma sin_deriv_limit {Y : ℂ → ℂ} {t : ℝ} {y : ℂ}
    (hd : ∀ q ∈ upper, HasDerivAt (sin ∘ Y) (cos (Y q) - 1) q)
    (hy : Tendsto Y (𝓝[upper] (t : ℂ)) (𝓝 y)) :
    Tendsto (deriv (sin ∘ Y)) (𝓝[upper] (t : ℂ)) (𝓝 (cos y - 1)) := by
  apply (((Complex.continuous_cos.tendsto y).comp hy).sub_const 1).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz using (hd z hz).deriv.symm

/-! ## The primary branch -/

variable (g : Graph atoms 1) {X : ℂ → ℂ}

theorem sin_X_analytic (hX : IsPrimary atoms 1 X) :
    AnalyticOnNhd ℂ (sin ∘ X) upper :=
  fun q hq => Complex.analyticAt_sin.comp (hX.1 q hq)

theorem sin_X_limit (hX : IsPrimary atoms 1 X) (t : ℝ) :
    Tendsto (sin ∘ X) (𝓝[upper] (t : ℂ)) (𝓝 (sin (g.X₀ t))) :=
  (Complex.continuous_sin.tendsto _).comp (g.X₀_approach hX t)

theorem sin_X_deriv_limit (hX : IsPrimary atoms 1 X) (t : ℝ) :
    Tendsto (deriv (sin ∘ X)) (𝓝[upper] (t : ℂ)) (𝓝 (cos (g.X₀ t) - 1)) :=
  sin_deriv_limit (fun _ hq => hasDerivAt_sin_primary hX hq) (g.X₀_approach hX t)

theorem hasDerivAt_sin_X₀ (t : ℝ) :
    HasDerivAt (sin ∘ g.X₀) (cos (g.X₀ t) - 1) t := by
  obtain ⟨X, hX⟩ := primary atoms g.hn
  exact Slit.hasDerivAt_trace (sin_X_analytic hX) (sin_X_limit g hX) t
    (sin_X_deriv_limit g hX t)

theorem sin_X_linear (hX : IsPrimary atoms 1 X) (t : ℝ) :
    (fun z => sin (X z) - sin (g.X₀ t)) =O[𝓝[upper] (t : ℂ)] (fun z => ‖z - t‖) :=
  Slit.isBigO_sub_trace (sin_X_analytic hX) (sin_X_limit g hX) t (sin_X_deriv_limit g hX t)

/-! ## The central slit -/

lemma slit_χ_left : g.χ (-(π / 2)) = -R := by
  have hw := (g.inactive _).mpr ⟨regular_neg_pi_div_two, realSlope_neg_pi_div_two.le⟩
  apply Complex.ofReal_injective
  rw [← g.trace, ofReal_neg R]
  simpa only [graphPoint, hw, ofReal_zero, zero_mul, add_zero] using Q_neg_pi_div_two

lemma slit_χ_right : g.χ (π / 2) = R := by
  have hw := (g.inactive _).mpr ⟨regular_pi_div_two, realSlope_pi_div_two.le⟩
  apply Complex.ofReal_injective
  rw [← g.trace]
  simpa only [graphPoint, hw, ofReal_zero, zero_mul, add_zero] using Q_pi_div_two

variable {g} (s : g.SlitData (-(π / 2)) 0 (π / 2) 0)

theorem Q_Z {q : ℂ} (hq : q ∈ Slit.target (-R) R) : Q atoms 1 (s.Z q) = q := by
  rw [← slit_χ_left g, ← slit_χ_right g] at hq
  have hs := s.solves q hq
  have hne : s.Z q ≠ ((0 : ℝ) : ℂ) :=
    sub_ne_zero.mp ((g.lensData s.arc s.pole).onePole.quotient.den_ne hs)
  exact ((g.lensData s.arc s.pole).onePole.value hne).symm.trans
    ((g.lensData s.arc s.pole).onePole.quotient.value hs)

theorem hasDerivAt_sin_Z {q : ℂ} (hq : q ∈ upper) :
    HasDerivAt (sin ∘ s.Z) (cos (s.Z q) - 1) q := by
  refine hasDerivAt_sin_inverse (s.analytic_upper q hq).differentiableAt
    (regular_nonreal atoms g.hn (s.neg_im_upper hq).ne) ?_
  filter_upwards [upper_open.mem_nhds hq] with z hz
  exact Q_Z s (Slit.mem_target.mpr (Or.inl (ne_of_gt hz)))

theorem sin_Z_analytic : AnalyticOnNhd ℂ (sin ∘ s.Z) upper :=
  fun q hq => Complex.analyticAt_sin.comp (s.analytic_upper q hq)

theorem sin_Z_limit (t : ℝ) :
    Tendsto (sin ∘ s.Z) (𝓝[upper] (t : ℂ)) (𝓝 (sin (s.Z₀ t))) :=
  (Complex.continuous_sin.tendsto _).comp (s.limit t)

theorem sin_Z_deriv_limit (t : ℝ) :
    Tendsto (deriv (sin ∘ s.Z)) (𝓝[upper] (t : ℂ)) (𝓝 (cos (s.Z₀ t) - 1)) :=
  sin_deriv_limit (fun _ hq => hasDerivAt_sin_Z s hq) (s.limit t)

theorem hasDerivAt_sin_Z₀ (t : ℝ) :
    HasDerivAt (sin ∘ s.Z₀) (cos (s.Z₀ t) - 1) t :=
  Slit.hasDerivAt_trace (sin_Z_analytic s) (sin_Z_limit s) t (sin_Z_deriv_limit s t)

theorem sin_Z_linear (t : ℝ) :
    (fun z => sin (s.Z z) - sin (s.Z₀ t)) =O[𝓝[upper] (t : ℂ)] (fun z => ‖z - t‖) :=
  Slit.isBigO_sub_trace (sin_Z_analytic s) (sin_Z_limit s) t (sin_Z_deriv_limit s t)

/-! ## Exterior real coordinates -/

variable {t x : ℝ}

private lemma real_phase (x : ℝ) :
    Q atoms 1 x = ((x + Real.cot (x / 2) : ℝ) : ℂ) := by
  rw [Q_eq, ofReal_add, ofReal_cot, ofReal_div, ofReal_ofNat]

private lemma exterior_solution (ht : t ∈ Average.outside (-R) R)
    (hx : x ∈ Icc (-(π / 2)) (π / 2)) (hne : x ≠ 0) (he : Q atoms 1 x = t) :
    s.Z t = (x : ℂ) := by
  have hq : (t : ℂ) ∈ Slit.target (g.χ (-(π / 2))) (g.χ (π / 2)) := by
    rw [slit_χ_left, slit_χ_right]
    exact Slit.mem_target.mpr (Or.inr ht)
  let d := g.lensData s.arc s.pole
  have hn : (x : ℂ) ≠ ((0 : ℝ) : ℂ) := ofReal_injective.ne hne
  symm
  apply (s.inverse _ hq).2
  refine ⟨d.real_mem hx, (div_eq_iff (show d.onePole.quotient.D x ≠ 0 from
    sub_ne_zero.mpr hn)).mp ?_⟩
  exact (d.onePole.value hn).trans he

/-- The right exterior branch is real and strictly inside the positive
half of the lens. -/
theorem Z_right (ht : R < t) :
    (s.Z t).im = 0 ∧ (s.Z t).re ∈ Ioo 0 (π / 2) ∧
      t = (s.Z t).re + Real.cot ((s.Z t).re / 2) := by
  have hq : (t : ℂ) ∈ Slit.target (-R) R := Slit.mem_target.mpr (Or.inr (Or.inr ht))
  have he := Q_Z s hq
  rw [← slit_χ_left g, ← slit_χ_right g] at hq
  have hi := s.im_real_outside t (Or.inr (show g.χ (π / 2) < t by rwa [slit_χ_right]))
  have hm : s.Z t ∈ lens g.w (-(π / 2)) (π / 2) := (s.solves _ hq).1
  let d := g.lensData s.arc s.pole
  have hx := d.open_of_positive hm.1 ((abs_nonneg _).trans_lt
    (d.strict_height hm (by rwa [he])))
  refine ⟨hi, ⟨?_, hx.2⟩, ?_⟩
  · by_contra! hn
    have hs := Real.sin_nonpos_of_nonpos_of_neg_pi_le hn (by linarith [hx.1, Real.pi_pos])
    have hr := congrArg Complex.re he
    rw [Q_re, ofReal_re, hi, Real.cosh_zero] at hr
    exact (R_pos.trans ht).not_ge (hr ▸ add_nonpos hn
      (div_nonpos_of_nonpos_of_nonneg hs (sub_nonneg.mpr (Real.cos_le_one _))))
  · have hz : ((s.Z t).re : ℂ) = s.Z t := Complex.ext rfl hi.symm
    apply ofReal_injective
    rw [← real_phase, hz, he]

/-- No other real root in the stated range can solve this equation. -/
theorem Z_right_unique (ht : R < t) (hx : x ∈ Ioo 0 (π / 2))
    (he : t = x + Real.cot (x / 2)) : s.Z t = (x : ℂ) :=
  exterior_solution s (Or.inr ht) ⟨(s.arc.left.trans hx.1).le, hx.2.le⟩ hx.1.ne'
    (by rw [real_phase, ← he])

theorem Z_neg_right (ht : R < t) : s.Z (-t : ℝ) = -s.Z t := by
  obtain ⟨hi, hx, -⟩ := Z_right s ht
  have hz : ((s.Z t).re : ℂ) = s.Z t := Complex.ext rfl hi.symm
  have hq := Q_Z s (q := (t : ℂ)) (Slit.mem_target.mpr (Or.inr (Or.inr ht)))
  have hc : -(s.Z t).re ∈ Icc (-(π / 2)) (π / 2) :=
    ⟨(neg_lt_neg hx.2).le, ((neg_lt_zero.mpr hx.1).trans s.arc.right).le⟩
  have he := exterior_solution s (t := -t) (Or.inl (neg_lt_neg ht)) hc
    (neg_ne_zero.mpr hx.1.ne') (by rw [ofReal_neg, Q_neg, hz, hq, ofReal_neg])
  rwa [ofReal_neg (s.Z t).re, hz] at he

theorem Z_left (ht : t < -R) :
    (s.Z t).im = 0 ∧ (s.Z t).re ∈ Ioo (-(π / 2)) 0 ∧
      t = (s.Z t).re + Real.cot ((s.Z t).re / 2) := by
  have h := lt_neg.mp ht
  obtain ⟨hi, hx, -⟩ := Z_right s h
  have hn := Z_neg_right s h
  rw [neg_neg] at hn
  have him : (s.Z t).im = 0 := by rw [hn, neg_im, hi, neg_zero]
  refine ⟨him, ?_, ?_⟩
  · rw [hn, neg_re]
    exact ⟨neg_lt_neg hx.2, neg_lt_zero.mpr hx.1⟩
  · have hz : ((s.Z t).re : ℂ) = s.Z t := Complex.ext rfl him.symm
    apply ofReal_injective
    rw [← real_phase, hz, Q_Z s (Slit.mem_target.mpr (Or.inr (Or.inl ht)))]

end Krzyz.Profile
