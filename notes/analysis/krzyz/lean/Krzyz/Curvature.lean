module

public import Krzyz.Phase
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Convex.Deriv

/-!
# Curvature at regular angles

We work with the slope `A` from §1 of the inverse phase argument, in the
rescaled variable of §2. For a single node write `C = I * term`. On the
real axis this is real, and away from the pole the node contributes
`U = (1 + C²) / 2`. The identities `C' = U / n` and `U' = C U / n` make
the strict positivity of the second derivative transparent.
-/

@[expose] public section
noncomputable section
namespace Krzyz.Phase

open Complex Filter Topology
open scoped ComplexConjugate

variable {n N : ℕ} {f : ℂ → ℂ}

/-- The rescaled boundary value of `A = h' - n`, so `Q' = -A/n`. -/
def realSlope (a : Atoms N f) (n : ℕ) (x : ℝ) : ℝ :=
  (slope a n (lift n x)).re

lemma RegularAt.eventually {a : Atoms N f} {z : ℂ} (hz : RegularAt a n z) :
    ∀ᶠ w in 𝓝 z, RegularAt a n w :=
  eventually_all.mpr fun j =>
    ((lift_deriv n z).const_mul (a.node j)).continuousAt.eventually_ne (hz j)

private def cotTerm (n : ℕ) (v z : ℂ) : ℂ := I * term n v z

private def unitTerm (n : ℕ) (v z : ℂ) : ℂ := (1 + cotTerm n v z ^ 2) / 2

private lemma conj_cotTerm {v : ℂ} (hv : ‖v‖ = 1) (n : ℕ) (x : ℝ) :
    conj (cotTerm n v x) = cotTerm n v x := by
  simp only [cotTerm, map_mul, Complex.conj_I, conj_term hv, conj_ofReal, neg_mul_neg]

private lemma unitTerm_eq {v z : ℂ} (h : v * lift n z ≠ 1) :
    unitTerm n v z = -2 * (v * lift n z) / (1 - v * lift n z) ^ 2 := by
  have he := sub_ne_zero.mpr h.symm
  unfold unitTerm cotTerm term herglotz
  rw [mul_pow, I_sq]
  field_simp
  ring

private lemma cotTerm_deriv {v z : ℂ} (h : v * lift n z ≠ 1) :
    HasDerivAt (cotTerm n v) (unitTerm n v z / n) z := by
  rw [unitTerm_eq h]
  convert (term_deriv h).const_mul I using 1
  · rfl
  calc
    _ = (I * I) * (2 * (v * lift n z)) / (1 - v * lift n z) ^ 2 / n := by
      rw [I_mul_I]
      ring
    _ = _ := by ring

private lemma unitTerm_deriv {v z : ℂ} (h : v * lift n z ≠ 1) :
    HasDerivAt (unitTerm n v) (cotTerm n v z * unitTerm n v z / n) z := by
  convert (((cotTerm_deriv h).fun_pow 2).const_add 1).div_const 2 using 1
  · rfl
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

private lemma unitTerm_deriv2 {v z : ℂ} (h : v * lift n z ≠ 1) :
    HasDerivAt (fun w => cotTerm n v w * unitTerm n v w / n)
      (unitTerm n v z * (unitTerm n v z + cotTerm n v z ^ 2) / (n : ℂ) ^ 2) z := by
  convert ((cotTerm_deriv h).fun_mul (unitTerm_deriv h)).div_const (n : ℂ) using 1
  ring

variable (a : Atoms N f)

private def firstSum (a : Atoms N f) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ j, (a.mass j : ℂ) * (cotTerm n (a.node j) z * unitTerm n (a.node j) z / n)

private def secondSum (a : Atoms N f) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ j, (a.mass j : ℂ) * (unitTerm n (a.node j) z *
    (unitTerm n (a.node j) z + cotTerm n (a.node j) z ^ 2) / (n : ℂ) ^ 2)

private lemma slope_eq_sum {z : ℂ} (hz : RegularAt a n z) :
    slope a n (lift n z) =
      (∑ j, (a.mass j : ℂ) * unitTerm n (a.node j) z) - n := by
  unfold slope
  simp only [unitTerm_eq (hz _)]

private lemma slope_deriv {z : ℂ} (hz : RegularAt a n z) :
    HasDerivAt (fun w => slope a n (lift n w)) (firstSum a n z) z := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => (unitTerm_deriv (hz j)).const_mul (a.mass j : ℂ))
  exact (hd.sub_const (n : ℂ)).congr_of_eventuallyEq (hz.eventually.mono fun _ hw =>
    slope_eq_sum a hw)

private lemma firstSum_deriv {z : ℂ} (hz : RegularAt a n z) :
    HasDerivAt (firstSum a n) (secondSum a n z) z :=
  HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => (unitTerm_deriv2 (hz j)).const_mul (a.mass j : ℂ))

private lemma secondSum_re_pos (hn : 1 ≤ n) (hN : 1 ≤ N) (x : ℝ) :
    0 < (secondSum a n x).re := by
  unfold secondSum
  rw [Complex.re_sum]
  refine Finset.sum_pos ?_ ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  intro j _
  have hc := Complex.conj_eq_iff_re.mp (conj_cotTerm (a.unit j) n x)
  let c := (cotTerm n (a.node j) x).re
  let u := (1 + c ^ 2) / 2
  have hu : (u : ℂ) = unitTerm n (a.node j) x := by
    dsimp [u, c, unitTerm]
    push_cast
    rw [hc]
  have he : (a.mass j : ℂ) * (unitTerm n (a.node j) x *
      (unitTerm n (a.node j) x + cotTerm n (a.node j) x ^ 2) / (n : ℂ) ^ 2) =
      ((a.mass j * (u * (u + c ^ 2) / (n : ℝ) ^ 2) : ℝ) : ℂ) := by
    push_cast
    rw [hu, show (c : ℂ) = cotTerm n (a.node j) x from hc]
  rw [he, Complex.ofReal_re]
  have hm := a.positive j
  have hu' : 0 < u := by dsimp [u]; positivity
  positivity


theorem analytic_slope_lift {z : ℂ} (hz : RegularAt a n z) :
    AnalyticAt ℂ (fun w => slope a n (lift n w)) z :=
  Complex.analyticAt_iff_eventually_differentiableAt.mpr <|
    hz.eventually.mono fun _ hw => (slope_deriv a hw).differentiableAt

private lemma slope_deriv2 {x : ℂ} (hx : RegularAt a n x) :
    iteratedDeriv 2 (fun z : ℂ => slope a n (lift n z)) x = secondSum a n x := by
  have he : deriv (fun z : ℂ => slope a n (lift n z)) =ᶠ[𝓝 x] firstSum a n :=
    hx.eventually.mono fun _ hz => (slope_deriv a hz).deriv
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one,
    he.deriv_eq, (firstSum_deriv a hx).deriv]

section RealAxis

variable {x : ℝ}

/-- The slope evaluated at a regular real angle is real. -/
theorem ofReal_realSlope (hx : RegularAt a n x) :
    (realSlope a n x : ℂ) = slope a n (lift n x) := by
  unfold realSlope
  apply Complex.conj_eq_iff_re.mp
  rw [slope_eq_sum a hx]
  simp only [unitTerm, map_sub, map_sum, map_mul, map_div₀, map_add, map_one, map_pow,
    map_ofNat, map_natCast, Complex.conj_ofReal, conj_cotTerm (a.unit _)]

theorem hasDerivAt_realSlope (hx : RegularAt a n x) :
    HasDerivAt (realSlope a n) (deriv (fun z : ℂ => slope a n (lift n z)) x).re x :=
  (slope_deriv a hx).differentiableAt.hasDerivAt.real_of_complex

lemma deriv_realSlope_eq_re (hx : RegularAt a n x) :
    deriv (realSlope a n) x = (deriv (fun z : ℂ => slope a n (lift n z)) x).re :=
  (hasDerivAt_realSlope a hx).deriv

/-- The complex derivative along the lift agrees with the real derivative. -/
theorem ofReal_deriv_realSlope (hx : RegularAt a n x) :
    Complex.ofReal (deriv (realSlope a n) x) = deriv (fun z : ℂ => slope a n (lift n z)) x := by
  rw [deriv_realSlope_eq_re a hx, (slope_deriv a hx).deriv]
  apply Complex.conj_eq_iff_re.mp
  simp only [firstSum, unitTerm, map_sum, map_mul, map_div₀, map_add, map_one, map_pow,
    map_ofNat, map_natCast, Complex.conj_ofReal, conj_cotTerm (a.unit _)]

theorem hasDerivAt_deriv_realSlope (hx : RegularAt a n x) :
    HasDerivAt (deriv (realSlope a n))
      (iteratedDeriv 2 (fun z : ℂ => slope a n (lift n z)) x).re x := by
  rw [slope_deriv2 a hx]
  apply (firstSum_deriv a hx).real_of_complex.congr_of_eventuallyEq
  have hr : ∀ᶠ y : ℝ in 𝓝 x, RegularAt a n y :=
    Complex.continuous_ofReal.continuousAt.eventually hx.eventually
  filter_upwards [hr] with y hy
  rw [deriv_realSlope_eq_re a hy, (slope_deriv a hy).deriv]

theorem ofReal_deriv2_realSlope (hx : RegularAt a n x) :
    Complex.ofReal (deriv (deriv (realSlope a n)) x) =
      iteratedDeriv 2 (fun z : ℂ => slope a n (lift n z)) x := by
  rw [(hasDerivAt_deriv_realSlope a hx).deriv, slope_deriv2 a hx]
  apply Complex.conj_eq_iff_re.mp
  simp only [secondSum, unitTerm, map_sum, map_mul, map_div₀, map_add, map_one, map_pow,
    map_ofNat, map_natCast, Complex.conj_ofReal, conj_cotTerm (a.unit _)]

theorem realSlope_deriv2_pos (hn : 1 ≤ n) (hN : 1 ≤ N) (hx : RegularAt a n x) :
    0 < deriv (deriv (realSlope a n)) x := by
  rw [(hasDerivAt_deriv_realSlope a hx).deriv, slope_deriv2 a hx]
  exact secondSum_re_pos a hn hN x

theorem iteratedDeriv_two_realSlope_pos (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hx : RegularAt a n x) : 0 < iteratedDeriv 2 (realSlope a n) x := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one]
  exact realSlope_deriv2_pos a hn hN hx

/-- This applies on any interval that avoids the lifted poles. -/
theorem strictConvexOn_realSlope (hn : 1 ≤ n) (hN : 1 ≤ N)
    {D : Set ℝ} (hD : Convex ℝ D) (hreg : ∀ y ∈ D, RegularAt a n y) :
    StrictConvexOn ℝ D (realSlope a n) := by
  apply strictConvexOn_of_deriv2_pos' hD
  · exact fun y hy => (hasDerivAt_realSlope a (hreg y hy)).continuousAt.continuousWithinAt
  · intro y hy
    exact realSlope_deriv2_pos a hn hN (hreg y hy)

end RealAxis

section Contact

private lemma iteratedDeriv_Q_succ {z : ℂ} (hn : 1 ≤ n) (hz : RegularAt a n z) (k : ℕ) :
    iteratedDeriv (k + 1) (Q a n) z =
      -iteratedDeriv k (fun w : ℂ => slope a n (lift n w)) z / n := by
  have he : deriv (Q a n) =ᶠ[𝓝 z] fun w => -slope a n (lift n w) / n :=
    hz.eventually.mono fun _ hw => (hasDerivAt_Q a hn hw).deriv
  rw [iteratedDeriv_succ', he.iteratedDeriv_eq k, iteratedDeriv_div_const, iteratedDeriv_fun_neg]

variable {x : ℝ}

theorem deriv_Q_eq_realSlope (hn : 1 ≤ n) (hx : RegularAt a n x) :
    deriv (Q a n) x = -(realSlope a n x : ℂ) / n := by
  rw [ofReal_realSlope a hx]
  exact (hasDerivAt_Q a hn hx).deriv

theorem iteratedDeriv_two_Q_eq (hn : 1 ≤ n) (hx : RegularAt a n x) :
    iteratedDeriv 2 (Q a n) x = -(Complex.ofReal (deriv (realSlope a n) x)) / n := by
  rw [iteratedDeriv_Q_succ a hn hx 1, iteratedDeriv_one, ofReal_deriv_realSlope a hx]

theorem iteratedDeriv_three_Q_eq (hn : 1 ≤ n) (hx : RegularAt a n x) :
    iteratedDeriv 3 (Q a n) x = -(Complex.ofReal (deriv (deriv (realSlope a n)) x)) / n := by
  rw [iteratedDeriv_Q_succ a hn hx 2, ofReal_deriv2_realSlope a hx]

/-- In particular a real regular critical point has contact order at most three. -/
theorem iteratedDeriv_three_Q_ne_zero (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hx : RegularAt a n x) : iteratedDeriv 3 (Q a n) x ≠ 0 := by
  rw [iteratedDeriv_three_Q_eq a hn hx]
  exact div_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
    (realSlope_deriv2_pos a hn hN hx).ne')) (by exact_mod_cast Nat.ne_of_gt hn)

/-- A zero of the angular slope is double exactly at a tangency. -/
theorem analyticOrderAt_slope_lift_at_real (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hx : RegularAt a n x) (hzero : realSlope a n x = 0) :
    analyticOrderAt (fun z : ℂ => slope a n (lift n z)) x =
      if deriv (realSlope a n) x = 0 then 2 else 1 := by
  have ha := analytic_slope_lift a hx
  have hz : slope a n (lift n x) = 0 := by rw [← ofReal_realSlope a hx, hzero, ofReal_zero]
  split_ifs with hd
  · have he : deriv (fun z : ℂ => slope a n (lift n z)) x = 0 := by
      rw [← ofReal_deriv_realSlope a hx, hd, ofReal_zero]
    have he' : deriv (deriv (fun z : ℂ => slope a n (lift n z))) x ≠ 0 := by
      rw [← iteratedDeriv_one, ← iteratedDeriv_succ', ← ofReal_deriv2_realSlope a hx]
      exact Complex.ofReal_ne_zero.mpr (realSlope_deriv2_pos a hn hN hx).ne'
    have ho := ha.deriv.analyticOrderAt_eq_one_of_zero_deriv_ne_zero he he'
    simpa [hz, ho, one_add_one_eq_two] using ha.analyticOrderAt_deriv_add_one.symm
  · exact ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz
      (by rw [← ofReal_deriv_realSlope a hx]; exact Complex.ofReal_ne_zero.mpr hd)

lemma analyticOrderAt_slope_lift_le_two (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hx : RegularAt a n x) (hzero : realSlope a n x = 0) :
    analyticOrderAt (fun z : ℂ => slope a n (lift n z)) x ≤ 2 := by
  rw [analyticOrderAt_slope_lift_at_real a hn hN hx hzero]
  split <;> norm_num

lemma two_le_analyticOrderAt_slope_lift_iff (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hx : RegularAt a n x) (hzero : realSlope a n x = 0) :
    2 ≤ analyticOrderAt (fun z : ℂ => slope a n (lift n z)) x ↔
      deriv (realSlope a n) x = 0 := by
  rw [analyticOrderAt_slope_lift_at_real a hn hN hx hzero]
  split_ifs with hd <;> norm_num [hd]


/-- The exponential lift preserves the zero multiplicity of the rational slope. -/
theorem analyticOrderAt_slope_at_real (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hx : RegularAt a n x) (hzero : realSlope a n x = 0) :
    analyticOrderAt (slope a n) (lift n x) =
      if deriv (realSlope a n) x = 0 then 2 else 1 := by
  have hd : deriv (lift n) x ≠ 0 := by
    rw [(lift_deriv n x).deriv]
    exact mul_ne_zero (Complex.exp_ne_zero _)
      (div_ne_zero Complex.I_ne_zero (by exact_mod_cast Nat.ne_of_gt hn))
  rw [← analyticOrderAt_comp_of_deriv_ne_zero (analytic_lift n x) hd]
  exact analyticOrderAt_slope_lift_at_real a hn hN hx hzero

/-- The inverse phase has quadratic contact at a crossing and cubic contact at a tangency. -/
theorem analyticOrderAt_Q_sub_at_real (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hx : RegularAt a n x) (hzero : realSlope a n x = 0) :
    analyticOrderAt (fun z => Q a n z - Q a n x) x =
      if deriv (realSlope a n) x = 0 then 3 else 2 := by
  have he : deriv (Q a n) =ᶠ[𝓝 (x : ℂ)]
      (fun _ => (-1 : ℂ) / n) * (fun z => slope a n (lift n z)) := by
    filter_upwards [hx.eventually] with z hz
    rw [(hasDerivAt_Q a hn hz).deriv, Pi.mul_apply]
    ring
  have hc : AnalyticAt ℂ (fun _ : ℂ => (-1 : ℂ) / n) x := analyticAt_const
  have hne : (-1 : ℂ) / n ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr one_ne_zero) (by exact_mod_cast Nat.ne_of_gt hn)
  rw [← (analytic_Q a hx).analyticOrderAt_deriv_add_one, analyticOrderAt_congr he,
    analyticOrderAt_mul hc (analytic_slope_lift a hx), hc.analyticOrderAt_eq_zero.mpr hne,
    zero_add, analyticOrderAt_slope_lift_at_real a hn hN hx hzero]
  split <;> norm_num

end Contact
end Krzyz.Phase
