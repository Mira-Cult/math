module

public import Krzyz.Atoms
public import Krzyz.Kernel
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The phase of an actual atomic representative

Nodes are the conjugates of the unit-circle locations, so node j times
the exponential lift is exp(i (z − uⱼ)/n) after rescaling the angles.
The Cayley quotient is the exponential form of the cotangent in §2.
-/

@[expose] public section
noncomputable section
namespace Krzyz.Phase

open Complex
open scoped ComplexConjugate

variable {n N : ℕ} {f : ℂ → ℂ}

def lift (n : ℕ) (z : ℂ) : ℂ := exp (I * z / (n : ℂ))

def period (n : ℕ) : ℝ := 2 * Real.pi * n

lemma lift_deriv (n : ℕ) (z : ℂ) :
    HasDerivAt (lift n) (lift n z * (I / n)) z := by
  simpa only [mul_one] using! ((((hasDerivAt_id' z).const_mul I).div_const (n : ℂ)).cexp)

lemma lift_norm (n : ℕ) (z : ℂ) : ‖lift n z‖ = Real.exp (-z.im / n) := by
  rw [lift, norm_exp, ← Complex.ofReal_natCast, div_ofReal_re, I_mul_re]

lemma lift_periodic (hn : 1 ≤ n) (z : ℂ) : lift n (z + period n) = lift n z := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  unfold lift
  have he : I * (z + (period n : ℂ)) / n = I * z / n + 2 * (Real.pi : ℂ) * I := by
    unfold period
    push_cast
    field_simp
  rw [he, Complex.exp_add, exp_two_pi_mul_I, mul_one]

lemma lift_disk (hn : 1 ≤ n) {z : ℂ} (hz : 0 < z.im) :
    lift n z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right, lift_norm, Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hz) (by positivity)

lemma lift_norm_ne_one (hn : 1 ≤ n) {z : ℂ} (hz : z.im ≠ 0) : ‖lift n z‖ ≠ 1 := by
  rw [lift_norm, Ne, Real.exp_eq_one_iff]
  exact div_ne_zero (neg_ne_zero.mpr hz) (by positivity)

def term (n : ℕ) (v z : ℂ) : ℂ := herglotz v (lift n z)

lemma term_deriv {v z : ℂ} (h : v * lift n z ≠ 1) :
    HasDerivAt (term n v)
      (2 * (v * lift n z) * (I / n) / (1 - v * lift n z) ^ 2) z := by
  have hd := (lift_deriv n z).const_mul v
  have he := (hd.const_add 1).fun_div (hd.const_sub 1) (sub_ne_zero.mpr h.symm)
  convert he using 1
  · rfl
  ring

def Y (a : Atoms N f) (n : ℕ) (z : ℂ) : ℂ :=
  I * ∑ j, (a.mass j : ℂ) * term n (a.node j) z

def Q (a : Atoms N f) (n : ℕ) (z : ℂ) : ℂ := z - Y a n z

/-- The rational function A from §1, in the exponential variable. -/
def slope (a : Atoms N f) (n : ℕ) (w : ℂ) : ℂ :=
  (∑ j, (a.mass j : ℂ) * (-2 * (a.node j * w) / (1 - a.node j * w) ^ 2)) - n

def RegularAt (a : Atoms N f) (n : ℕ) (z : ℂ) : Prop :=
  ∀ j, a.node j * lift n z ≠ 1

variable (a : Atoms N f)

theorem phase_eq (hn : 1 ≤ n) {z : ℂ} (hz : 0 < z.im) :
    exp (I * Y a n z) = f (lift n z) := by
  rw [a.repr _ (lift_disk hn hz), Y, ← mul_assoc, I_mul_I, neg_one_mul]
  rfl

theorem periodic (hn : 1 ≤ n) (z : ℂ) : Q a n (z + period n) = Q a n z + period n := by
  simp only [Q, Y, term, lift_periodic hn]
  ring

theorem hasDerivAt_Q {z : ℂ} (hn : 1 ≤ n) (hz : RegularAt a n z) :
    HasDerivAt (Q a n) (-(slope a n (lift n z)) / n) z := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hd := HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => (term_deriv (hz j)).const_mul (a.mass j : ℂ))
  have he := (hasDerivAt_id' z).fun_sub (hd.const_mul I)
  convert he using 1
  · rfl
  unfold slope
  rw [neg_sub, sub_div, div_self hn0, Finset.sum_div, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = (I * I) * ((a.mass j : ℂ) * (2 * (a.node j * lift n z) /
          (1 - a.node j * lift n z) ^ 2)) / n := by rw [I_mul_I]; ring
    _ = _ := by ring

lemma regular_nonreal {z : ℂ} (hn : 1 ≤ n) (hz : z.im ≠ 0) : RegularAt a n z := by
  intro j he
  have h := congrArg norm he
  rw [norm_mul, a.unit j, one_mul, norm_one] at h
  exact lift_norm_ne_one hn hz h

/-- Under the conclusion of §1 about the roots of A, there are no
nonreal critical points. This is one part of Slit.Geometry.regular. -/
theorem nonreal_deriv_ne_zero (hn : 1 ≤ n)
    (hroots : ∀ w, slope a n w = 0 → ‖w‖ = 1)
    {z : ℂ} (hz : z.im ≠ 0) : deriv (Q a n) z ≠ 0 := by
  rw [(hasDerivAt_Q a hn (regular_nonreal a hn hz)).deriv]
  exact div_ne_zero (neg_ne_zero.mpr (fun h => lift_norm_ne_one hn hz (hroots _ h)))
    (by exact_mod_cast Nat.ne_of_gt hn)

lemma analytic_lift (n : ℕ) (z : ℂ) : AnalyticAt ℂ (lift n) z := by
  unfold lift
  have hI : AnalyticAt ℂ (fun z : ℂ => I * z) z := analyticAt_const.mul analyticAt_id
  simpa only [div_eq_mul_inv] using
    (hI.fun_mul (analyticAt_const (v := (n : ℂ)⁻¹))).cexp'

lemma analytic_term {z v : ℂ} (hv : v * lift n z ≠ 1) : AnalyticAt ℂ (term n v) z := by
  have hm : AnalyticAt ℂ (fun z => v * lift n z) z := analyticAt_const.mul (analytic_lift n z)
  exact (analyticAt_const.add hm).div (analyticAt_const.sub hm) (sub_ne_zero.mpr hv.symm)

lemma analytic_Q {z : ℂ} (hz : RegularAt a n z) : AnalyticAt ℂ (Q a n) z := by
  have hs : AnalyticAt ℂ (fun z => ∑ j, (a.mass j : ℂ) * term n (a.node j) z) z :=
    Finset.analyticAt_fun_sum _ (fun j _ => analyticAt_const.mul (analytic_term (hz j)))
  exact analyticAt_id.sub (analyticAt_const.mul hs)

lemma conj_lift (n : ℕ) (z : ℂ) : conj (lift n z) = (lift n (conj z))⁻¹ := by
  simp [lift, ← exp_conj, ← exp_neg, neg_div]

lemma conj_term {v : ℂ} (hv : ‖v‖ = 1) (n : ℕ) (z : ℂ) :
    conj (term n v z) = -term n v (conj z) := by
  have hv0 := norm_pos_iff.mp (show 0 < ‖v‖ from hv.symm ▸ zero_lt_one)
  have hnz : v * lift n (conj z) ≠ 0 := mul_ne_zero hv0 (exp_ne_zero _)
  simp only [term, herglotz, map_div₀, map_add, map_one, map_mul, map_sub, conj_lift,
    ← inv_eq_conj hv, ← mul_inv]
  rw [← mul_div_mul_right _ _ hnz, add_mul, sub_mul, one_mul, inv_mul_cancel₀ hnz,
    add_comm _ (1 : ℂ), ← neg_sub, div_neg]

theorem conj_Q (n : ℕ) (z : ℂ) : Q a n (conj z) = conj (Q a n z) := by
  simp only [Q, Y, map_sub, map_mul, map_sum, Complex.conj_I, Complex.conj_ofReal,
    conj_term (a.unit _), mul_neg, Finset.sum_neg_distrib, neg_mul, neg_neg]

end Krzyz.Phase
