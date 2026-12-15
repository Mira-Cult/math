module

public import Krzyz.Phase
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Analytic.Order

/-!
# The zeros counted in §1

We clear the denominators of the slope in the exponential variable.
At a pole precisely one summand survives. Its nonvanishing uses both the
positivity of the mass and the distinctness of the nodes.
-/

@[expose] public section
noncomputable section
namespace Krzyz.Phase

open Polynomial
open scoped Topology

variable {n N : ℕ} {f : ℂ → ℂ} (a : Atoms N f)

/-- The squared pole factors belonging to a subset of atoms. -/
def denominator (s : Finset (Fin N)) : Polynomial ℂ :=
  ∏ j ∈ s, (1 - C (a.node j) * X) ^ 2

/-- Numerator of the phase slope after clearing all squared pole factors. -/
def numerator (n : ℕ) : Polynomial ℂ :=
  (∑ j, C ((a.mass j : ℂ) * (-2 * a.node j)) * X *
    denominator a (Finset.univ.erase j)) - C (n : ℂ) * denominator a Finset.univ

lemma denominator_eval (s : Finset (Fin N)) (w : ℂ) :
    (denominator a s).eval w = ∏ j ∈ s, (1 - a.node j * w) ^ 2 := by
  simp [denominator, eval_prod]

lemma denominator_natDegree (s : Finset (Fin N)) :
    (denominator a s).natDegree = 2 * s.card := by
  have h (j : Fin N) : (1 - C (a.node j) * X).natDegree = 1 := by
    have hj : a.node j ≠ 0 := norm_pos_iff.mp (by rw [a.unit j]; exact zero_lt_one)
    have hX := natDegree_C_mul_X _ hj
    rw [natDegree_sub_eq_right_of_natDegree_lt (by rw [natDegree_one, hX]; decide), hX]
  unfold denominator
  rw [natDegree_prod]
  · simp only [natDegree_pow, h, mul_one, Finset.sum_const, smul_eq_mul]
    exact Nat.mul_comm _ _
  · intro j _
    exact pow_ne_zero _ (ne_zero_of_natDegree_gt (n := 0) (by rw [h]; decide))

lemma numerator_eval (n : ℕ) {w : ℂ} (hw : ∀ j, a.node j * w ≠ 1) :
    (numerator a n).eval w = slope a n w * ∏ j, (1 - a.node j * w) ^ 2 := by
  simp only [numerator, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_X,
    denominator_eval, slope, sub_mul, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_prod_erase _ (fun i => (1 - a.node i * w) ^ 2) (Finset.mem_univ j)]
  have hij := sub_ne_zero.mpr (hw j).symm
  field_simp

lemma numerator_eval_zero (n : ℕ) :
    (numerator a n).eval 0 = -(n : ℂ) := by
  rw [numerator_eval a n (by simp)]
  simp [slope]

theorem numerator_ne_zero (hn : 1 ≤ n) : numerator a n ≠ 0 := by
  intro he
  have h := numerator_eval_zero a n
  simp [he] at h
  omega

theorem numerator_natDegree (hn : 1 ≤ n) :
    (numerator a n).natDegree = 2 * N := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  by_cases hN : N = 0
  · subst N
    simp [numerator, denominator]
  have hd : (C (n : ℂ) * denominator a Finset.univ).natDegree = 2 * N := by
    rw [natDegree_C_mul hn', denominator_natDegree, Finset.card_univ, Fintype.card_fin]
  unfold numerator
  rw [natDegree_sub_eq_right_of_natDegree_lt, hd]
  rw [hd]
  apply lt_of_le_of_lt (b := 2 * N - 1) _ (by omega)
  apply natDegree_sum_le_of_forall_le
  intro i hi
  refine natDegree_mul_le.trans ?_
  rw [denominator_natDegree, Finset.card_erase_of_mem hi, Finset.card_univ,
    Fintype.card_fin]
  refine (Nat.add_le_add_right natDegree_mul_le _).trans ?_
  rw [natDegree_C, natDegree_X]
  omega

theorem numerator_card_roots (hn : 1 ≤ n) : (numerator a n).roots.card = 2 * N := by
  rw [IsAlgClosed.card_roots_eq_natDegree, numerator_natDegree a hn]

theorem numerator_eval_ne_zero_of_pole (n : ℕ) {w : ℂ} {i : Fin N} (hi : a.node i * w = 1) :
    (numerator a n).eval w ≠ 0 := by
  have hw : w ≠ 0 := right_ne_zero_of_mul_eq_one hi
  have hv (s : Finset (Fin N)) (his : i ∈ s) : (denominator a s).eval w = 0 := by
    rw [denominator_eval]
    exact Finset.prod_eq_zero his (by simp [hi])
  have he : (denominator a (Finset.univ.erase i)).eval w ≠ 0 := by
    rw [denominator_eval, Finset.prod_ne_zero_iff]
    intro j hj
    apply pow_ne_zero
    exact sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hj).1
      (a.distinct (mul_right_cancel₀ hw (h.symm.trans hi.symm)))
  simp only [numerator, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_X,
    hv _ (Finset.mem_univ i), mul_zero, sub_zero]
  rw [Finset.sum_eq_single i]
  · have hm : (a.mass i : ℂ) ≠ 0 := by exact_mod_cast (a.positive i).ne'
    rw [mul_assoc _ _ w, mul_assoc _ _ w, hi]
    exact mul_ne_zero (mul_ne_zero hm (by norm_num)) he
  · intro j _ hji
    rw [hv _ (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩), mul_zero]
  · simp

theorem numerator_root_regular {w : ℂ} (hw : w ∈ (numerator a n).roots) :
    ∀ j, a.node j * w ≠ 1 := by
  have hz : (numerator a n).eval w = 0 := isRoot_of_mem_roots hw
  exact fun _ h => numerator_eval_ne_zero_of_pole a n h hz


theorem mem_numerator_roots_iff (hn : 1 ≤ n) {w : ℂ} :
    w ∈ (numerator a n).roots ↔ (∀ j, a.node j * w ≠ 1) ∧ slope a n w = 0 := by
  constructor
  · intro h
    have hw := numerator_root_regular a h
    have he : (numerator a n).eval w = 0 := isRoot_of_mem_roots h
    rw [numerator_eval a n hw] at he
    exact ⟨hw, (mul_eq_zero.mp he).resolve_right (Finset.prod_ne_zero_iff.mpr
      (fun i _ => pow_ne_zero _ (sub_ne_zero.mpr (hw i).symm)))⟩
  · rintro ⟨hw, hs⟩
    rw [mem_roots (numerator_ne_zero a hn), IsRoot.def, numerator_eval a n hw, hs, zero_mul]

private lemma polynomial_order (p : Polynomial ℂ) (hp : p ≠ 0) (w : ℂ) :
    analyticOrderAt (fun v => p.eval v) w = ↑(p.rootMultiplicity w) := by
  obtain ⟨q, hq, hnd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp w
  apply (p.differentiable.analyticAt w).analyticOrderAt_eq_natCast.mpr
  refine ⟨fun v => q.eval v, q.differentiable.analyticAt w,
    fun he => hnd (dvd_iff_isRoot.mpr he), .of_forall ?_⟩
  intro v
  calc
    _ = ((X - C w) ^ p.rootMultiplicity w * q).eval v := congrArg (eval v) hq
    _ = _ := by simp [smul_eq_mul]

lemma analytic_slope (n : ℕ) {w : ℂ} (hw : ∀ j, a.node j * w ≠ 1) :
    AnalyticAt ℂ (slope a n) w := by
  unfold slope
  refine (Finset.analyticAt_fun_sum _ ?_).sub analyticAt_const
  intro j _
  have h : AnalyticAt ℂ (fun v => a.node j * v) w := analyticAt_const.mul analyticAt_id
  exact analyticAt_const.mul ((analyticAt_const.mul h).div ((analyticAt_const.sub h).pow 2)
    (pow_ne_zero _ (sub_ne_zero.mpr (hw j).symm)))

/-- Multiplicities in the polynomial count agree with analytic orders of
the slope at every ordinary point. -/
theorem analyticOrderAt_slope (hn : 1 ≤ n) {w : ℂ} (hw : ∀ j, a.node j * w ≠ 1) :
    analyticOrderAt (slope a n) w = ↑((numerator a n).rootMultiplicity w) := by
  have hd := (denominator a Finset.univ).differentiable.analyticAt w
  have hne : (denominator a Finset.univ).eval w ≠ 0 := by
    rw [denominator_eval, Finset.prod_ne_zero_iff]
    exact fun i _ => pow_ne_zero _ (sub_ne_zero.mpr (hw i).symm)
  have he : (fun v => (numerator a n).eval v) =ᶠ[𝓝 w]
      slope a n * (fun v => (denominator a Finset.univ).eval v) := by
    have hreg : ∀ᶠ v in 𝓝 w, ∀ j, a.node j * v ≠ 1 :=
      Filter.eventually_all.mpr fun j =>
        (continuousAt_const.mul continuousAt_id).eventually_ne (hw j)
    filter_upwards [hreg] with v hv
    rw [Pi.mul_apply, numerator_eval a n hv, denominator_eval]
  rw [← polynomial_order _ (numerator_ne_zero a hn), analyticOrderAt_congr he,
    analyticOrderAt_mul (analytic_slope a n hw) hd,
    hd.analyticOrderAt_eq_zero.mpr hne, add_zero]

/-- The exponential lift does not change the order, since it has
nonzero derivative for every positive index. -/
theorem analyticOrderAt_slope_lift (hn : 1 ≤ n) {z : ℂ} (hz : RegularAt a n z) :
    analyticOrderAt (fun v => slope a n (lift n v)) z =
      ↑((numerator a n).rootMultiplicity (lift n z)) := by
  have hd : deriv (lift n) z ≠ 0 := by
    rw [(lift_deriv n z).deriv]
    exact mul_ne_zero (Complex.exp_ne_zero _)
      (div_ne_zero Complex.I_ne_zero (by exact_mod_cast Nat.ne_of_gt hn))
  exact (analyticOrderAt_comp_of_deriv_ne_zero (f := slope a n)
    (analytic_lift n z) hd).trans (analyticOrderAt_slope a hn hz)

/-- Critical points of the phase have exactly the multiplicity of
the corresponding polynomial root. -/
theorem analyticOrderAt_deriv_Q (hn : 1 ≤ n) {z : ℂ} (hz : RegularAt a n z) :
    analyticOrderAt (deriv (Q a n)) z =
      ↑((numerator a n).rootMultiplicity (lift n z)) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have he : deriv (Q a n) =ᶠ[𝓝 z]
      (slope a n ∘ lift n) * (fun _ => -(n : ℂ)⁻¹) := by
    have hreg : ∀ᶠ v in 𝓝 z, RegularAt a n v :=
      Filter.eventually_all.mpr fun j =>
        (continuousAt_const.mul (analytic_lift n z).continuousAt).eventually_ne (hz j)
    filter_upwards [hreg] with v hv
    rw [(hasDerivAt_Q a hn hv).deriv, Pi.mul_apply, Function.comp_apply, div_eq_mul_inv,
      neg_mul, mul_neg]
  have hc : AnalyticAt ℂ (fun _ : ℂ => -(n : ℂ)⁻¹) z := analyticAt_const
  rw [analyticOrderAt_congr he,
    analyticOrderAt_mul ((analytic_slope a n hz).comp (analytic_lift n z)) hc,
    hc.analyticOrderAt_eq_zero.mpr (neg_ne_zero.mpr (inv_ne_zero hn')), add_zero]
  exact analyticOrderAt_slope_lift a hn hz

theorem analyticOrderAt_Q_sub (hn : 1 ≤ n) {z : ℂ} (hz : RegularAt a n z) :
    analyticOrderAt (fun v => Q a n v - Q a n z) z =
      ↑((numerator a n).rootMultiplicity (lift n z) + 1 : ℕ) := by
  rw [← (analytic_Q a hz).analyticOrderAt_deriv_add_one, analyticOrderAt_deriv_Q a hn hz,
    Nat.cast_add, Nat.cast_one]

theorem sum_numerator_multiplicities (hn : 1 ≤ n) :
    ∑ w ∈ (numerator a n).roots.toFinset, (numerator a n).rootMultiplicity w = 2 * N := by
  simp_rw [← count_roots]
  rw [Multiset.toFinset_sum_count_eq, numerator_card_roots a hn]

end Krzyz.Phase
