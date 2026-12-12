module

public import Krzyz.Boundary
public import Krzyz.Fixed
public import Krzyz.Phase
public import Krzyz.Stationary

/-!
# The primary inverse in the upper half-plane

This construction uses only positivity of the atomic measure. Neither
extremality nor a condition on the gap minima is needed.
-/

open Metric Complex Set Filter Topology
@[expose] public section
noncomputable section
namespace Krzyz.Phase

variable {n N : ℕ} {f : ℂ → ℂ} (a : Atoms N f)

def diskY (w : ℂ) : ℂ := I * ∑ j, (a.mass j : ℂ) * herglotz (a.node j) w

lemma analytic_diskY : AnalyticOnNhd ℂ (diskY a) (ball 0 1) := by
  intro w hw
  have ha : AnalyticAt ℂ (fun w => ∑ j, (a.mass j : ℂ) * herglotz (a.node j) w) w :=
    Finset.analyticAt_fun_sum _ (fun j _ => analyticAt_const.mul
      ((herglotz_diff (a.unit j)).analyticOnNhd isOpen_ball w hw))
  exact analyticAt_const.mul ha

lemma im_diskY {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : 0 ≤ (diskY a w).im := by
  rw [diskY, I_mul_im, re_sum]
  apply Finset.sum_nonneg
  intro j _
  simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (a.positive j).le (herglotz_re_pos (a.unit j) hw).le

lemma lift_factor (n : ℕ) : Fixed.Factor (fun w => lift n (diskY a w)) := by
  refine ⟨fun w hw => (analytic_lift n _).comp (analytic_diskY a w hw), ?_, fun w _ => exp_ne_zero _⟩
  intro w hw
  rw [lift_norm, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (im_diskY a hw)) (by positivity)

lemma lift_add (n : ℕ) (z w : ℂ) : lift n (z + w) = lift n z * lift n w := by
  simp only [lift, mul_add, add_div, Complex.exp_add]

open Krzyz.Slit (upper)

def IsPrimary (n : ℕ) (X : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ X upper ∧ ∀ q ∈ upper, X q ∈ upper ∧ Q a n (X q) = q ∧
    (∀ z ∈ upper, Q a n z = q → z = X q) ∧ X (q + period n) = X q + period n

/-- The primary branch, its uniqueness, and the translation law of §2. -/
theorem primary (hn : 1 ≤ n) : ∃ X : ℂ → ℂ, IsPrimary a n X := by
  obtain ⟨W, ha, hw⟩ := (lift_factor a n).solve
  let X (q : ℂ) := q + diskY a (W (lift n q))
  refine ⟨X, ?_, ?_⟩
  · intro q hq
    have hq' := lift_disk hn hq
    have hc : AnalyticAt ℂ (fun w => diskY a (W w)) (lift n q) :=
      (analytic_diskY a _ (hw _ hq').1.1).comp (ha _ hq')
    exact analyticAt_id.add (hc.comp (analytic_lift n q))
  intro q hq
  obtain ⟨⟨hw', he⟩, hu⟩ := hw _ (lift_disk hn hq)
  have hl : lift n (X q) = W (lift n q) := (lift_add n q _).trans he.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 0 < (q + diskY a (W (lift n q))).im
    rw [add_im]
    exact add_pos_of_pos_of_nonneg hq (im_diskY a hw')
  · change X q - diskY a (lift n (X q)) = q
    rw [hl]
    exact add_sub_cancel_right _ _
  · intro z hz h
    have heq : z = q + diskY a (lift n z) := sub_eq_iff_eq_add.mp h
    have hwz : lift n z = W (lift n q) := by
      apply hu
      refine ⟨lift_disk hn hz, ?_⟩
      exact (congrArg (lift n) heq).trans (lift_add _ _ _)
    exact heq.trans (congrArg (fun w => q + diskY a w) hwz)
  · simp only [X, lift_periodic hn]
    ring

end Krzyz.Phase
