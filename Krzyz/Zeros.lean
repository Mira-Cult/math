module

public import Krzyz.Circle
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
noncomputable section
namespace Krzyz

def trig (n : ℕ) (M : ℝ) (a : ℕ → ℂ) (z : ℂ) : ℝ :=
  M - 2 * (∑ k ∈ Finset.range n, a k * z ^ (k + 1)).re

def trigPolynomial (n : ℕ) (M : ℝ) (a : ℕ → ℂ) : Polynomial ℂ :=
  Polynomial.C (M : ℂ) * Polynomial.X ^ n -
    ∑ k ∈ Finset.range n,
      (Polynomial.C (a k) * Polynomial.X ^ (n + k + 1) +
        Polynomial.C (star (a k)) * Polynomial.X ^ (n - (k + 1)))

/-- The polynomial model agrees with the trigonometric polynomial after multiplying by `z^n`. -/
lemma trigPolynomial_eval {n : ℕ} {M : ℝ} {a : ℕ → ℂ}
    {z : ℂ} (hz : ‖z‖ = 1) :
    (trigPolynomial n M a).eval z = z ^ n * (trig n M a z : ℂ) := by
  have hz0 : z ≠ 0 := by
    intro h
    simp [h] at hz
  have hpow {k : ℕ} (hk : k ∈ Finset.range n) : k + 1 ≤ n := by
    have := Finset.mem_range.mp hk
    omega
  have hterm {k : ℕ} (hk : k ∈ Finset.range n) :
      z ^ n * (star (a k) * star (z ^ (k + 1))) =
        star (a k) * z ^ (n - (k + 1)) := by
    have hzstar : star z = z⁻¹ := (Complex.inv_eq_conj hz).symm
    calc
      z ^ n * (star (a k) * star (z ^ (k + 1))) =
          star (a k) * (z ^ n * (z ^ (k + 1))⁻¹) := by
        rw [star_pow, hzstar]
        simp [mul_assoc, mul_comm, inv_pow]
      _ = star (a k) * z ^ (n - (k + 1)) := by
        rw [← pow_sub₀ z hz0 (hpow hk)]
  have hsum₁ :
      (∑ k ∈ Finset.range n, a k * z ^ (n + k + 1)) =
        z ^ n * (∑ k ∈ Finset.range n, a k * z ^ (k + 1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [show n + k + 1 = n + (k + 1) by omega, pow_add]
    ring
  let B : ℂ := ∑ k ∈ Finset.range n, a k * z ^ (k + 1)
  have hsum₂ :
      (∑ k ∈ Finset.range n, star (a k) * z ^ (n - (k + 1))) =
        z ^ n * star B := by
    rw [show B = (∑ k ∈ Finset.range n, a k * z ^ (k + 1)) by rfl, star_sum,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    simpa [mul_comm, mul_left_comm, mul_assoc] using (hterm hk).symm
  have hre : B + star B = (2 * B.re : ℂ) := by
    simpa [Complex.ofReal_mul] using Complex.add_conj B
  unfold trigPolynomial trig
  rw [Polynomial.eval_sub, Polynomial.eval_C_mul, Polynomial.eval_X_pow,
    Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_add, Polynomial.eval_C_mul, Polynomial.eval_X_pow]
  rw [Finset.sum_add_distrib, hsum₁, hsum₂]
  have hB : (∑ k ∈ Finset.range n, a k * z ^ (k + 1)) = B := rfl
  rw [hB]
  push_cast
  rw [← hre]
  ring

/-- The Laurent-to-polynomial numerator has degree at most `2n`. -/
theorem trigPolynomial_natDegree_le {n : ℕ} (hn : 1 ≤ n) (M : ℝ) (a : ℕ → ℂ) :
    (trigPolynomial n M a).natDegree ≤ 2 * n := by
  have hterm : ∀ k ∈ Finset.range n,
      (Polynomial.C (a k) * Polynomial.X ^ (n + k + 1) +
        Polynomial.C (star (a k)) * Polynomial.X ^ (n - (k + 1))).natDegree ≤ 2 * n := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    calc
      _ ≤ max (Polynomial.C (a k) * Polynomial.X ^ (n + k + 1)).natDegree
          (Polynomial.C (star (a k)) * Polynomial.X ^ (n - (k + 1))).natDegree :=
        Polynomial.natDegree_add_le _ _
      _ ≤ 2 * n := max_le
        ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega))
        ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega))
  unfold trigPolynomial
  calc
    _ ≤ max (Polynomial.C (M : ℂ) * Polynomial.X ^ n).natDegree
        (∑ k ∈ Finset.range n,
          (Polynomial.C (a k) * Polynomial.X ^ (n + k + 1) +
            Polynomial.C (star (a k)) * Polynomial.X ^ (n - (k + 1)))).natDegree :=
      Polynomial.natDegree_sub_le _ _
    _ ≤ 2 * n := max_le
      ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega))
      (Polynomial.natDegree_sum_le_of_forall_le (Finset.range n)
        (fun k => Polynomial.C (a k) * Polynomial.X ^ (n + k + 1) +
          Polynomial.C (star (a k)) * Polynomial.X ^ (n - (k + 1))) hterm)

private lemma conjugate_tail_sum_at_zero {n : ℕ} (hn : 1 ≤ n) (a : ℕ → ℂ) :
    (∑ k ∈ Finset.range n, star (a k) * (0 : ℂ) ^ (n - (k + 1))) =
      star (a (n - 1)) := by
  have hmem : n - 1 ∈ Finset.range n := by simp; omega
  rw [Finset.sum_eq_single (n - 1)]
  · simp [Nat.sub_add_cancel hn]
  · intro k hk hkn
    have hklt : k < n := Finset.mem_range.mp hk
    have hpos : 0 < n - (k + 1) := by omega
    simp [Nat.ne_of_gt hpos]
  · intro hnot
    exact (hnot hmem).elim

/-- The constant coefficient is nonzero when the top input coefficient is nonzero. -/
theorem trigPolynomial_eval_zero {n : ℕ} (hn : 1 ≤ n) (M : ℝ) (a : ℕ → ℂ) :
    (trigPolynomial n M a).eval 0 = -star (a (n - 1)) := by
  have hhead :
      (∑ k ∈ Finset.range n, a k * (0 : ℂ) ^ (n + k + 1)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp
  unfold trigPolynomial
  rw [Polynomial.eval_sub, Polynomial.eval_C_mul, Polynomial.eval_X_pow,
    Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_add, Polynomial.eval_C_mul, Polynomial.eval_X_pow]
  rw [Finset.sum_add_distrib]
  rw [hhead, conjugate_tail_sum_at_zero hn]
  simp [Nat.ne_of_gt (by omega : 0 < n)]

theorem trigPolynomial_ne_zero {n : ℕ} (hn : 1 ≤ n) (M : ℝ) (a : ℕ → ℂ)
    (ha : a (n - 1) ≠ 0) : trigPolynomial n M a ≠ 0 := by
  intro h
  have heval := congrArg (fun p : Polynomial ℂ => p.eval 0) h
  rw [trigPolynomial_eval_zero hn M a] at heval
  simp [ha] at heval

/-- Distinct common roots of a polynomial and its derivative consume two degrees each. -/
theorem card_le_of_double_roots {n : ℕ} (p : Polynomial ℂ)
    (hpdeg : p.natDegree ≤ 2 * n) (hp0 : p ≠ 0) (S : Finset ℂ)
    (hS : ∀ z ∈ S, p.IsRoot z ∧ p.derivative.IsRoot z) : S.card ≤ n := by
  have hsub : S.val + S.val ≤ p.roots := by
    rw [Multiset.le_iff_count]
    intro z
    by_cases hz : z ∈ S
    · have hm : 1 < p.rootMultiplicity z :=
        (Polynomial.one_lt_rootMultiplicity_iff_isRoot hp0).2 (hS z hz)
      have hzv : z ∈ S.val := by simpa using hz
      have hcount : S.val.count z = 1 :=
        Multiset.count_eq_one_of_mem S.nodup hzv
      have hdouble : (S.val + S.val).count z = 2 := by
        rw [Multiset.count_add, hcount]
      rw [hdouble, Polynomial.count_roots]
      omega
    · have hzv : z ∉ S.val := by simpa using hz
      simp [hzv]
  have hc := Multiset.card_le_card hsub
  simp only [Multiset.card_add, Finset.card_val] at hc
  have hc' := Polynomial.card_roots' p
  have htwice : 2 * S.card ≤ p.roots.card := by
    calc
      2 * S.card = S.card + S.card := by omega
      _ ≤ p.roots.card := hc
  omega


/-- A nonnegative trigonometric polynomial of degree exactly n has at
most n distinct zeros on the circle. -/
theorem unit_zero_count {n : ℕ} (hn : 1 ≤ n) (M : ℝ) (a : ℕ → ℂ)
    (ha : a (n - 1) ≠ 0) (h : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ trig n M a z)
    (S : Finset ℂ) (hs : ∀ z ∈ S, ‖z‖ = 1 ∧ trig n M a z = 0) : S.card ≤ n := by
  apply card_le_of_double_roots (trigPolynomial n M a) (trigPolynomial_natDegree_le hn M a)
    (trigPolynomial_ne_zero hn M a ha) S
  intro z hz
  obtain ⟨hu, he⟩ := hs z hz
  have h0 : (trigPolynomial n M a).eval z = 0 := by
    rw [trigPolynomial_eval hu, he, Complex.ofReal_zero, mul_zero]
  exact ⟨h0, double_zero n _ hu h0 (fun w hw => ⟨trig n M a w, h w hw,
    trigPolynomial_eval hw⟩)⟩

end Krzyz
