module

public import Krzyz.Jets
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Choose

/-!
# Positive atoms for a jet in the convex hull

Carathéodory's theorem supplies a finite family
of moment vectors with positive real weights. The real affine dimension
bound applies before the weights are scaled by the mass at zero.
-/

open Set
@[expose] public section
noncomputable section
namespace Krzyz.Jet

/-- Recover unit nodes and normalized weights from convex hull membership. -/
theorem hull_weights {d : ℕ} {z : Fin d → ℂ} (h : z ∈ hull d) :
    ∃ k, k ≤ dimension d ∧ ∃ (v : Fin k → ℂ) (m : Fin k → ℝ),
      (∀ i, ‖v i‖ = 1) ∧ (∀ i, 0 < m i) ∧ (∑ i, m i) = 1 ∧
      z = ∑ i, m i • vector d (v i) := by
  unfold hull at h
  obtain ⟨ι, hι, a, w, ha, hind, hw, hsum, hz⟩ := eq_pos_convex_span_of_mem_convexHull h
  have hdim : Fintype.card ι ≤ dimension d :=
    hind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  have hnodes (i : ι) : ∃ v : ℂ, ‖v‖ = 1 ∧ vector d v = a i :=
    ha (mem_range_self i)
  choose v hv he using hnodes
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, hdim, fun i => v (e i), fun i => w (e i),
    fun i => hv (e i), fun i => hw (e i), (e.sum_comp w).trans hsum, ?_⟩
  simp only [he]
  exact ((e.sum_comp (fun i => w i • a i)).trans hz).symm

/-- Rescale the normalized moments to the positive-order coefficients of p.
The imaginary part at zero does not enter these coefficients. -/
theorem exists_atoms_of_mem_hull {p : ℂ → ℂ} {d : ℕ} (h : moments p d ∈ hull d)
    (_h0 : (p 0).im = 0) (hpos : 0 < (p 0).re) :
    ∃ k, k ≤ dimension d ∧ ∃ (v : Fin k → ℂ) (m : Fin k → ℝ),
      (∀ i, ‖v i‖ = 1) ∧ (∀ i, 0 < m i) ∧ (∑ i, m i) = (p 0).re ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ d → coeff j p = 2 * ∑ i, (m i : ℂ) * (v i ^ j) := by
  obtain ⟨k, hk, v, w, hv, hw, hsum, hz⟩ := hull_weights h
  refine ⟨k, hk, v, fun i => (p 0).re * w i, hv, fun i => mul_pos hpos (hw i), ?_, ?_⟩
  · rw [← Finset.mul_sum, hsum, mul_one]
  intro j hj hjd
  let a : Fin d := ⟨j - 1, (Nat.sub_lt hj zero_lt_one).trans_le hjd⟩
  have ha : (a : ℕ) + 1 = j := Nat.sub_add_cancel hj
  have hcoord := congrFun hz a
  simp only [moments, Finset.sum_apply, Pi.smul_apply, vector, ha, Complex.real_smul] at hcoord
  have hden : (2 : ℂ) * (p 0).re ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hpos.ne')
  rw [(div_eq_iff hden).mp hcoord, mul_comm, mul_assoc]
  simp only [Complex.ofReal_mul, mul_assoc, Finset.mul_sum]

end Krzyz.Jet
