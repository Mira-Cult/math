module

public import Krzyz.Normalize
public import Krzyz.Roots
public import Krzyz.Zeros

/-!
# Equality for a normalized maximizer

In the coordinates of §§1 and 7, the nodes are exp(-i uⱼ). The last
part of the proof needs the first-variation sign, the fact that the nodes
are zeros, and at most n zeros of τ on the circle.
-/

@[expose] public section
noncomputable section
namespace Krzyz

/-- An atomic representation after normalization. -/
structure Atoms (N : ℕ) (f : ℂ → ℂ) where
  node : Fin N → ℂ
  distinct : Function.Injective node
  unit : ∀ j, ‖node j‖ = 1
  mass : Fin N → ℝ
  positive : ∀ j, 0 < mass j
  repr : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = Complex.exp
    (-(∑ j, (mass j : ℂ) * ((1 + node j * z) / (1 - node j * z))))

variable {n N : ℕ} {f : ℂ → ℂ}

def tau (n : ℕ) (f : ℂ → ℂ) : ℂ → ℝ :=
  trig n ‖coeff n f‖ (fun k => coeff (n - (k + 1)) f)

@[simp] lemma coeff_zero (f : ℂ → ℂ) : coeff 0 f = f 0 := by simp [coeff]

lemma mean_tau (hn : 1 ≤ n) (f : ℂ → ℂ) :
    ∑ j, tau n f (root n j) = (n : ℝ) * (‖coeff n f‖ - 2 * (f 0).re) := by
  have hsum :
      (∑ j : Fin n, ∑ k ∈ Finset.range n, coeff (n - (k + 1)) f * root n j ^ (k + 1)) =
      (n : ℂ) * f 0 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    obtain _ | m := n
    · omega
    rw [Finset.sum_range_succ]
    have hl (k) (hk : k ∈ Finset.range m) :
        coeff (m + 1 - (k + 1)) f * (∑ j, root (m + 1) j ^ (k + 1)) = 0 := by
      rw [sum_root_pow hn (Nat.succ_pos k) (Nat.succ_lt_succ (Finset.mem_range.mp hk)), mul_zero]
    rw [Finset.sum_eq_zero hl, zero_add]
    simp [root_pow hn, mul_comm]
  unfold tau trig
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Complex.re_sum, hsum]
  simp [nsmul_eq_mul]
  ring

namespace Atoms

def objective (a : Atoms N f) (n : ℕ) : ℝ := ∑ j, (a.mass j - 1 / (n : ℝ)) ^ 2

lemma equal_masses (a : Atoms N f) (h : a.objective n ≤ 0) :
    ∀ j, a.mass j = 1 / (n : ℝ) := by
  have hnonneg (j : Fin N) (_ : j ∈ Finset.univ) := sq_nonneg (a.mass j - 1 / (n : ℝ))
  have he := le_antisymm h (Finset.sum_nonneg hnonneg)
  intro j
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp
    he j (Finset.mem_univ j)))

lemma eval_zero (a : Atoms n f) (hn : 1 ≤ n) (hm : ∀ i, a.mass i = 1 / (n : ℝ)) :
    f 0 = (Real.exp (-1) : ℂ) := by
  have hne : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  rw [a.repr 0 (Metric.mem_ball_self zero_lt_one), Complex.ofReal_exp]
  simp [hm, nsmul_eq_mul, hne]

/-- Averaging τ over the roots of unity annihilates the terms of orders
1 through n-1. The first-variation sign makes each sampled value zero. -/
lemma roots_vanish (a : Atoms n f) (hn : 1 ≤ n)
    (hm : ∀ i, a.mass i = 1 / (n : ℝ)) (he : ‖coeff n f‖ = 2 / Real.exp 1)
    (ht : ∀ z, ‖z‖ = 1 → 0 ≤ tau n f z) : ∀ j, tau n f (root n j) = 0 := by
  have hsum : ∑ j, tau n f (root n j) = 0 := by
    rw [mean_tau hn, a.eval_zero hn hm, he, Complex.ofReal_re, Real.exp_neg, div_eq_mul_inv,
      sub_self, mul_zero]
  exact fun j => (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => ht _ (norm_root hn i))).mp
    hsum j (Finset.mem_univ _)

lemma nodes_eq_roots (a : Atoms n f) (hn : 1 ≤ n)
    (hs : ∀ i, tau n f (a.node i) = 0)
    (hr : ∀ j, tau n f (root n j) = 0)
    (hz : ∀ S : Finset ℂ, (∀ z ∈ S, ‖z‖ = 1 ∧ tau n f z = 0) → S.card ≤ n) :
    Finset.univ.image a.node = Finset.univ.image (root n) := by
  let A := Finset.univ.image a.node
  let R := Finset.univ.image (root n)
  have hA : A.card = n := by simp [A, Finset.card_image_of_injective _ a.distinct]
  have hR : R.card = n := by simp [R, Finset.card_image_of_injective _ (root_injective hn)]
  have hU : (A ∪ R).card ≤ n := by
    apply hz
    intro z h
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact ⟨a.unit i, hs i⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
      exact ⟨norm_root hn j, hr j⟩
  exact (Finset.eq_of_subset_of_card_le Finset.subset_union_left (hU.trans_eq hA.symm)).trans
    (Finset.eq_of_subset_of_card_le Finset.subset_union_right (hU.trans_eq hR.symm)).symm

/-- Identify the function from its masses and the *set* of nodes, without
imposing a particular ordering on the atomic representation. -/
lemma eq_example_of_nodes (a : Atoms n f) (hn : 1 ≤ n)
    (hm : ∀ i, a.mass i = 1 / (n : ℝ))
    (he : Finset.univ.image a.node = Finset.univ.image (root n)) :
    Set.EqOn f (exampleFn n) (Metric.ball 0 1) := by
  intro z hz
  let H (w : ℂ) := ((1 / (n : ℝ) : ℝ) : ℂ) * ((1 + w * z) / (1 - w * z))
  have hav : (∑ j, H (a.node j)) = (1 + z ^ n) / (1 - z ^ n) := by
    rw [← Finset.sum_image (f := H) a.distinct.injOn, he,
      Finset.sum_image (f := H) (root_injective hn).injOn]
    exact average_kernel hn hz
  rw [a.repr z hz]
  simp_rw [hm]
  exact congrArg (fun w : ℂ => Complex.exp (-w)) hav

end Atoms
end Krzyz
