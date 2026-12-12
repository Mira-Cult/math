module

public import Krzyz.Statement
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic

/-! Elementary identities for the `n`th roots of unity used in the equality argument. -/
@[expose] public section
noncomputable section
namespace Krzyz

/-- The standard primitive `n`th root of unity, raised to the `j`th power. -/
def root (n : ℕ) (j : Fin n) : ℂ :=
  (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ))) ^ j.val

private def rootBase (n : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ))

private lemma rootBase_primitive {n : ℕ} (hn : 1 ≤ n) :
    IsPrimitiveRoot (rootBase n) n := by
  apply Complex.isPrimitiveRoot_exp
  omega

lemma norm_root {n : ℕ} (hn : 1 ≤ n) (j : Fin n) : ‖root n j‖ = 1 := by
  have hn0 : n ≠ 0 := by omega
  change ‖rootBase n ^ j.val‖ = 1
  rw [norm_pow, (rootBase_primitive hn).norm'_eq_one hn0, one_pow]

lemma root_injective {n : ℕ} (hn : 1 ≤ n) : Function.Injective (root n) := by
  intro i j hij
  apply Fin.ext
  exact (rootBase_primitive hn).pow_inj i.isLt j.isLt (by simpa [root, rootBase] using hij)

lemma root_pow {n : ℕ} (hn : 1 ≤ n) (j : Fin n) : root n j ^ n = 1 := by
  have hζ := rootBase_primitive hn
  calc
    root n j ^ n = (rootBase n ^ n) ^ j.val := by
      change (rootBase n ^ j.val) ^ n = (rootBase n ^ n) ^ j.val
      rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ = 1 := by simp [hζ.pow_eq_one]

lemma sum_root_pow {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : 0 < k) (hk' : k < n) :
    ∑ j : Fin n, (root n j) ^ k = 0 := by
  let ζ := rootBase n
  have hζ := rootBase_primitive hn
  have hω : ζ ^ k ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by omega) hk'
  have hωpow : (ζ ^ k) ^ n = 1 := by
    rw [← pow_mul, Nat.mul_comm k n, pow_mul, hζ.pow_eq_one, one_pow]
  calc
    ∑ j : Fin n, (root n j) ^ k = ∑ j : Fin n, (ζ ^ k) ^ j.val := by
      apply Finset.sum_congr rfl
      intro j hj
      change (ζ ^ j.val) ^ k = (ζ ^ k) ^ j.val
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = ∑ i ∈ Finset.range n, (ζ ^ k) ^ i := Fin.sum_univ_eq_sum_range _ _
    _ = ((ζ ^ k) ^ n - 1) / (ζ ^ k - 1) := geom_sum_eq hω n
    _ = 0 := by simp [hωpow]

private lemma root_mul_z_ne_one {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (j : Fin n) : root n j * z ≠ 1 := by
  have hznorm : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
  have hnorm : ‖root n j * z‖ = ‖z‖ := by rw [norm_mul, norm_root hn j, one_mul]
  intro h
  have h' := congrArg norm h
  rw [hnorm, norm_one] at h'
  linarith

private lemma zpow_ne_one {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : z ^ n ≠ 1 := by
  have hznorm : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
  have hpow : ‖z‖ ^ n < 1 := pow_lt_one₀ (norm_nonneg z) hznorm (by omega)
  intro h
  have h' : ‖z‖ ^ n = 1 := by rw [← norm_pow, h, norm_one]
  linarith

private lemma finite_geom_root {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (j : Fin n) :
    (1 - root n j * z) * (∑ k : Fin n, (root n j * z) ^ k.val) = 1 - z ^ n := by
  have htz : root n j * z ≠ 1 := root_mul_z_ne_one hn hz j
  have hpow : (root n j * z) ^ n = z ^ n := by rw [mul_pow, root_pow hn, one_mul]
  rw [Fin.sum_univ_eq_sum_range, geom_sum_eq htz]
  rw [hpow]
  field_simp [htz]
  ring

private lemma sum_root_geometric {n : ℕ} (hn : 1 ≤ n) {z : ℂ} :
    ∑ j : Fin n, (∑ k : Fin n, (root n j * z) ^ k.val) = (n : ℂ) := by
  have hmoment (k : Fin n) :
      ∑ j : Fin n, (root n j * z) ^ k.val = if k.val = 0 then (n : ℂ) else 0 := by
    calc
      ∑ j : Fin n, (root n j * z) ^ k.val =
          ∑ j : Fin n, root n j ^ k.val * z ^ k.val := by
        apply Finset.sum_congr rfl
        intro j hj
        simp only [mul_pow]
      _ = (∑ j : Fin n, root n j ^ k.val) * z ^ k.val := by rw [← Finset.sum_mul]
      _ = if k.val = 0 then (n : ℂ) else 0 := by
        by_cases hk : k.val = 0
        · simp [hk]
        · simp [hk, sum_root_pow hn (Nat.pos_of_ne_zero hk) k.isLt]
  calc
    ∑ j : Fin n, (∑ k : Fin n, (root n j * z) ^ k.val) =
        ∑ k : Fin n, ∑ j : Fin n, (root n j * z) ^ k.val := Finset.sum_comm
    _ = ∑ k : Fin n, if k.val = 0 then (n : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      exact hmoment k
    _ = n := by
      let k₀ : Fin n := ⟨0, by omega⟩
      rw [Finset.sum_eq_single k₀]
      · simp [k₀]
      · intro k hk hne
        have hk0 : k.val ≠ 0 := by
          intro heq
          exact hne (Fin.ext heq)
        simp [hk0]
      · simp [k₀]

private lemma sum_root_reciprocal {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ∑ j : Fin n, (1 - root n j * z)⁻¹ = (n : ℂ) / (1 - z ^ n) := by
  have hzn : z ^ n ≠ 1 := zpow_ne_one hn hz
  have hden : 1 - z ^ n ≠ 0 := sub_ne_zero.mpr hzn.symm
  calc
    ∑ j : Fin n, (1 - root n j * z)⁻¹ =
        ∑ j : Fin n, (∑ k : Fin n, (root n j * z) ^ k.val) / (1 - z ^ n) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hgeom := finite_geom_root hn hz j
      have hrootden : 1 - root n j * z ≠ 0 := sub_ne_zero.mpr (root_mul_z_ne_one hn hz j).symm
      field_simp [hden, hrootden]
      exact hgeom.symm
    _ = (∑ j : Fin n, ∑ k : Fin n, (root n j * z) ^ k.val) / (1 - z ^ n) := by
      rw [Finset.sum_div]
    _ = (n : ℂ) / (1 - z ^ n) := by rw [sum_root_geometric hn]

lemma average_kernel {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (∑ j : Fin n, ((1 / (n : ℝ) : ℝ) : ℂ) *
      ((1 + root n j * z) / (1 - root n j * z))) = (1 + z ^ n) / (1 - z ^ n) := by
  have hzn : z ^ n ≠ 1 := zpow_ne_one hn hz
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hcoef : ((1 / (n : ℝ) : ℝ) : ℂ) = (n : ℂ)⁻¹ := by
    push_cast
    simp only [one_div]
  have hkernel :
      ∑ j : Fin n, ((1 + root n j * z) / (1 - root n j * z)) =
        2 * ((n : ℂ) / (1 - z ^ n)) - n := by
    calc
      ∑ j : Fin n, ((1 + root n j * z) / (1 - root n j * z)) =
          ∑ j : Fin n, (2 * (1 - root n j * z)⁻¹ - 1) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hden : 1 - root n j * z ≠ 0 :=
          sub_ne_zero.mpr (root_mul_z_ne_one hn hz j).symm
        field_simp [hden]
        ring
      _ = 2 * ((n : ℂ) / (1 - z ^ n)) - n := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_root_reciprocal hn hz]
        simp
  rw [← Finset.mul_sum, hcoef, hkernel]
  field_simp [hnC, hzn]
  ring

end Krzyz
end
