module

public import Krzyz.Rotation
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Normalization used by the inverse phase manuscript

The coefficient of the example in §1 is negative. The target rotation
family uses a positive coefficient before rotation. Both phases are
handled here, including recovery on the disk without extending f.
-/

@[expose] public section
noncomputable section
namespace Krzyz

def Normalized (n : ℕ) (f : ℂ → ℂ) : Prop :=
  f 0 = (‖f 0‖ : ℂ) ∧ coeff n f = -(‖coeff n f‖ : ℂ)

def exampleFn (n : ℕ) (z : ℂ) : ℂ := Complex.exp (-((1 + z ^ n) / (1 - z ^ n)))

lemma unit_nth_root {n : ℕ} (hn : 1 ≤ n) {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ c ^ n = w := by
  obtain ⟨c, he⟩ := IsAlgClosed.exists_pow_nat_eq w hn
  refine ⟨c, ?_, he⟩
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (Nat.ne_of_gt hn)).mp
  rw [← norm_pow, he, hw, one_pow]

theorem exists_normalization {n : ℕ} (hn : 1 ≤ n) {f : ℂ → ℂ}
    (hf : IsExtremal n f) (hp : 0 < ‖coeff n f‖) :
    ∃ ζ c : ℂ, ‖ζ‖ = 1 ∧ ‖c‖ = 1 ∧
      IsExtremal n (fun z => ζ * f (c * z)) ∧ Normalized n (fun z => ζ * f (c * z)) := by
  have h0 := (hf.1.2 0 (Metric.mem_ball_self zero_lt_one)).1
  let ζ : ℂ := (‖f 0‖ : ℂ) / f 0
  have hζ : ‖ζ‖ = 1 := by
    unfold ζ
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self h0.ne']
  have hζ0 : ζ * f 0 = (‖f 0‖ : ℂ) := div_mul_cancel₀ _ (norm_pos_iff.mp h0)
  let w : ℂ := -(‖coeff n f‖ : ℂ) / (ζ * coeff n f)
  have hw : ‖w‖ = 1 := by
    unfold w
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), norm_mul,
      hζ, one_mul, div_self hp.ne']
  obtain ⟨c, hc, hc'⟩ := unit_nth_root hn hw
  have hcf : coeff n (fun z => ζ * f (c * z)) = -(‖coeff n f‖ : ℂ) := by
    rw [coeff_rotate hf.1 ζ hc, hc', mul_left_comm]
    exact div_mul_cancel₀ _ (mul_ne_zero (norm_ne_zero_iff.mp (by rw [hζ]; exact one_ne_zero))
        (norm_pos_iff.mp hp))
  have he : ‖coeff n (fun z => ζ * f (c * z))‖ = ‖coeff n f‖ := by
    rw [hcf, norm_neg, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  refine ⟨ζ, c, hζ, hc, ⟨admissible_rotate hf.1 hζ hc,
    fun g hg => (hf.2 g hg).trans_eq he.symm⟩, ?_, ?_⟩
  · simp only [mul_zero, hζ0, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  · rw [he, hcf]

theorem rotation_of_example {n : ℕ} (hn : 1 ≤ n) {f : ℂ → ℂ} {ζ c : ℂ}
    (hζ : ‖ζ‖ = 1) (hc : ‖c‖ = 1)
    (h : Set.EqOn (fun z => ζ * f (c * z)) (exampleFn n) (Metric.ball 0 1)) :
    IsRotation n f := by
  obtain ⟨d, hd, hd'⟩ := unit_nth_root (w := -1) hn (by simp)
  have hi : ‖c⁻¹‖ = 1 := by simp [hc]
  refine ⟨ζ⁻¹, d * c⁻¹, by simp [hζ], by simp [hd, hi], fun z hz => ?_⟩
  have he := h (mul_mem_disk hi.le hz)
  have hcn := norm_pos_iff.mp (show 0 < ‖c‖ from hc.symm ▸ zero_lt_one)
  have hζn := norm_pos_iff.mp (show 0 < ‖ζ‖ from hζ.symm ▸ zero_lt_one)
  dsimp only at he
  rw [mul_inv_cancel_left₀ hcn] at he
  rw [← inv_mul_cancel_left₀ hζn (f z), he, model, mul_assoc d c⁻¹ z, mul_pow d, hd']
  simp [exampleFn, sub_eq_add_neg]

end Krzyz
