module

public import Krzyz.JetRepresentation

/-!
# The published normalization

Finite Taylor data give both classical extremal results in precisely
the non-strict convention of the Introduction to MSUV15. The proof of
the coefficient bound uses the strict formulations directly.
-/

@[expose] public section
noncomputable section
namespace Krzyz.Jet

theorem representation {n : ℕ} (hn : 1 ≤ n) (hj : AtomicJets) :
    Published.Representation n := by
  intro f hf h0 hmax
  obtain ⟨g, hg⟩ := exists_extremal hn hj
  have hp : 0 < ‖coeff n g‖ :=
    lt_of_lt_of_le (by positivity) (lower_of_extremal hn hg)
  obtain ⟨ζ, u, -, -, hG, hnorm⟩ := exists_normalization hn hg hp
  let G := fun z => ζ * g (u * z)
  obtain ⟨c, hc, hpow⟩ := unit_nth_root (w := -1) hn (by simp)
  have rotate (v : ℂ → ℂ) (hv : Admissible v) : Admissible (fun z => v (c * z)) := by
    simpa only [one_mul] using admissible_rotate hv (norm_one (α := ℂ)) hc
  have hle : ‖coeff n G‖ ≤ (coeff n f).re := by
    have hm := hmax _ (Published.of_admissible (rotate G hG.1))
      (by simpa only [G, mul_zero] using hnorm.1)
    rw [coeff_scale hG.1.1 hc.le, hpow, hnorm.2] at hm
    simpa only [neg_one_mul, neg_neg, Complex.ofReal_re] using hm
  have ha : Admissible f := by
    rcases Published.strict_or_zero hn hf with h|h
    · exact h
    · rw [h, Complex.zero_re] at hle
      exact False.elim ((hp.trans_le (hG.2 g hg.1)).not_ge hle)
  let v := fun z => f (c * z)
  have hv : coeff n v = -coeff n f := by
    rw [show v = (fun z => f (c * z)) from rfl, coeff_scale ha.1 hc.le, hpow, neg_one_mul]
  have hnv : ‖coeff n v‖ = ‖coeff n f‖ := by rw [hv, norm_neg]
  have hev : IsExtremal n v := by
    refine ⟨rotate f ha, fun w hw => ?_⟩
    rw [hnv]
    exact (hG.2 w hw).trans (hle.trans (Complex.re_le_norm _))
  have hreal : (coeff n f).re = ‖coeff n f‖ :=
    (Complex.re_le_norm _).antisymm ((hG.2 f ha).trans hle)
  have hnormv : Normalized n v := by
    refine ⟨by simpa only [v, mul_zero] using h0, ?_⟩
    have him : (coeff n f).im = 0 := Complex.abs_re_eq_norm.mp (by rw [hreal, abs_norm])
    rw [hnv, hv]
    congr 1
    apply Complex.ext <;> simp [him, hreal]
  obtain ⟨k, hk, hkn, ⟨a⟩⟩ := represents_maxima hn hj _ hev hnormv
  refine ⟨k, hk, hkn, fun i => a.node i * c⁻¹, a.mass,
    fun i => by simp [a.unit i, hc], a.positive, ?_⟩
  intro z hz
  have hi : ‖c⁻¹‖ = 1 := by simp [hc]
  have hval := a.repr (c⁻¹ * z) (mul_mem_disk hi.le hz)
  have hcn : c ≠ 0 := norm_pos_iff.mp (by rw [hc]; exact zero_lt_one)
  unfold v at hval
  rw [mul_inv_cancel_left₀ hcn] at hval
  rw [hval, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc, add_comm _ (1 : ℂ), ← neg_sub (1 : ℂ), div_neg, mul_neg]

end Krzyz.Jet
