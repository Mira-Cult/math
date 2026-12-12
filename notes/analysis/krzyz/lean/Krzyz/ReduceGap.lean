module

public import Krzyz.Minimum
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Reducing interval comparison to a short right side in the model gap

A simultaneous translation or reflection of the interval and evaluation point
preserves the average of symmetric data. We transport a negative minimum of the
comparison function to the first half-period, rule out the edge of the patch by
continuity, and reflect once more if the short side is on the left.
-/

open Set Filter Topology MeasureTheory Real
@[expose] public section
noncomputable section
namespace Krzyz.Average

variable {F ψ : ℝ → ℝ} {l r x c : ℝ}

/-- Translating both the slit and the observation point by a period preserves
the average, including its prescribed values off the slit. -/
theorem H_add_period (hp : Function.Periodic F c) (l r x : ℝ) :
    H (l + c) (r + c) F (x + c) = H l r F x := by
  have hi : x + c ∈ Ioo (l + c) (r + c) ↔ x ∈ Ioo l r := by simp
  have ho : (fun t => t + c) ⁻¹' outside (l + c) (r + c) = outside l r := by
    ext t
    simp [outside]
  simp only [H, hi, hp x]
  split
  · rw [← (measurePreserving_add_right volume c).setIntegral_preimage_emb
        (MeasurableEquiv.addRight c).measurableEmbedding, ho]
    simp only [density, W, S, add_sub_add_right_eq_sub, hp _]
  · rfl

private theorem density_neg (l r x t : ℝ) :
    density (-r) (-l) (-x) (-t) = density l r x t := by
  unfold density W S
  rw [show (-x - -r) * (-l - -x) = (x - l) * (r - x) by ring,
    show (-t - -r) * (-t - -l) = (t - l) * (t - r) by ring,
    show -x - -t = -(x - t) by ring, abs_neg]

/-- Reflection through zero preserves interval averages of even data. -/
theorem H_neg (he : Function.Even F) (l r x : ℝ) :
    H (-r) (-l) F (-x) = H l r F x := by
  have hi : -x ∈ Ioo (-r) (-l) ↔ x ∈ Ioo l r := by simp [and_comm]
  have ho : Neg.neg ⁻¹' outside (-r) (-l) = outside l r := by
    ext t
    simp [outside, or_comm]
  simp only [H, hi, he x]
  split
  · rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding, ho]
    simp only [density_neg, he _]
  · rfl

/-- Simultaneous translation by a common period preserves the full comparison
function, hence also every strict comparison. -/
theorem comparison_add_period (hpF : Function.Periodic F c) (hp : Function.Periodic ψ c)
    (l r x : ℝ) :
    F (x + c) + ψ (x + c) - H (l + c) (r + c) F (x + c) =
      F x + ψ x - H l r F x := by
  rw [H_add_period hpF, hpF x, hp x]

/-- Reflection preserves the full comparison function for even data. -/
theorem comparison_neg (heF : Function.Even F) (he : Function.Even ψ) (l r x : ℝ) :
    F (-x) + ψ (-x) - H (-r) (-l) F (-x) = F x + ψ x - H l r F x := by
  rw [H_neg heF, heF x, he x]

private def NegativeMinimum (F ψ : ℝ → ℝ) (l r x : ℝ) : Prop :=
  x ∈ Ioo l r ∧ F x + ψ x - H l r F x < 0 ∧
    IsLocalMin (fun y => F y + ψ y - H l r F y) x

private theorem NegativeMinimum.translate (hm : NegativeMinimum F ψ l r x)
    (hpF : Function.Periodic F c) (hp : Function.Periodic ψ c) :
    NegativeMinimum F ψ (l + c) (r + c) (x + c) := by
  obtain ⟨hx, hn, hm⟩ := hm
  refine ⟨by simpa using hx, by rwa [comparison_add_period hpF hp], ?_⟩
  have hc : ContinuousAt (fun y => y - c) (x + c) := by fun_prop
  have ha : IsLocalMin (fun y => F y + ψ y - H l r F y) (x + c - c) := by
    simpa using hm
  apply (ha.comp_continuous (g := fun y => y - c) (b := x + c) hc).congr
  apply Eventually.of_forall
  intro y
  simpa only [Function.comp_apply, sub_add_cancel] using
    (comparison_add_period hpF hp l r (y - c)).symm

private theorem NegativeMinimum.reflect (hm : NegativeMinimum F ψ l r x)
    (heF : Function.Even F) (he : Function.Even ψ) :
    NegativeMinimum F ψ (-r) (-l) (-x) := by
  obtain ⟨hx, hn, hm⟩ := hm
  refine ⟨⟨neg_lt_neg hx.2, neg_lt_neg hx.1⟩, by rwa [comparison_neg heF he], ?_⟩
  have hc : ContinuousAt (fun y => -y) (-x) := by fun_prop
  have ha : IsLocalMin (fun y => F y + ψ y - H l r F y) (- -x) := by
    simpa using hm
  apply (ha.comp_continuous hc).congr
  apply Eventually.of_forall
  intro y
  simpa only [Function.comp_apply, neg_neg] using (comparison_neg heF he l r (-y)).symm

private theorem NegativeMinimum.reduce (hm : NegativeMinimum F ψ l r x)
    (hpF : Function.Periodic F (2 * π)) (hp : Function.Periodic ψ (2 * π))
    (heF : Function.Even F) (he : Function.Even ψ) :
    ∃ a b z, z ∈ Icc 0 π ∧ NegativeMinimum F ψ a b z := by
  obtain ⟨k, hk, _⟩ := existsUnique_sub_zsmul_mem_Ioc two_pi_pos x (-π)
  let c := -(k • (2 * π))
  have hz : x + c ∈ Ioc (-π) π := by
    rw [show -π + 2 * π = π by ring, sub_eq_add_neg] at hk
    exact hk
  have hn := hm.translate (hpF.zsmul k).neg (hp.zsmul k).neg
  rcases le_total 0 (x + c) with h | h
  · exact ⟨l + c, r + c, x + c, ⟨h, hz.2⟩, hn⟩
  · exact ⟨-(r + c), -(l + c), -(x + c), ⟨neg_nonneg.mpr h, by linarith [hz.1]⟩,
      hn.reflect heF he⟩

private theorem zero_in_gap (hψ : ∀ y, 0 ≤ ψ y)
    (hs : ∀ y, 0 < ψ y ↔ ∃ k : ℤ,
      y - (k : ℝ) * (2 * π) ∈ Ioo (-(1 + π / 2)) (1 + π / 2))
    (hx : x ∈ Ioo (1 + π / 2) (2 * π - (1 + π / 2))) : ψ x = 0 := by
  refine le_antisymm (le_of_not_gt ?_) (hψ x)
  intro hpos
  obtain ⟨k, hk⟩ := (hs x).mp hpos
  rcases le_or_gt k 0 with h | h
  · have hk0 : (k : ℝ) ≤ 0 := by exact_mod_cast h
    linarith [mul_nonpos_of_nonpos_of_nonneg hk0 two_pi_pos.le, hx.1, hk.2]
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    linarith [mul_le_mul_of_nonneg_right hk1 two_pi_pos.le, hx.2, hk.1]

/-- A negative value on the first half-period cannot lie at the patch boundary:
strict negativity would persist to its left, inside the positive patch. -/
private theorem gap_start_lt
    (hK : Continuous (fun y => F y + ψ y - H l r F y))
    (hs : ∀ y, 0 < ψ y ↔ ∃ k : ℤ,
      y - (k : ℝ) * (2 * π) ∈ Ioo (-(1 + π / 2)) (1 + π / 2))
    (hint : ∀ y, y ∈ Ioo l r → 0 < ψ y → 0 ≤ F y + ψ y - H l r F y)
    (hx : x ∈ Ioo l r) (hx0 : 0 ≤ x) (hn : F x + ψ x - H l r F x < 0) :
    1 + π / 2 < x := by
  by_contra! hle
  have hneg : ∀ᶠ y in 𝓝 x, F y + ψ y - H l r F y < 0 :=
    hK.continuousAt.eventually_lt continuousAt_const hn
  have hlo : -(1 + π / 2) < x := by linarith [pi_pos]
  have he : ∀ᶠ y in 𝓝[<] x, y ∈ Ioo l r ∧ y ∈ Ioo (-(1 + π / 2)) (1 + π / 2) ∧
      F y + ψ y - H l r F y < 0 := by
    filter_upwards [eventually_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hx.1 hx.2),
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlo), hneg.filter_mono nhdsWithin_le_nhds]
      with y hy hi hj hn'
    exact ⟨hi, ⟨hj, lt_of_lt_of_le hy hle⟩, hn'⟩
  obtain ⟨y, hy, hpatch, hny⟩ := he.exists
  have hp : 0 < ψ y := (hs y).mpr ⟨0, by simpa using hpatch⟩
  exact hny.not_ge (hint y hy hp)

/-- Interval comparison follows from the comparison on the positive patches
and in the open gap with right endpoint less than three tenths away. The
hypotheses on the density, the profile and these two comparisons are explicit. -/
theorem comparison_of_short_right
    (hm : ∀ l r : ℝ, ∀ z ∈ Ioo l r, ∫ t in outside l r, density l r z t = 1)
    (hF : ∀ x, F x = ψ x - cos x) (hc : Continuous ψ) (hψ : ∀ x, 0 ≤ ψ x)
    (he : Function.Even ψ) (hp : Function.Periodic ψ (2 * π))
    (hs : ∀ x, 0 < ψ x ↔ ∃ k : ℤ,
      x - (k : ℝ) * (2 * π) ∈ Ioo (-(1 + π / 2)) (1 + π / 2))
    (h1 : ∀ x, F x ≤ 1)
    (hint : ∀ l r x, x ∈ Ioo l r → 0 < ψ x → 0 ≤ F x + ψ x - H l r F x)
    (hshort : ∀ l r x, x ∈ Ioo l r →
      x ∈ Ioo (1 + π / 2) (2 * π - (1 + π / 2)) →
      r < x + 3 / 10 → 0 ≤ F x + ψ x - H l r F x) :
    ∀ l r x, x ∈ Ioo l r → 0 ≤ F x + ψ x - H l r F x := by
  have hFc : Continuous F := by
    rw [show F = fun t => ψ t - cos t from funext hF]
    exact hc.sub continuous_cos
  have hB (t : ℝ) : |F t| ≤ 1 := by
    exact abs_le.mpr ⟨by linarith [hF t, hψ t, cos_le_one t], h1 t⟩
  have heF : Function.Even F := by
    intro t
    rw [hF, hF, he t, cos_neg]
  have hpF : Function.Periodic F (2 * π) := by
    intro t
    rw [hF, hF, hp t, cos_add_two_pi]
  intro a b y _
  by_contra! hneg
  obtain ⟨z, hz, hzn, hzm⟩ := exists_negative_min (hm a b) hFc hB hc hψ hneg
  have hmin : NegativeMinimum F ψ a b z := ⟨hz, hzn, hzm⟩
  obtain ⟨l, r, x, hxπ, hx, hn, hmin'⟩ := hmin.reduce hpF hp heF he
  have hK : Continuous (fun t => F t + ψ t - H l r F t) :=
    (hFc.add hc).sub (H_continuous_of_mass (hm l r) hFc hB)
  have hR := gap_start_lt hK hs (hint l r) hx hxπ.1 hn
  have hg : x ∈ Ioo (1 + π / 2) (2 * π - (1 + π / 2)) :=
    ⟨hR, by linarith [hxπ.2]⟩
  have hzero : ∀ᶠ t in 𝓝 x, ψ t = 0 := by
    filter_upwards [Ioo_mem_nhds hg.1 hg.2] with t ht
    exact zero_in_gap hψ hs ht
  have hcos : ∀ᶠ t in 𝓝 x, F t = -cos t := by
    filter_upwards [hzero] with t ht
    rw [hF, ht, zero_sub]
  have hd := short_side_of_gap_min (hm l r) hFc hB h1 hx ⟨hR, hxπ.2⟩ hzero hcos hn hmin'
  rcases min_lt_iff.mp hd with hleft | hright
  · -- Reflection about π carries a short left side to a short right side.
    have hi : -x + 2 * π ∈ Ioo (-r + 2 * π) (-l + 2 * π) :=
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hj : -x + 2 * π ∈ Ioo (1 + π / 2) (2 * π - (1 + π / 2)) :=
      ⟨by linarith [hg.2], by linarith [hg.1]⟩
    have h := hshort _ _ _ hi hj (by linarith)
    rw [comparison_add_period hpF hp, comparison_neg heF he] at h
    exact hn.not_ge h
  · exact hn.not_ge (hshort _ _ _ hx hg (by linarith))

end Krzyz.Average
