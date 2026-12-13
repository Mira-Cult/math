module

public import Krzyz.Phase
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Allocation of root occurrences to real pole gaps

For §1, count the roots by their indices, so that multiplicities are retained.
Gaps beginning at different representatives of the same pole have the same
image under the lift. Consequently the upper bound of two occurrences per
gap is sharp in every gap if there are twice as many occurrences as poles.
-/

@[expose] public section
noncomputable section
namespace Krzyz.Phase

open Set Complex

variable {n N : ℕ} {f : ℂ → ℂ} {a : Atoms N f} {u v x y : ℝ}

/-- Two consecutive real poles, in increasing order. -/
def Gap (a : Atoms N f) (n : ℕ) (u v : ℝ) : Prop :=
  u < v ∧ ¬RegularAt a n u ∧ ¬RegularAt a n v ∧
    ∀ x ∈ Ioo u v, RegularAt a n x

/-- A root value has an angular representative strictly between the poles. -/
def InGap (n : ℕ) (u v : ℝ) (w : ℂ) : Prop :=
  ∃ x ∈ Ioo u v, lift n x = w

lemma period_pos (hn : 1 ≤ n) : 0 < period n := by
  unfold period
  positivity

lemma real_lift_periodic (hn : 1 ≤ n) :
    Function.Periodic (fun x : ℝ => lift n x) (period n) := by
  intro x
  simpa only [Complex.ofReal_add] using lift_periodic hn (x : ℂ)

lemma exists_real_lift (hn : 1 ≤ n) {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ x : ℝ, lift n x = w := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  refine ⟨w.arg * n, ?_⟩
  have h : I * ((↑(w.arg * n : ℝ)) : ℂ) / n = ↑w.arg * I := by
    push_cast
    field_simp
  rw [lift, h]
  simpa only [hw, Complex.ofReal_one, one_mul] using norm_mul_exp_arg_mul_I w

lemma exists_lift_Ico (hn : 1 ≤ n) (u : ℝ) {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ x ∈ Ico u (u + period n), lift n x = w := by
  obtain ⟨y, hy⟩ := exists_real_lift hn hw
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico (period_pos hn) y u
  exact ⟨_, hk, (((real_lift_periodic hn).zsmul k).sub_eq y).trans hy⟩

lemma lift_injOn_Ico (hn : 1 ≤ n) (u : ℝ) :
    InjOn (fun x : ℝ => lift n x) (Ico u (u + period n)) := by
  have hn0 : 0 < (n : ℝ) := by positivity
  have hlen : (u + period n) / n - u / n ≤ 2 * Real.pi := by
    rw [← sub_div, add_sub_cancel_left, period, mul_div_cancel_right₀ _ hn0.ne']
  have hmem : ∀ z ∈ Ico u (u + period n), z / n ∈ Ico (u / n) ((u + period n) / n) :=
    fun z hz => ⟨div_le_div_of_nonneg_right hz.1 hn0.le, div_lt_div_of_pos_right hz.2 hn0⟩
  have hcoe (z : ℝ) : (Circle.exp (z / n) : ℂ) = lift n z := by
    rw [Circle.coe_exp, lift, ofReal_div, ofReal_natCast, div_mul_eq_mul_div, mul_comm (z : ℂ)]
  intro x hx y hy hxy
  apply (div_left_inj' hn0.ne').mp
  apply Circle.exp_injOn_Ico hlen (hmem _ hx) (hmem _ hy)
  exact Subtype.ext ((hcoe x).trans (hxy.trans (hcoe y).symm))

lemma Gap.length_le_period (hg : Gap a n u v) (hn : 1 ≤ n) :
    v - u ≤ period n := by
  by_contra! h
  have hu : u + period n ∈ Ioo u v := ⟨lt_add_of_pos_right _ (period_pos hn), by linarith⟩
  have hr := hg.2.2.2 _ hu
  rw [RegularAt, ofReal_add, lift_periodic hn] at hr
  exact hg.2.1 hr

lemma Gap.lift_injOn (hg : Gap a n u v) (hn : 1 ≤ n) :
    InjOn (fun x : ℝ => lift n x) (Ioo u v) := by
  apply (lift_injOn_Ico hn u).mono
  intro z hz
  exact ⟨hz.1.le, hz.2.trans_le (by linarith [hg.length_le_period hn])⟩

lemma not_regularAt_iff {z : ℂ} :
    ¬RegularAt a n z ↔ ∃ j, a.node j * lift n z = 1 := by
  simp only [RegularAt, not_forall, ne_eq, not_not]

/-- For each regular cut x choose the representatives pⱼ of the poles in
[x,x+T). The last one shifted back by T and the first one surround x. -/
theorem exists_gap (a : Atoms N f) (hn : 1 ≤ n) (hN : 1 ≤ N) {x : ℝ}
    (hx : RegularAt a n x) : ∃ u v : ℝ, Gap a n u v ∧ x ∈ Ioo u v := by
  have hrep (j : Fin N) : ∃ p ∈ Ico x (x + period n), a.node j * lift n p = 1 := by
    have hunit : ‖(a.node j)⁻¹‖ = 1 := by rw [norm_inv, a.unit, inv_one]
    obtain ⟨p, hp, he⟩ := exists_lift_Ico hn x hunit
    have hne : a.node j ≠ 0 := norm_ne_zero_iff.mp (by rw [a.unit]; exact one_ne_zero)
    exact ⟨p, hp, by rw [he, mul_inv_cancel₀ hne]⟩
  choose p hp he using hrep
  have hall (z : ℝ) (hz : z ∈ Ico x (x + period n))
      (hs : ¬RegularAt a n z) : ∃ j, z = p j := by
    obtain ⟨j, hj⟩ := not_regularAt_iff.mp hs
    exact ⟨j, lift_injOn_Ico hn x hz (hp j)
      ((inv_eq_of_mul_eq_one_right hj).symm.trans (inv_eq_of_mul_eq_one_right (he j)))⟩
  have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  obtain ⟨l, -, hmax⟩ := Finset.univ.exists_max_image p hne
  obtain ⟨r, -, hmin⟩ := Finset.univ.exists_min_image p hne
  have hleft : p l - period n < x := sub_lt_iff_lt_add.mpr (hp l).2
  have hright : x < p r := lt_of_le_of_ne (hp r).1 (fun e => hx r (e.symm ▸ he r))
  refine ⟨p l - period n, p r, ⟨hleft.trans hright, ?_, ?_, ?_⟩, hleft, hright⟩
  · apply not_regularAt_iff.mpr
    refine ⟨l, ?_⟩
    have ht : lift n ↑(p l - period n) = lift n ↑(p l) := (real_lift_periodic hn).sub_eq (p l)
    rw [ht, he]
  · exact fun hr => hr r (he r)
  · rintro z ⟨hzl, hzr⟩
    by_contra hs
    rcases lt_or_ge z x with hz | hz
    · have hm : z + period n ∈ Ico x (x + period n) :=
        ⟨(hp l).1.trans (sub_lt_iff_lt_add.mp hzl).le, add_lt_add_left hz _⟩
      have hs' : ¬RegularAt a n ↑(z + period n) := by
        rwa [RegularAt, ofReal_add, lift_periodic hn]
      obtain ⟨j, hj⟩ := hall _ hm hs'
      exact (sub_lt_iff_lt_add.mp hzl).not_ge (hj ▸ hmax j (Finset.mem_univ j))
    · obtain ⟨j, hj⟩ := hall z ⟨hz, hzr.trans (hp r).2⟩ hs
      exact hzr.not_ge (hj ▸ hmin j (Finset.mem_univ j))

private lemma lift_translate {u' : ℝ} (he : lift n u = lift n u') (d : ℝ) :
    lift n ↑(u + d) = lift n ↑(u' + d) := by
  unfold lift at *
  simp only [ofReal_add, mul_add, add_div, Complex.exp_add, he]

/-- A different angular representative of the same left pole gives a gap
of equal length. Only the additive law of the exponential is needed. -/
lemma Gap.length_eq_of_lift_eq {u' v' : ℝ} (hg : Gap a n u v) (hg' : Gap a n u' v')
    (he : lift n u = lift n u') : v - u = v' - u' := by
  rcases lt_trichotomy (v - u) (v' - u') with h | h | h
  · have hs := hg'.2.2.2 (u' + (v - u)) ⟨by linarith [hg.1], by linarith⟩
    rw [RegularAt, ← lift_translate he, add_sub_cancel] at hs
    exact False.elim (hg.2.2.1 hs)
  · exact h
  · have hs := hg.2.2.2 (u + (v' - u')) ⟨by linarith [hg'.1], by linarith⟩
    rw [RegularAt, lift_translate he, add_sub_cancel] at hs
    exact False.elim (hg'.2.2.1 hs)

lemma Gap.inGap_of_lift_eq {u' v' : ℝ} {w : ℂ} (hg : Gap a n u v) (hg' : Gap a n u' v')
    (he : lift n u = lift n u') (hw : InGap n u v w) : InGap n u' v' w := by
  obtain ⟨x, ⟨hxl, hxr⟩, rfl⟩ := hw
  have hlength := hg.length_eq_of_lift_eq hg' he
  refine ⟨u' + (x - u), ⟨by linarith, by linarith⟩, ?_⟩
  rw [← lift_translate he, add_sub_cancel]

/-- Equality in the union bound forces every one of N bins to contain two
indices. No disjointness assumption on the bins is needed. -/
private lemma cover_card_eq (s : Fin N → Finset (Fin (2 * N)))
    (hcover : ∀ i, ∃ j, i ∈ s j) (hbound : ∀ j, (s j).card ≤ 2) (j : Fin N) :
    (s j).card = 2 := by
  have hsub : Finset.univ ⊆ Finset.univ.biUnion s := by
    intro i _
    obtain ⟨k, hk⟩ := hcover i
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hk⟩
  have hle (k : Fin N) (_ : k ∈ Finset.univ) : (s k).card ≤ 2 := hbound k
  have heq : ∑ k, (s k).card = ∑ _k : Fin N, (2 : ℕ) := by
    apply le_antisymm (Finset.sum_le_sum hle)
    calc
      _ = (Finset.univ : Finset (Fin (2 * N))).card := by simp [Nat.mul_comm]
      _ ≤ (Finset.univ.biUnion s).card := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_biUnion_le
  exact (Finset.sum_eq_sum_iff_of_le hle).mp heq j (Finset.mem_univ _)

/-- Every gap contains two distinct root indices. The values at these
indices can coincide. -/
theorem Gap.exists_pair (hg : Gap a n u v) (hn : 1 ≤ n) (hN : 1 ≤ N)
    (r : Fin (2 * N) → ℂ) (hunit : ∀ i, ‖r i‖ = 1)
    (havoid : ∀ i j, a.node j * r i ≠ 1)
    (hbound : ∀ u v, Gap a n u v → ∀ s : Finset (Fin (2 * N)),
      (∀ i ∈ s, InGap n u v (r i)) → s.card ≤ 2) :
    ∃ i k, i ≠ k ∧ InGap n u v (r i) ∧ InGap n u v (r k) := by
  classical
  let s (j : Fin N) := Finset.univ.filter (fun i =>
    ∃ l b : ℝ, Gap a n l b ∧ a.node j * lift n l = 1 ∧ InGap n l b (r i))
  have hcover (i : Fin (2 * N)) : ∃ j, i ∈ s j := by
    obtain ⟨x, hx⟩ := exists_real_lift hn (hunit i)
    have hr : RegularAt a n x := by rw [RegularAt, hx]; exact havoid i
    obtain ⟨l, b, hgap, hm⟩ := exists_gap a hn hN hr
    obtain ⟨j, hj⟩ := not_regularAt_iff.mp hgap.2.1
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, b, hgap, hj, x, hm, hx⟩⟩
  have hall (j : Fin N) (l b : ℝ) (hgap : Gap a n l b) (hj : a.node j * lift n l = 1) :
      ∀ i ∈ s j, InGap n l b (r i) := by
    intro i hi
    obtain ⟨l', b', hgap', hj', hi'⟩ := (Finset.mem_filter.mp hi).2
    exact hgap'.inGap_of_lift_eq hgap
      ((inv_eq_of_mul_eq_one_right hj').symm.trans (inv_eq_of_mul_eq_one_right hj)) hi'
  have hle (j : Fin N) : (s j).card ≤ 2 := by
    by_cases h : s j = ∅
    · simp [h]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr h
    obtain ⟨l, b, hgap, hj, -⟩ := (Finset.mem_filter.mp hi).2
    exact hbound l b hgap (s j) (hall j l b hgap hj)
  obtain ⟨j, hj⟩ := not_regularAt_iff.mp hg.2.1
  obtain ⟨i, k, hik, hs⟩ := Finset.card_eq_two.mp (cover_card_eq s hcover hle j)
  exact ⟨i, k, hik, hall j u v hg hj i (by simp [hs]), hall j u v hg hj k (by simp [hs])⟩

theorem Gap.exists_root (hg : Gap a n u v) (hn : 1 ≤ n) (hN : 1 ≤ N)
    (r : Fin (2 * N) → ℂ) (hunit : ∀ i, ‖r i‖ = 1)
    (havoid : ∀ i j, a.node j * r i ≠ 1)
    (hbound : ∀ u v, Gap a n u v → ∀ s : Finset (Fin (2 * N)),
      (∀ i ∈ s, InGap n u v (r i)) → s.card ≤ 2) :
    ∃ i, InGap n u v (r i) := by
  obtain ⟨i, -, -, hi, -⟩ := hg.exists_pair hn hN r hunit havoid hbound
  exact ⟨i, hi⟩

end Krzyz.Phase
