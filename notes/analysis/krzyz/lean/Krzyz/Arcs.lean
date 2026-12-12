module

public import Krzyz.GapCount

/-!
# Intervals of positive height around individual poles

The zero set in each pole gap is a nonempty interval. A positive component
therefore contains exactly one pole, and adjacent components may share a
zero endpoint.
-/

@[expose] public section
noncomputable section
namespace Krzyz.Phase

open Set

variable {n N : ℕ} {f : ℂ → ℂ}

/-- An interval of positive height with zero endpoints and exactly one pole. -/
structure Arc (a : Atoms N f) (n : ℕ) (w : ℝ → ℝ) (l u r : ℝ) : Prop where
  left : l < u
  right : u < r
  pole : ¬RegularAt a n u
  zeroLeft : w l = 0
  zeroRight : w r = 0
  positive : ∀ x ∈ Ioo l r, 0 < w x
  only : ∀ x ∈ Icc l r, ¬RegularAt a n x → x = u

variable {a : Atoms N f} {w : ℝ → ℝ} {l u r x l' u' r' : ℝ}

/-- Overlapping positive intervals with zero endpoints coincide. The
unique pole then identifies their middle label. -/
theorem Arc.unique (h : Arc a n w l u r) (h' : Arc a n w l' u' r')
    (hx : x ∈ Ioo l r) (hx' : x ∈ Ioo l' r') : l = l' ∧ u = u' ∧ r = r' := by
  have hl : l = l' := by
    rcases lt_trichotomy l l' with hlt | he | hgt
    · exact ((h.positive _ ⟨hlt, hx'.1.trans hx.2⟩).ne' h'.zeroLeft).elim
    · exact he
    · exact ((h'.positive _ ⟨hgt, hx.1.trans hx'.2⟩).ne' h.zeroLeft).elim
  have hr : r = r' := by
    rcases lt_trichotomy r r' with hlt | he | hgt
    · exact ((h'.positive _ ⟨hx'.1.trans hx.2, hlt⟩).ne' h.zeroRight).elim
    · exact he
    · exact ((h.positive _ ⟨hx.1.trans hx'.2, hgt⟩).ne' h'.zeroRight).elim
  exact ⟨hl, h'.only _ (by rw [← hl, ← hr]; exact ⟨h.left.le, h.right.le⟩) h.pole, hr⟩

theorem Arc.unique_pole (h : Arc a n w l u r) (h' : Arc a n w l' u r') :
    l = l' ∧ r = r' := by
  obtain ⟨hl, -, hr⟩ := h.unique h' ⟨h.left, h.right⟩ ⟨h'.left, h'.right⟩
  exact ⟨hl, hr⟩

/-- Every integer translate by the real period preserves arcs. -/
theorem Arc.translate (h : Arc a n w l u r) (hn : 1 ≤ n)
    (hwper : Function.Periodic w (period n)) (k : ℤ) :
    Arc a n w (l + k • period n) (u + k • period n) (r + k • period n) := by
  let d := k • period n
  have hp : Function.Periodic (fun z : ℝ => lift n z) d := (real_lift_periodic hn).zsmul k
  have hw : Function.Periodic w d := hwper.zsmul k
  refine ⟨(add_lt_add_iff_right d).mpr h.left, (add_lt_add_iff_right d).mpr h.right,
    ?_, (hw l).trans h.zeroLeft, (hw r).trans h.zeroRight, ?_, ?_⟩
  · have heq : lift n ↑(u + k • period n) = lift n u := hp u
    rw [RegularAt, heq]
    exact h.pole
  · rintro z ⟨h1, h2⟩
    rw [← hw.sub_eq z]
    exact h.positive _ ⟨lt_sub_iff_add_lt.mpr h1, sub_lt_iff_lt_add.mpr h2⟩
  · rintro z ⟨h1, h2⟩ hz
    apply sub_eq_iff_eq_add.mp
    apply h.only _ ⟨le_sub_iff_add_le.mpr h1, sub_le_iff_le_add.mpr h2⟩
    have heq : lift n ↑(z - k • period n) = lift n z := hp.sub_eq z
    rw [RegularAt, heq]
    exact hz

/-- A pole has an immediately preceding pole. We take representatives in
[u,u+T) and translate the largest one back by T. -/
theorem exists_gap_ending_at (a : Atoms N f) (hn : 1 ≤ n) (hu : ¬RegularAt a n u) :
    ∃ l, Gap a n l u := by
  obtain ⟨j₀, -⟩ := not_regularAt_iff.mp hu
  have hrep (j : Fin N) : ∃ p ∈ Ico u (u + period n), a.node j * lift n p = 1 := by
    have hunit : ‖(a.node j)⁻¹‖ = 1 := by rw [norm_inv, a.unit, inv_one]
    obtain ⟨p, hp, he⟩ := exists_lift_Ico hn u hunit
    have hne : a.node j ≠ 0 := norm_ne_zero_iff.mp (by rw [a.unit]; exact one_ne_zero)
    exact ⟨p, hp, by rw [he, mul_inv_cancel₀ hne]⟩
  choose p hp he using hrep
  obtain ⟨j, -, hmax⟩ := Finset.univ.exists_max_image p ⟨j₀, Finset.mem_univ _⟩
  refine ⟨p j - period n, sub_lt_iff_lt_add.mpr (hp j).2, ?_, hu, ?_⟩
  · apply not_regularAt_iff.mpr
    have heq : lift n ↑(p j - period n) = lift n ↑(p j) := (real_lift_periodic hn).sub_eq (p j)
    exact ⟨j, by rw [heq, he]⟩
  · rintro y ⟨hy, hy'⟩ i hi
    have hlt := sub_lt_iff_lt_add.mp hy
    have hm : y + period n ∈ Ico u (u + period n) :=
      ⟨(hp j).1.trans hlt.le, add_lt_add_left hy' _⟩
    have heq : lift n ↑(y + period n) = lift n y := real_lift_periodic hn y
    have hpi := lift_injOn_Ico hn u hm (hp i) (heq.trans
      ((inv_eq_of_mul_eq_one_right hi).symm.trans (inv_eq_of_mul_eq_one_right (he i))))
    exact hlt.not_ge (hpi ▸ hmax i (Finset.mem_univ i))

/-- There is a zero strictly between any two distinct ordered poles. -/
lemma exists_zero_between_poles (a : Atoms N f) (hn : 1 ≤ n)
    (hzero : ∀ u v, Gap a n u v → ∃ x ∈ Ioo u v, w x = 0)
    (hu : ¬RegularAt a n u) (hr : ¬RegularAt a n r) (hur : u < r) :
    ∃ x ∈ Ioo u r, w x = 0 := by
  obtain ⟨l, hg⟩ := exists_gap_ending_at a hn hr
  have hul : u ≤ l := le_of_not_gt fun h => hu (hg.2.2.2 _ ⟨h, hur⟩)
  obtain ⟨z, hz, he⟩ := hzero _ _ hg
  exact ⟨z, ⟨hul.trans_lt hz.1, hz.2⟩, he⟩

/-- Take the last zero to the left and the first to the right. A periodic
zero supplies finite closed search intervals, including for a singleton
zero set modulo the period. -/
private lemma positive_component (hn : 1 ≤ n) (hw : Continuous w)
    (hwper : Function.Periodic w (period n)) (hnn : ∀ t, 0 ≤ w t)
    (hz : ∃ t, w t = 0) (hx : 0 < w x) :
    ∃ l r, x ∈ Ioo l r ∧ w l = 0 ∧ w r = 0 ∧ ∀ z ∈ Ioo l r, 0 < w z := by
  obtain ⟨t, ht⟩ := hz
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico (period_pos hn) t x
  let b := t - k • period n
  have hb : w b = 0 := ((hwper.zsmul k).sub_eq t).trans ht
  have ha : w (b - period n) = 0 := (hwper.sub_eq b).trans hb
  have hc : IsClosed {z | w z = 0} := isClosed_eq hw continuous_const
  obtain ⟨l, ⟨⟨hal, hlx⟩, hl⟩, hlast⟩ :=
    (isCompact_Icc.inter_right hc).exists_isGreatest
      ⟨b - period n, ⟨le_rfl, (sub_lt_iff_lt_add.mpr hk.2).le⟩, ha⟩
  obtain ⟨r, ⟨⟨hxr, hrb⟩, hr⟩, hfirst⟩ :=
    (isCompact_Icc.inter_right hc).exists_isLeast ⟨b, ⟨hk.1, le_rfl⟩, hb⟩
  change w l = 0 at hl
  change w r = 0 at hr
  have hleft : l < x := lt_of_le_of_ne hlx fun e => hx.ne' (e ▸ hl)
  have hright : x < r := lt_of_le_of_ne hxr fun e => hx.ne' (e.symm ▸ hr)
  refine ⟨l, r, ⟨hleft, hright⟩, hl, hr, ?_⟩
  rintro z ⟨hlz, hzr⟩
  apply lt_of_le_of_ne (hnn z)
  intro he
  rcases le_total z x with hzx | hxz
  · exact hlz.not_ge (hlast ⟨⟨hal.trans hlz.le, hzx⟩, he.symm⟩)
  · exact hzr.not_ge (hfirst ⟨⟨hxz, hzr.le.trans hrb⟩, he.symm⟩)

/-- Every positive component contains a pole. Otherwise its endpoints
are two zeros of the same gap, forcing the entire component to vanish. -/
private lemma component_pole (a : Atoms N f) (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hpole : ∀ u : ℝ, ¬RegularAt a n u → 0 < w u)
    (hconv : ∀ u v, Gap a n u v → Convex ℝ {z ∈ Ioo u v | w z = 0})
    (hx : 0 < w x) (hxlr : x ∈ Ioo l r) (hl : w l = 0) (hr : w r = 0) :
    ∃ u ∈ Ioo l r, ¬RegularAt a n u := by
  by_contra! h
  obtain ⟨p, q, hg, hpx, hxq⟩ := exists_gap a hn hN (h x hxlr)
  have hlreg : RegularAt a n l := by
    by_contra hs
    exact (hpole l hs).ne' hl
  have hrreg : RegularAt a n r := by
    by_contra hs
    exact (hpole r hs).ne' hr
  have hpl : p < l := by
    rcases lt_trichotomy p l with hp | hp | hp
    · exact hp
    · exact (hg.2.1 (hp.symm ▸ hlreg)).elim
    · exact (hg.2.1 (h p ⟨hp, hpx.trans hxlr.2⟩)).elim
  have hrq : r < q := by
    rcases lt_trichotomy r q with hq | hq | hq
    · exact hq
    · exact (hg.2.2.1 (hq ▸ hrreg)).elim
    · exact (hg.2.2.1 (h q ⟨hxlr.1.trans hxq, hq⟩)).elim
  have hle : l ∈ {z ∈ Ioo p q | w z = 0} := ⟨⟨hpl, hxlr.1.trans hxq⟩, hl⟩
  have hre : r ∈ {z ∈ Ioo p q | w z = 0} := ⟨⟨hpx.trans hxlr.2, hrq⟩, hr⟩
  exact hx.ne' ((hconv p q hg).ordConnected.out hle hre ⟨hxlr.1.le, hxlr.2.le⟩).2

/-- Every point of positive height is in an arc. Uniqueness of all three
parameters follows from `Arc.unique`. -/
theorem exists_arc (a : Atoms N f) (hn : 1 ≤ n) (hN : 1 ≤ N) {w : ℝ → ℝ}
    (hw : Continuous w) (hwper : Function.Periodic w (period n)) (hnn : ∀ x, 0 ≤ w x)
    (hpole : ∀ u : ℝ, ¬RegularAt a n u → 0 < w u)
    (hzero : ∀ u v, Gap a n u v → ∃ x ∈ Ioo u v, w x = 0)
    (hconv : ∀ u v, Gap a n u v → Convex ℝ {x ∈ Ioo u v | w x = 0})
    {x : ℝ} (hx : 0 < w x) :
    ∃ l u r, Arc a n w l u r ∧ x ∈ Ioo l r := by
  have hz : ∃ t, w t = 0 := by
    by_cases hs : RegularAt a n x
    · obtain ⟨p, q, hg, -⟩ := exists_gap a hn hN hs
      obtain ⟨t, -, ht⟩ := hzero _ _ hg
      exact ⟨t, ht⟩
    · obtain ⟨p, hg⟩ := exists_gap_ending_at a hn hs
      obtain ⟨t, -, ht⟩ := hzero _ _ hg
      exact ⟨t, ht⟩
  obtain ⟨l, r, hxlr, hl, hr, hpos⟩ := positive_component hn hw hwper hnn hz hx
  obtain ⟨u, hu, hp⟩ := component_pole a hn hN hpole hconv hx hxlr hl hr
  refine ⟨l, u, r, ⟨hu.1, hu.2, hp, hl, hr, hpos, ?_⟩, hxlr⟩
  rintro v ⟨hlv, hvr⟩ hv
  rcases lt_trichotomy v u with h | h | h
  · obtain ⟨z, hz', he⟩ := exists_zero_between_poles a hn hzero hv hp h
    exact ((hpos z ⟨hlv.trans_lt hz'.1, hz'.2.trans hu.2⟩).ne' he).elim
  · exact h
  · obtain ⟨z, hz', he⟩ := exists_zero_between_poles a hn hzero hp hv h
    exact ((hpos z ⟨hu.1.trans hz'.1, hz'.2.trans_le hvr⟩).ne' he).elim

/-- Applied to a pole itself, the covering theorem identifies the pole
of the resulting arc. The two endpoints are unique by Arc.unique_pole. -/
theorem exists_arc_at_pole (a : Atoms N f) (hn : 1 ≤ n) (hN : 1 ≤ N) {w : ℝ → ℝ}
    (hw : Continuous w) (hwper : Function.Periodic w (period n)) (hnn : ∀ x, 0 ≤ w x)
    (hpole : ∀ u : ℝ, ¬RegularAt a n u → 0 < w u)
    (hzero : ∀ u v, Gap a n u v → ∃ x ∈ Ioo u v, w x = 0)
    (hconv : ∀ u v, Gap a n u v → Convex ℝ {x ∈ Ioo u v | w x = 0})
    (hu : ¬RegularAt a n u) : ∃ l r, Arc a n w l u r := by
  obtain ⟨l, v, r, h, hmem⟩ := exists_arc a hn hN hw hwper hnn hpole hzero hconv (hpole u hu)
  have heq := h.only u ⟨hmem.1.le, hmem.2.le⟩ hu
  exact ⟨l, r, heq.symm ▸ h⟩

lemma Arc.length_le_period (h : Arc a n w l u r) (hn : 1 ≤ n)
    (hwper : Function.Periodic w (period n)) : r - l ≤ period n := by
  by_contra! hlt
  have hm : l + period n ∈ Ioo l r := ⟨lt_add_of_pos_right _ (period_pos hn), by linarith⟩
  exact (h.positive _ hm).ne' ((hwper l).trans h.zeroLeft)

end Krzyz.Phase
