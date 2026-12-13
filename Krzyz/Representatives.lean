module

public import Krzyz.GraphBoundary

/-!
# One representative per positive component modulo the period

Choose the cut at any zero of
the height. Each node gives exactly one pole in the resulting period.
The corresponding open arcs survive the change of variable by χ and
their integer translates partition the positive set of Im X₀. A zero
may be shared by two adjacent arcs.
-/

open Set
@[expose] public section
noncomputable section
namespace Krzyz.Phase.Graph

variable {N n : ℕ} {f : ℂ → ℂ} {a : Atoms N f} (g : Graph a n)

lemma χ_add_zsmul (x : ℝ) (k : ℤ) :
    g.χ (x + k • period n) = g.χ x + k • period n := by
  have hp : Function.Periodic (fun t => g.χ t - t) (period n) := by
    intro t
    simp only [g.translate, add_sub_add_right_eq_sub]
  have he := hp.zsmul k x
  linarith

lemma χ_symm_add_zsmul (q : ℝ) (k : ℤ) :
    g.χ.symm (q + k • period n) = g.χ.symm q + k • period n := by
  apply g.χ.injective
  rw [g.χ.apply_symm_apply, g.χ_add_zsmul, g.χ.apply_symm_apply]

lemma χ_symm_sub_zsmul (q : ℝ) (k : ℤ) :
    g.χ.symm (q - k • period n) = g.χ.symm q - k • period n := by
  simpa only [neg_smul, sub_eq_add_neg] using g.χ_symm_add_zsmul q (-k)

lemma X₀_add_zsmul (q : ℝ) (k : ℤ) :
    g.X₀ (q + k • period n) = g.X₀ q + ↑(k • period n) := by
  simp only [X₀, g.χ_symm_add_zsmul, graphPoint, g.per.zsmul k _, Complex.ofReal_add]
  ring

lemma X₀_im_periodic : Function.Periodic (fun q => (g.X₀ q).im) (period n) := by
  intro q
  have h := g.X₀_add_zsmul q 1
  simp only [one_smul] at h
  simp [h]

/-- Representatives of the physical arcs, anchored at a zero of the height. -/
structure Reps (g : Graph a n) where
  cut : ℝ
  zero : g.w cut = 0
  l : Fin N → ℝ
  u : Fin N → ℝ
  r : Fin N → ℝ
  arc : ∀ i, Arc a n g.w (l i) (u i) (r i)
  node : ∀ i, a.node i * lift n (u i) = 1
  left : ∀ i, cut ≤ l i
  right : ∀ i, r i ≤ cut + period n

lemma exists_zero : ∃ cut, g.w cut = 0 := by
  by_cases h : 0 < g.w 0
  · obtain ⟨l, u, r, ha, -⟩ := g.cover h
    exact ⟨l, ha.zeroLeft⟩
  · exact ⟨0, le_antisymm (not_lt.mp h) (g.nonneg _)⟩

/-- Neither of the two cuts can lie in the interior of a positive arc.
Thus an arbitrary zero may be used, including an isolated zero. -/
theorem exists_reps_at {cut : ℝ} (hz : g.w cut = 0) : ∃ s : g.Reps, s.cut = cut := by
  have hp (i : Fin N) : ∃ l u r : ℝ, Arc a n g.w l u r ∧ a.node i * lift n u = 1 ∧
      cut ≤ l ∧ r ≤ cut + period n := by
    have hu : ‖(a.node i)⁻¹‖ = 1 := by rw [norm_inv, a.unit, inv_one]
    obtain ⟨u, huc, hlift⟩ := exists_lift_Ico g.hn cut hu
    have he : a.node i * lift n u = 1 := by
      rw [hlift, mul_inv_cancel₀]
      exact norm_ne_zero_iff.mp (by rw [a.unit]; exact one_ne_zero)
    obtain ⟨l, r, ha⟩ := g.arc_at (not_regularAt_iff.mpr ⟨i, he⟩)
    refine ⟨l, u, r, ha, he, ?_, ?_⟩
    · exact le_of_not_gt fun h => (ha.positive _ ⟨h, huc.1.trans_lt ha.right⟩).ne' hz
    · exact le_of_not_gt fun h =>
        (ha.positive _ ⟨ha.left.trans huc.2, h⟩).ne' ((g.per cut).trans hz)
  choose l u r ha he hl hr using hp
  exact ⟨⟨cut, hz, l, u, r, ha, he, hl, hr⟩, rfl⟩

theorem nonempty_reps : Nonempty g.Reps := by
  obtain ⟨_, hz⟩ := g.exists_zero
  obtain ⟨s, -⟩ := g.exists_reps_at hz
  exact ⟨s⟩

namespace Reps

variable {g : Graph a n} (s : g.Reps)

def L (i : Fin N) : ℝ := g.χ (s.l i)

def R (i : Fin N) : ℝ := g.χ (s.r i)

def c : ℝ := g.χ s.cut

def pieces (i : Fin N) : Set ℝ := Ioo (s.L i) (s.R i)

lemma L_lt_R (i : Fin N) : s.L i < s.R i :=
  g.χ.strictMono ((s.arc i).left.trans (s.arc i).right)

lemma c_le_L (i : Fin N) : s.c ≤ s.L i := g.χ.monotone (s.left i)

lemma R_le (i : Fin N) : s.R i ≤ s.c + period n := by
  rw [R, c, ← g.translate]
  exact g.χ.monotone (s.right i)

lemma inside (i : Fin N) : s.pieces i ⊆ Ioc s.c (s.c + period n) :=
  fun _ hx => ⟨(s.c_le_L i).trans_lt hx.1, hx.2.le.trans (s.R_le i)⟩

lemma mem_pieces_iff (i : Fin N) (q : ℝ) :
    q ∈ s.pieces i ↔ g.χ.symm q ∈ Ioo (s.l i) (s.r i) := by
  simp only [pieces, L, R, mem_Ioo, OrderIso.lt_symm_apply, OrderIso.symm_apply_lt]

lemma zero_c : (g.X₀ s.c).im = 0 := by
  rw [g.X₀_im, c, g.χ.symm_apply_apply, s.zero]

lemma zero_L (i : Fin N) : (g.X₀ (s.L i)).im = 0 := by
  rw [g.X₀_im, L, g.χ.symm_apply_apply, (s.arc i).zeroLeft]

lemma zero_R (i : Fin N) : (g.X₀ (s.R i)).im = 0 := by
  rw [g.X₀_im, R, g.χ.symm_apply_apply, (s.arc i).zeroRight]

lemma positive {i : Fin N} {q : ℝ} (hq : q ∈ s.pieces i) : 0 < (g.X₀ q).im := by
  rw [g.X₀_im]
  exact (s.arc i).positive _ ((s.mem_pieces_iff i q).mp hq)

lemma u_mem (i : Fin N) : s.u i ∈ Ico s.cut (s.cut + period n) :=
  ⟨(s.left i).trans (s.arc i).left.le, (s.arc i).right.trans_le (s.right i)⟩

lemma u_injective : Function.Injective s.u := by
  intro i j he
  have hi := s.node i
  rw [he] at hi
  exact a.distinct ((inv_eq_of_mul_eq_one_left hi).symm.trans
    (inv_eq_of_mul_eq_one_left (s.node j)))

theorem pairwise : Pairwise (Function.onFun Disjoint s.pieces) := by
  intro i j hne
  refine disjoint_left.mpr fun {q} hi hj => hne (s.u_injective ?_)
  exact ((s.arc i).unique (s.arc j) ((s.mem_pieces_iff i q).mp hi)
    ((s.mem_pieces_iff j q).mp hj)).2.1

/-- Every physical arc is an integer translate of the arc chosen for
the atom at its pole. No ordering of the atoms is assumed. -/
theorem arc_eq_translate {l u r : ℝ} (ha : Arc a n g.w l u r) :
    ∃ (i : Fin N) (k : ℤ), l = s.l i + k • period n ∧
      u = s.u i + k • period n ∧ r = s.r i + k • period n := by
  obtain ⟨i, hi⟩ := not_regularAt_iff.mp ha.pole
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico (period_pos g.hn) u s.cut
  have he : u = s.u i + k • period n := by
    apply sub_eq_iff_eq_add.mp
    apply lift_injOn_Ico g.hn s.cut hk (s.u_mem i)
    exact (((real_lift_periodic g.hn).zsmul k).sub_eq u).trans
      ((inv_eq_of_mul_eq_one_right hi).symm.trans (inv_eq_of_mul_eq_one_right (s.node i)))
  have hb := (s.arc i).translate g.hn g.per k
  rw [← he] at hb
  obtain ⟨hl, hr⟩ := ha.unique_pole hb
  exact ⟨i, k, hl, he, hr⟩

/-- Membership can be checked on the translated physical interval. -/
theorem mem_translate_iff (i : Fin N) (k : ℤ) (q : ℝ) :
    q - k • period n ∈ s.pieces i ↔
      g.χ.symm q ∈ Ioo (s.l i + k • period n) (s.r i + k • period n) := by
  rw [s.mem_pieces_iff, g.χ_symm_sub_zsmul, mem_Ioo, mem_Ioo,
    lt_sub_iff_add_lt, sub_lt_iff_lt_add]

/-- The intervals on the whole inverse-phase line are exactly the translates
of the chosen pieces. -/
theorem positive_iff (q : ℝ) : 0 < (g.X₀ q).im ↔
    ∃ (i : Fin N) (k : ℤ), q - k • period n ∈ s.pieces i := by
  rw [g.X₀_im]
  constructor
  · intro h
    obtain ⟨l, u, r, ha, hm⟩ := g.cover h
    obtain ⟨i, k, hl, -, hr⟩ := s.arc_eq_translate ha
    exact ⟨i, k, (s.mem_translate_iff i k q).mpr (by rw [← hl, ← hr]; exact hm)⟩
  · rintro ⟨i, k, hm⟩
    exact ((s.arc i).translate g.hn g.per k).positive _ ((s.mem_translate_iff i k q).mp hm)

theorem positive_iff_mul (q : ℝ) : 0 < (g.X₀ q).im ↔
    ∃ (i : Fin N) (k : ℤ), q - k * period n ∈ s.pieces i := by
  simpa only [zsmul_eq_mul] using s.positive_iff q

/-- The period determines the shift and the unique pole determines the node. -/
theorem translate_unique {q : ℝ} {i j : Fin N} {k m : ℤ}
    (hi : q - k • period n ∈ s.pieces i) (hj : q - m • period n ∈ s.pieces j) :
    i = j ∧ k = m := by
  have he := (existsUnique_sub_zsmul_mem_Ioc (period_pos g.hn) q s.c).unique
    (s.inside i hi) (s.inside j hj)
  subst m
  exact ⟨of_not_not fun hne => disjoint_left.mp (s.pairwise hne) hi hj, rfl⟩

theorem positive_iff_existsUnique (q : ℝ) : 0 < (g.X₀ q).im ↔
    ∃! b : Fin N × ℤ, q - b.2 • period n ∈ s.pieces b.1 := by
  rw [s.positive_iff]
  constructor
  · rintro ⟨i, k, h⟩
    refine ⟨(i, k), h, fun b hb => ?_⟩
    exact Prod.ext (s.translate_unique hb h).1 (s.translate_unique hb h).2
  · rintro ⟨⟨i, k⟩, h, -⟩
    exact ⟨i, k, h⟩

theorem pairwise_translates : Pairwise (Function.onFun Disjoint
    (fun b : Fin N × ℤ => Ioo (s.L b.1 + b.2 • period n) (s.R b.1 + b.2 • period n))) := by
  intro b b' hne
  refine disjoint_left.mpr fun {q} hb hb' => ?_
  have hp (i : Fin N) (k : ℤ) :
      q ∈ Ioo (s.L i + k • period n) (s.R i + k • period n) ↔ q - k • period n ∈ s.pieces i := by
    rw [pieces, mem_Ioo, mem_Ioo, lt_sub_iff_add_lt, sub_lt_iff_lt_add]
  obtain ⟨hi, hk⟩ := s.translate_unique ((hp b.1 b.2).mp hb) ((hp b'.1 b'.2).mp hb')
  exact hne (Prod.ext hi hk)

/-- Inside the chosen half-open period, only the unshifted pieces occur. -/
theorem positive_iff_of_mem {q : ℝ} (hq : q ∈ Ioc s.c (s.c + period n)) :
    0 < (g.X₀ q).im ↔ ∃ i, q ∈ s.pieces i := by
  constructor
  · intro h
    obtain ⟨i, k, hi⟩ := (s.positive_iff q).mp h
    have he : k = 0 := (existsUnique_sub_zsmul_mem_Ioc (period_pos g.hn) q s.c).unique
      (s.inside i hi) (by simpa using hq)
    exact ⟨i, by simpa [he] using hi⟩
  · rintro ⟨i, hi⟩
    exact s.positive hi

/-- The remainder in the deficit identity is the zero set of the height. -/
theorem remainder_eq :
    Ioc s.c (s.c + period n) \ ⋃ i, s.pieces i =
      {q ∈ Ioc s.c (s.c + period n) | (g.X₀ q).im = 0} := by
  ext q
  simp only [mem_sdiff, mem_iUnion, mem_ofPred_eq]
  refine and_congr_right fun hq => ?_
  rw [← s.positive_iff_of_mem hq, not_lt, g.X₀_im]
  exact ⟨fun h => le_antisymm h (g.nonneg _), fun h => h.le⟩

/-- All exceptional endpoints in (3), including periodic copies. The two
ranges may overlap when the height has isolated zeros. -/
def endpoints : Set ℝ :=
  range (fun b : Fin N × ℤ => s.L b.1 + b.2 • period n) ∪
  range (fun b : Fin N × ℤ => s.R b.1 + b.2 • period n)

theorem countable_endpoints : s.endpoints.Countable :=
  (countable_range _).union (countable_range _)

theorem mem_endpoints_iff (q : ℝ) : q ∈ s.endpoints ↔
    ∃ l u r, Arc a n g.w l u r ∧ (q = g.χ l ∨ q = g.χ r) := by
  constructor
  · rintro (⟨⟨i, k⟩, rfl⟩ | ⟨⟨i, k⟩, rfl⟩)
    · exact ⟨_, _, _, (s.arc i).translate g.hn g.per k, Or.inl (g.χ_add_zsmul _ _).symm⟩
    · exact ⟨_, _, _, (s.arc i).translate g.hn g.per k, Or.inr (g.χ_add_zsmul _ _).symm⟩
  · rintro ⟨l, u, r, ha, he⟩
    obtain ⟨i, k, hl, -, hr⟩ := s.arc_eq_translate ha
    rw [hl, hr, g.χ_add_zsmul, g.χ_add_zsmul] at he
    rcases he with rfl | rfl
    · exact Or.inl ⟨(i, k), rfl⟩
    · exact Or.inr ⟨(i, k), rfl⟩

lemma zero_of_mem_endpoints {q : ℝ} (hq : q ∈ s.endpoints) : (g.X₀ q).im = 0 := by
  rw [g.X₀_im]
  obtain ⟨l, u, r, ha, rfl | rfl⟩ := (s.mem_endpoints_iff q).mp hq
  · rw [g.χ.symm_apply_apply, ha.zeroLeft]
  · rw [g.χ.symm_apply_apply, ha.zeroRight]

end Reps
end Krzyz.Phase.Graph
