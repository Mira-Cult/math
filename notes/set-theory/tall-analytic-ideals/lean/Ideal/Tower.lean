module

public import Ideal.Basic

/-! # A tower for a tall parametrized Ramsey ideal

A sparse witness for a set bounds its Baire-space parameters by finite subsets
of the set. This lets us pass from all finite subsets to the whole set.
To find the tower, we keep a finite node if it admits such an infinite extension
obeying every prescribed sequence of ultrafilter constraints on pairs.
A diagonal argument shows that a kept node has many kept successors.
-/

@[expose] public section

open Set Filter Topology

namespace TallIdeal

namespace TowerProof

variable {I : Set (Set ℕ)} {U : Ultrafilter ℕ} {p : Param I}

private lemma tail_mem (hI : Law I) (hu : ∀ s ∈ I, s ∉ U) (k : ℕ) :
    ∀ᶠ i in (U : Filter ℕ), k < i := by
  have ht : ∀ᶠ i in (U : Filter ℕ), i ∉ Iic k :=
    Ultrafilter.compl_mem_iff_notMem.mpr (hu _ (hI.finite (finite_Iic k)))
  exact ht.mono fun _ hi => lt_of_not_ge hi

private lemma build_chain (P : ℕ → ℕ → Prop) (h : ∀ i, ∃ j, i < j ∧ P i j) :
    ∃ b : ℕ → ℕ, StrictMono b ∧ ∀ i, P (b i) (b (i + 1)) := by
  choose step hs using h
  let b : ℕ → ℕ := Nat.rec 0 (fun _ k => step k)
  exact ⟨b, strictMono_nat_of_lt_succ fun i => (hs (b i)).1, fun i => (hs (b i)).2⟩

/-- Every subset of size more than `j` gives a uniform bound on the `j`-th digit. -/
private def Fits (p : Param I) (X : Set ℕ) : Prop :=
  ∃ y, X ⊆ decode (p.f y) ∧
    ∀ t : Finset ℕ, (↑t : Set ℕ) ⊆ X → ∀ j < t.card, y j ≤ t.sup id

private lemma Fits.mono {X Y : Set ℕ} (h : Fits p X) (hY : Y ⊆ X) : Fits p Y := by
  obtain ⟨y, hy, hbound⟩ := h
  exact ⟨y, hY.trans hy, fun t ht => hbound t (ht.trans hY)⟩

/-- Thin an infinite small set until each term dominates the corresponding digit. -/
private lemma thin (p : Param I) (ht : Tall I) {S : Set ℕ} (hS : S.Infinite) :
    ∃ X : Set ℕ, X ⊆ S ∧ X.Infinite ∧ Fits p X := by
  obtain ⟨T, hTS, hT, hsmall⟩ := ht S hS
  obtain ⟨y, hy⟩ := p.onto T hsmall
  obtain ⟨b, hb, hstep⟩ := build_chain
      (fun k m => m ∈ T ∧ (Finset.range (k + 1)).sup y ≤ m) (by
    intro k
    obtain ⟨m, hm, hkm⟩ := hT.exists_gt (max k ((Finset.range (k + 1)).sup y))
    exact ⟨m, (le_max_left _ _).trans_lt hkm, hm, (le_max_right _ _).trans hkm.le⟩)
  let X := Set.range (fun i => b (i + 1))
  have hXT : X ⊆ T := by
    rintro _ ⟨i, rfl⟩
    exact (hstep i).1
  refine ⟨X, hXT.trans hTS, infinite_range_of_injective ?_, y, hy.symm ▸ hXT, ?_⟩
  · intro i j he
    exact Nat.succ.inj (hb.injective he)
  intro t htX j hj
  by_contra h
  have hsub : t ⊆ (Finset.range j).image (fun i => b (i + 1)) := by
    intro m hm
    obtain ⟨i, rfl⟩ := htX hm
    refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr ?_, rfl⟩
    by_contra! hji
    have hjb : j ∈ Finset.range (b i + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hji.trans (hb.id_le i)))
    exact h (((Finset.le_sup (f := y) hjb).trans (hstep i).2).trans
      (Finset.le_sup (f := id) hm))
  exact hj.not_ge (by
    simpa using (Finset.card_le_card hsub).trans Finset.card_image_le)

/-- Take an ultrafilter limit of the witnesses for the finite initial pieces.
The bounds for a fixed digit apply on a tail, so that digit is eventually constant. -/
private lemma small_of_finite_fits (hI : Law I) (hu : ∀ s ∈ I, s ∉ U)
    {X : Set ℕ} (hX : X.Infinite) (hfit : ∀ s : Finset ℕ, ↑s ⊆ X → Fits p ↑s) : X ∈ I := by
  classical
  let S := fun i => (Finset.range i).filter (· ∈ X)
  have hS : ∀ i, Fits p ↑(S i) :=
    fun i => hfit _ (fun _ hm => (Finset.mem_filter.mp hm).2)
  unfold Fits at hS
  choose y hcover hbound using hS
  have hdigit : ∀ j, ∃ b, ∀ᶠ i in (U : Filter ℕ), y i j = b := by
    intro j
    obtain ⟨t, ht, hc⟩ := hX.exists_subset_card_eq (j + 1)
    have he : ∀ᶠ i in (U : Filter ℕ), ∃ b : Fin (t.sup id + 1), y i j = b.val := by
      refine (tail_mem hI hu (t.sup id)).mono fun i hi => ?_
      have hsub : (↑t : Set ℕ) ⊆ ↑(S i) := by
        intro m hm
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          ((Finset.le_sup (f := id) hm).trans_lt hi), ht hm⟩
      exact ⟨⟨y i j, Nat.lt_succ_of_le (hbound i t hsub j (hc ▸ Nat.lt_succ_self j))⟩, rfl⟩
    obtain ⟨b, hb⟩ := Ultrafilter.eventually_exists_iff.mp he
    exact ⟨b.val, hb⟩
  choose w hw using hdigit
  have hy : Tendsto y (U : Filter ℕ) (𝓝 w) :=
    tendsto_pi_nhds.mpr fun j => tendsto_nhds_of_eventually_eq (hw j)
  refine hI.lower ?_ (p.small w)
  intro m hm
  have hc := tendsto_pi_nhds.mp ((p.cont.tendsto w).comp hy) m
  rw [nhds_discrete Bool, tendsto_pure] at hc
  obtain ⟨i, hi, hmi⟩ := (hc.and (tail_mem hI hu m)).exists
  change p.f (y i) m = p.f w m at hi
  change p.f w m = true
  rw [← hi]
  exact hcover i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmi, hm⟩)

private def Follows (g : ℕ → Set ℕ) (X : Set ℕ) : Prop :=
  ∀ i ∈ X, ∀ j ∈ X, i < j → j ∈ g i

/-- A kept node has an infinite extension for each sequence of large sets. -/
private def Possible (p : Param I) (U : Ultrafilter ℕ) (s : Finset ℕ) : Prop :=
  ∀ g : ℕ → Set ℕ, (∀ i, g i ∈ U) →
    ∃ X : Set ℕ, X.Infinite ∧ Follows g X ∧ Fits p (↑s ∪ X)

private lemma Possible.fits {s : Finset ℕ} (hs : Possible p U s) : Fits p ↑s := by
  obtain ⟨X, _, _, hf⟩ := hs (fun _ => univ) (fun _ => univ_mem)
  exact hf.mono subset_union_left

private lemma possible_empty (hI : Law I) (ht : Tall I) (p : Param I)
    (hu : ∀ s ∈ I, s ∉ U) : Possible p U ∅ := by
  intro g hg
  obtain ⟨b, hb, hstep⟩ := build_chain
      (fun k m => ∀ i ∈ Finset.range (k + 1), m ∈ g i) (by
    intro k
    have he : ∀ᶠ m in (U : Filter ℕ), ∀ i ∈ Finset.range (k + 1), m ∈ g i :=
      (eventually_all_finset _).mpr fun i _ => hg i
    exact ((tail_mem hI hu k).and he).exists)
  have hfol : Follows g (Set.range b) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    cases j with
    | zero => exact False.elim ((not_lt_of_ge (hb.monotone (Nat.zero_le i))) hij)
    | succ j =>
      exact hstep j _ (Finset.mem_range.mpr
        (Nat.lt_succ_of_le (hb.monotone (Nat.le_of_lt_succ (hb.lt_iff_lt.mp hij)))))
  obtain ⟨X, hXb, hX, hfit⟩ := thin p ht (infinite_range_of_injective hb.injective)
  exact ⟨X, hX, fun i hi j hj => hfol i (hXb hi) j (hXb hj), by simpa using hfit⟩

/-- If many successors fail, choose a prohibiting sequence for each. Intersect
these constraints diagonally and require every point after the first to fail.
The tail after any such point contradicts its own prohibition. -/
private lemma Possible.successors {s : Finset ℕ} (hs : Possible p U s) :
    ∀ᶠ m in (U : Filter ℕ), Possible p U (insert m s) := by
  classical
  by_contra hn
  have hbad : ∀ᶠ m in (U : Filter ℕ), ¬ Possible p U (insert m s) :=
    Ultrafilter.compl_mem_iff_notMem.mpr hn
  have hprohibit : ∀ m, ∃ g : ℕ → Set ℕ, (∀ i, g i ∈ U) ∧
      (¬ Possible p U (insert m s) →
        ¬ ∃ X : Set ℕ, X.Infinite ∧ Follows g X ∧ Fits p (↑(insert m s : Finset ℕ) ∪ X)) := by
    intro m
    by_cases hm : Possible p U (insert m s)
    · exact ⟨fun _ => univ, fun _ => univ_mem, fun h => False.elim (h hm)⟩
    unfold Possible at hm
    obtain ⟨g, hg⟩ := not_forall.mp hm
    obtain ⟨ha, hb⟩ := not_imp.mp hg
    exact ⟨g, ha, fun _ => hb⟩
  choose g hg hfail using hprohibit
  let d := fun i => {q | ¬ Possible p U (insert q s) ∧
    ∀ m ∈ Finset.range (i + 1), q ∈ g m i}
  have hd : ∀ i, d i ∈ U := by
    intro i
    exact hbad.and ((eventually_all_finset _).mpr fun m _ => hg m i)
  obtain ⟨X, hX, hfol, hfit⟩ := hs d hd
  obtain ⟨i, hi⟩ := hX.nonempty
  obtain ⟨m, hm, him⟩ := hX.exists_gt i
  refine hfail m (hfol i hi m hm him).1
    ⟨X \ Iic m, hX.sdiff (finite_Iic m), ?_, hfit.mono ?_⟩
  · intro a ha b hb hab
    have hma : m < a := lt_of_not_ge ha.2
    exact (hfol a ha.1 b hb.1 hab).2 m (Finset.mem_range.mpr (Nat.lt_succ_of_le hma.le))
  · rintro q (hq | hq)
    · rcases Finset.mem_insert.mp hq with rfl | hq
      · exact Or.inr hm
      · exact Or.inl hq
    · exact Or.inr hq.1

/-- At level `i` meet all the successor requirements for nodes supported on
`{0, …, i}`. There are only finitely many such nodes. -/
private def levels (p : Param I) (U : Ultrafilter ℕ) (R : Set ℕ) (i : ℕ) : Set ℕ :=
  {q | q ∈ R ∧ i ≤ q ∧ ∀ s ∈ (Finset.range (i + 1)).powerset,
    Possible p U s → Possible p U (insert q s)}

private lemma levels_large (hI : Law I) (hu : ∀ s ∈ I, s ∉ U) (p : Param I)
    {R : Set ℕ} (hR : R ∈ U) (i : ℕ) : levels p U R i ∈ U := by
  have hr : ∀ᶠ q in (U : Filter ℕ), q ∈ R := hR
  refine hr.and (((tail_mem hI hu i).mono fun _ h => h.le).and ?_)
  refine (eventually_all_finset _).mpr fun s _ => ?_
  by_cases hs : Possible p U s
  · exact hs.successors.mono fun _ h _ => h
  exact Eventually.of_forall fun _ h => False.elim (hs h)

private lemma small_prefix (hI : Law I) {B : ℕ → Set ℕ} (hB : ∀ i, B i ∈ I) (m : ℕ) :
    {j | ∃ l ≤ m, j ∈ B l} ∈ I := by
  induction m with
  | zero =>
    refine hI.lower ?_ (hB 0)
    rintro j ⟨l, hl, hj⟩
    exact Nat.eq_zero_of_le_zero hl ▸ hj
  | succ m ih =>
    refine hI.lower ?_ (hI.union ih (hB (m + 1)))
    rintro j ⟨l, hl, hj⟩
    rcases hl.eq_or_lt with rfl | hl
    · exact Or.inr hj
    · exact Or.inl ⟨l, Nat.le_of_lt_succ hl, hj⟩

/-- Color increasing pairs by whether the later point belongs to a piece
with index above the earlier point. A negative homogeneous set has a tail
covered by finitely many pieces. -/
private lemma homogeneous (hI : Law I) (hr : Ramsey I)
    {B : ℕ → Set ℕ} (hB : ∀ i, B i ∈ I) (hpos : (⋃ i, B i) ∉ I) :
    ∃ X : Set ℕ, X ⊆ ⋃ i, B i ∧ X ∉ I ∧
      ∀ i ∈ X, ∀ j ∈ X, i < j → ∃ l, i < l ∧ j ∈ B l := by
  classical
  obtain ⟨X, hsub, hX, b, hcol⟩ :=
    hr _ hpos (fun i j => decide (∃ l, i < l ∧ j ∈ B l))
  cases b with
  | true =>
    exact ⟨X, hsub, hX, fun i hi j hj hij => of_decide_eq_true (hcol i hi j hj hij)⟩
  | false =>
    have hinf : X.Infinite := fun h => hX (hI.finite h)
    obtain ⟨i, hi⟩ := hinf.nonempty
    refine False.elim (hX (hI.lower ?_ (hI.union (hI.finite (finite_Iic i))
      (small_prefix hI hB i))))
    intro j hj
    rcases le_or_gt j i with hji | hij
    · exact Or.inl hji
    obtain ⟨l, hl⟩ := mem_iUnion.mp (hsub hj)
    refine Or.inr ⟨l, le_of_not_gt ?_, hl⟩
    intro hil
    have hc := hcol i hi j hj hij
    simp [show ∃ l, i < l ∧ j ∈ B l from ⟨l, hil, hl⟩] at hc

/-- On a positive homogeneous set, successive maxima really do extend kept
nodes. Thus each finite subset has a sparse witness. -/
private lemma levels_small (hI : Law I) (ht : Tall I) (hr : Ramsey I)
    (hu : ∀ s ∈ I, s ∉ U) {R : Set ℕ} (B : ℕ → Set ℕ)
    (hsub : ∀ i, B i ⊆ levels p U R i) (hB : ∀ i, B i ∈ I) : (⋃ i, B i) ∈ I := by
  by_contra hpos
  obtain ⟨X, hXsub, hX, hcol⟩ := homogeneous hI hr hB hpos
  have hinf : X.Infinite := fun h => hX (hI.finite h)
  refine hX (small_of_finite_fits (p := p) hI hu hinf ?_)
  intro s hs
  apply Possible.fits (U := U)
  induction s using Finset.induction_on_max with
  | empty => exact possible_empty hI ht p hu
  | insert a s ha ih =>
    have hsmall : (↑s : Set ℕ) ⊆ X := fun _ h => hs (Finset.mem_insert_of_mem h)
    have haX : a ∈ X := hs (Finset.mem_insert_self _ _)
    have hindex : ∃ l, a ∈ B l ∧ ∀ i ∈ s, i ≤ l := by
      by_cases hn : s.Nonempty
      · have hm := s.max'_mem hn
        obtain ⟨l, hl, hal⟩ := hcol _ (hsmall hm) a haX (ha _ hm)
        exact ⟨l, hal, fun i hi => (s.le_max' i hi).trans hl.le⟩
      obtain ⟨l, hal⟩ := mem_iUnion.mp (hXsub haX)
      exact ⟨l, hal, fun i hi => False.elim (hn ⟨i, hi⟩)⟩
    obtain ⟨l, hal, hl⟩ := hindex
    exact (hsub l hal).2.2 s (Finset.mem_powerset.mpr fun i hi =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hl i hi))) (ih hsmall)

end TowerProof

open TowerProof in
/-- Every large set for an ultrafilter disjoint from a tall parametrized
Ramsey ideal contains a tower for that ultrafilter. -/
theorem tower_exists {I : Set (Set ℕ)} (hI : Law I) (ht : Tall I) (hr : Ramsey I)
    (p : Param I) (U : Ultrafilter ℕ) (hu : ∀ s ∈ I, s ∉ U)
    (R : Set ℕ) (hR : R ∈ U) : Nonempty (Tower I R U) :=
  ⟨{ A := levels p U R
     large := levels_large hI hu p hR
     sub := fun _ _ h => h.1
     above := fun _ _ h => h.2.1
     small := levels_small hI ht hr hu }⟩

end TallIdeal
