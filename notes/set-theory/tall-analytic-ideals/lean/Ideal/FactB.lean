module

public import Ideal.ResidualSelection
public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.MetricSpace.PiNat

/-!
# Fact B of the analytic obstruction

Comeager sections of a downward relation with the Baire property give a
comeager relation. The first factor is a stream of elements of a discrete
partially ordered set with bottom. Neither factor needs a countable base.
-/

@[expose] public section
noncomputable section
namespace TallIdeal

open Set Filter Topology PiNat

variable {α Y : Type*} [TopologicalSpace α] [DiscreteTopology α] [TopologicalSpace Y]

namespace FactB

/-- Extract a sequence of dense open sets without assuming the ambient
space is Baire. -/
private lemma dense_opens {s : Set Y} (hs : s ∈ residual Y) :
    ∃ G : ℕ → Set Y, (∀ n, IsOpen (G n)) ∧ (∀ n, Dense (G n)) ∧
      ∀ y, (∀ n, y ∈ G n) → y ∈ s := by
  obtain ⟨S, ho, hd, hc, hsub⟩ := mem_residual_iff.mp hs
  rcases S.eq_empty_or_nonempty with h | h
  · subst S
    exact ⟨fun _ => univ, fun _ => isOpen_univ, fun _ => dense_univ,
      fun y _ => hsub (by simp)⟩
  obtain ⟨G, rfl⟩ := hc.exists_eq_range h
  rw [sInter_range] at hsub
  exact ⟨G, fun i => ho _ (mem_range_self i), fun i => hd _ (mem_range_self i),
    fun y hy => hsub (mem_iInter.mpr hy)⟩

private lemma cylinder_nhds {x : ℕ → α} {U : Set (ℕ → α)} (hu : U ∈ 𝓝 x) :
    ∃ m, cylinder x m ⊆ U := by
  obtain ⟨V, hsub, ho, hx⟩ := mem_nhds_iff.mp hu
  obtain ⟨_, ⟨z, m, rfl⟩, hz, hinc⟩ :=
    (isTopologicalBasis_cylinders (fun _ => α)).exists_subset_of_mem_open hx ho
  exact ⟨m, (mem_cylinder_iff_eq.mp hz) ▸ hinc.trans hsub⟩

private lemma rectangle {G : Set ((ℕ → α) × Y)} (ho : IsOpen G) {x : ℕ → α} {y : Y}
    (hp : (x, y) ∈ G) :
    ∃ m V, IsOpen V ∧ y ∈ V ∧ cylinder x m ×ˢ V ⊆ G := by
  obtain ⟨A, hA, B, hB, hsub⟩ := mem_nhds_prod_iff.mp (ho.mem_nhds hp)
  obtain ⟨m, hm⟩ := cylinder_nhds hA
  exact ⟨m, interior B, isOpen_interior, mem_interior_iff_mem_nhds.mpr hB,
    (Set.prod_mono hm interior_subset).trans hsub⟩

private structure Tag (α : Type*) where
  seq : ℕ → α
  len : ℕ

private abbrev Tags (α Y : Type*) [TopologicalSpace Y] :=
  {t : Y → Tag α // ∀ᶠ y in residual Y, ∀ᶠ z in 𝓝 y, t z = t y}

variable [PartialOrder α] [OrderBot α]

/-- The cutoff k is an absolute coordinate. Between the old length and k
the lower stream must take the least value. -/
private def Step (G : Set ((ℕ → α) × Y)) (k : ℕ) (y : Y) (a b : Tag α) : Prop :=
  a.len < b.len ∧ k ≤ b.len ∧ b.seq ∈ cylinder a.seq a.len ∧
    (∀ i, a.len ≤ i → i < k → b.seq i = ⊥) ∧
    ∀ z ∈ cylinder b.seq b.len, (z, y) ∈ G

variable [BaireSpace Y]

/-- Advance all tags, first meeting the padding requirement and then
refining to a rectangle in the prescribed dense open set. -/
private lemma advance {G : Set ((ℕ → α) × Y)} (ho : IsOpen G) (hd : Dense G)
    (k : ℕ) (a : Tags α Y) :
    ∃ b : Tags α Y, ∀ᶠ y in residual Y, Step G k y (a.val y) (b.val y) := by
  let U (b : Tag α) := interior {y | Step G k y (a.val y) b}
  have hu : Dense (⋃ b, U b) := by
    apply dense_iff_inter_open.mpr
    intro W hW hne
    obtain ⟨y, hy, hloc⟩ := (dense_of_mem_residual a.property).inter_open_nonempty W hW hne
    obtain ⟨V, hinc, hv, hyv⟩ := mem_nhds_iff.mp (inter_mem (hW.mem_nhds hy) hloc)
    let t := a.val y
    let x (i : ℕ) := if i < t.len then t.seq i else ⊥
    let m := max (t.len + 1) k
    obtain ⟨⟨z, y'⟩, ⟨hz, hy'⟩, hg⟩ := hd.inter_open_nonempty (cylinder x m ×ˢ V)
      ((isOpen_cylinder _ x m).prod hv) ⟨(x, y), self_mem_cylinder _ _, hyv⟩
    obtain ⟨n, D, hD, hyD, hsub⟩ := rectangle ho hg
    change z ∈ cylinder x m at hz
    refine ⟨y', (hinc hy').1, mem_iUnion.mpr ⟨⟨z, max m n⟩, ?_⟩⟩
    apply mem_interior.mpr
    refine ⟨V ∩ D, ?_, hv.inter hD, hy', hyD⟩
    rintro y'' ⟨hyV, hyD'⟩
    have heq : a.val y'' = t := (hinc hyV).2
    change Step G k y'' (a.val y'') ⟨z, max m n⟩
    rw [heq]
    refine ⟨by dsimp [m]; omega, by dsimp [m]; omega, ?_, ?_, ?_⟩
    · intro i hi
      change z i = _
      rw [hz i (by unfold m; omega), show x i = _ from ite_eq_left hi]
    · intro i hli hik
      change z i = _
      rw [hz i (by unfold m; omega), show x i = _ from ite_eq_right hli.not_gt]
    · intro z' hz'
      exact hsub ⟨cylinder_anti _ (le_max_right m n) hz', hyD'⟩
  let _ : Nonempty (Tag α) := ⟨⟨fun _ => ⊥, 0⟩⟩
  obtain ⟨b, hb⟩ := exists_residual_locallyConstant U (fun _ => isOpen_interior) hu
  exact ⟨⟨b, hb.mono fun _ h => h.2⟩, hb.mono fun y h =>
    show y ∈ {z | Step G k z (a.val z) (b y)} from interior_subset h.1⟩

/-- For a chosen point y all finite histories of cutoffs are available
simultaneously. We store each history in reverse chronological order. -/
private lemma tag_tree (G : ℕ → Set ((ℕ → α) × Y)) (ho : ∀ n, IsOpen (G n))
    (hd : ∀ n, Dense (G n)) (V : Set Y) (hv : IsOpen V) (hne : V.Nonempty)
    (t : Tag α) :
    ∃ y ∈ V, ∃ b : List ℕ → Tag α, b [] = t ∧
      ∀ h k, Step (G h.length) k y (b h) (b (k :: h)) := by
  have hex (n k : ℕ) (a : Tags α Y) :
      ∃ b : Tags α Y, ∀ᶠ y in residual Y, Step (G n) k y (a.val y) (b.val y) :=
    advance (ho n) (hd n) k a
  choose next hnext using hex
  let start : Tags α Y :=
    ⟨fun _ => t, Eventually.of_forall fun _ => Eventually.of_forall fun _ => rfl⟩
  let B : List ℕ → Tags α Y := List.rec start (fun k h b => next h.length k b)
  have hall : ∀ᶠ y in residual Y, ∀ (h : List ℕ) (k : ℕ),
      Step (G h.length) k y ((B h).val y) ((B (k :: h)).val y) :=
    eventually_countable_forall.mpr fun h => eventually_countable_forall.mpr fun k =>
      hnext h.length k (B h)
  obtain ⟨y, hy, hp⟩ := (dense_of_mem_residual hall).inter_open_nonempty V hv hne
  exact ⟨y, hy, fun h => (B h).val y, rfl, hp⟩

/-- Read each coordinate from the first stage at which it is guaranteed
to have stabilized. This is the fusion step for both streams. -/
private lemma fuse {β : Type*} (s : ℕ → ℕ → β) (m : ℕ → ℕ)
    (hinc : ∀ n, m n < m (n + 1)) (hfix : ∀ n, s (n + 1) ∈ cylinder (s n) (m n)) :
    ∀ n, (fun i => s (i + 1) i) ∈ cylinder (s n) (m n) := by
  have hm : StrictMono m := strictMono_nat_of_lt_succ hinc
  have hstable (i n k : ℕ) (hn : n ≤ k) (hi : i < m n) : s k i = s n i := by
    induction k, hn using Nat.le_induction with
    | base => rfl
    | succ k hnk ih => exact (hfix k i (hi.trans_le (hm.monotone hnk))).trans ih
  intro n i hi
  rcases le_total n (i + 1) with h | h
  · exact hstable _ _ _ h hi
  · exact (hstable _ _ _ h ((Nat.lt_succ_self i).trans_le (hm.id_le (i + 1)))).symm

/-- The upper stream together with the history selecting the lower tag. -/
private structure State (b : List ℕ → Tag α) where
  hist : List ℕ
  seq : ℕ → α
  le : (b hist).seq ≤ seq

omit [TopologicalSpace Y] [BaireSpace Y] in
/-- Given the tree of lower tags, the upper stream can meet an arbitrary
sequence of dense open sets. At each stage its next decision is made before
asking the tree to pad the lower stream to the corresponding cutoff. -/
private lemma play {G : ℕ → Set ((ℕ → α) × Y)} {y : Y} (b : List ℕ → Tag α)
    (hb : ∀ h k, Step (G h.length) k y (b h) (b (k :: h)))
    (H : ℕ → Set (ℕ → α)) (ho : ∀ n, IsOpen (H n)) (hd : ∀ n, Dense (H n)) :
    ∃ x z : ℕ → α, z ≤ x ∧ z ∈ cylinder (b []).seq (b []).len ∧
      (∀ n, x ∈ H n) ∧ ∀ n, (z, y) ∈ G n := by
  have hstep (s : State b) :
      ∃ s' : State b, s'.hist.length = s.hist.length + 1 ∧
        (b s.hist).len < (b s'.hist).len ∧
        s'.seq ∈ cylinder s.seq (b s.hist).len ∧
        (b s'.hist).seq ∈ cylinder (b s.hist).seq (b s.hist).len ∧
        cylinder s'.seq (b s'.hist).len ⊆ H s.hist.length ∧
        ∀ z ∈ cylinder (b s'.hist).seq (b s'.hist).len, (z, y) ∈ G s.hist.length := by
    obtain ⟨p, hp, hh⟩ := (hd s.hist.length).inter_open_nonempty
      (cylinder s.seq (b s.hist).len) (isOpen_cylinder _ _ _) ⟨_, self_mem_cylinder _ _⟩
    obtain ⟨m, hm⟩ := cylinder_nhds ((ho _).mem_nhds hh)
    let k := max (b s.hist).len m
    let t := b (k :: s.hist)
    obtain ⟨hinc, hkt, hfix, hbot, hg⟩ := hb s.hist k
    let q (i : ℕ) := if i < k then p i else t.seq i
    have hle : t.seq ≤ q := by
      intro i
      by_cases hi : i < k
      · rw [show q i = p i from ite_eq_left hi]
        by_cases hj : i < (b s.hist).len
        · exact (hfix i hj).le.trans ((s.le i).trans (hp i hj).symm.le)
        · exact (hbot i (le_of_not_gt hj) hi).le.trans bot_le
      · exact (show q i = t.seq i from ite_eq_right hi).symm.le
    refine ⟨⟨k :: s.hist, q, hle⟩, rfl, hinc, ?_, hfix, ?_, hg⟩
    · intro i hi
      exact (show q i = p i from ite_eq_left (hi.trans_le (le_max_left _ _))).trans (hp i hi)
    · intro x hx
      apply hm
      intro i hi
      have hik : i < k := hi.trans_le (le_max_right _ _)
      exact (hx i (hik.trans_le hkt)).trans (show q i = p i from ite_eq_left hik)
  choose next hnext using hstep
  let start : State b := ⟨[], (b []).seq, le_rfl⟩
  let S : ℕ → State b := Nat.rec start (fun _ => next)
  let A (n : ℕ) := (S n).seq
  let B (n : ℕ) := (b (S n).hist).seq
  let m (n : ℕ) := (b (S n).hist).len
  have hlen (n : ℕ) : (S n).hist.length = n := by
    induction n with
    | zero => rfl
    | succ n ih => exact (hnext (S n)).1.trans (congrArg Nat.succ ih)
  have hinc (n : ℕ) : m n < m (n + 1) := (hnext (S n)).2.1
  have ha := fuse A m hinc (fun n => (hnext (S n)).2.2.1)
  have hb' := fuse B m hinc (fun n => (hnext (S n)).2.2.2.1)
  refine ⟨_, _, fun i => (S (i + 1)).le i, hb' 0, ?_, ?_⟩
  · intro n
    exact hlen n ▸ (hnext (S n)).2.2.2.2.1 (ha (n + 1))
  · intro n
    exact hlen n ▸ (hnext (S n)).2.2.2.2.2 _ (hb' (n + 1))

end FactB

open FactB in
/-- Fact B. A downward relation with the Baire property and comeager
sections is comeager in the product. We use global dense open sets
witnessing agreement with an open set U, and prove that U meets every
nonempty open rectangle. -/
theorem factB [PartialOrder α] [OrderBot α] [BaireSpace Y]
    {P : Set ((ℕ → α) × Y)} (hP : BaireMeasurableSet P)
    (hdown : ∀ ⦃x z : ℕ → α⦄ ⦃y : Y⦄, z ≤ x → (x, y) ∈ P → (z, y) ∈ P)
    (hsec : ∀ y : Y, {x | (x, y) ∈ P} ∈ residual (ℕ → α)) :
    P ∈ residual ((ℕ → α) × Y) := by
  obtain ⟨U, ho, he⟩ := hP.residualEq_isOpen
  have hres : {p | p ∈ P ↔ p ∈ U} ∈ residual ((ℕ → α) × Y) := eventuallyEqSet_iff.mp he
  obtain ⟨G, hGo, hGd, hG⟩ := dense_opens hres
  have hu : Dense U := by
    apply dense_iff_inter_open.mpr
    rintro W hW ⟨⟨p, q⟩, hpq⟩
    obtain ⟨m, V, hv, hq, hsub⟩ := rectangle hW hpq
    obtain ⟨y, hy, b, hstart, hb⟩ := tag_tree G hGo hGd V hv ⟨q, hq⟩ ⟨p, m⟩
    obtain ⟨H, hHo, hHd, hH⟩ := dense_opens (hsec y)
    obtain ⟨x, z, hle, hz, hxH, hzy⟩ := play b hb H hHo hHd
    rw [hstart] at hz
    have hx : (x, y) ∈ P := hH x hxH
    have heq : (z, y) ∈ P ↔ (z, y) ∈ U := hG (z, y) hzy
    exact ⟨(z, y), hsub ⟨hz, hy⟩, heq.mp (hdown hle hx)⟩
  exact mem_of_superset (inter_mem hres (residual_of_dense_open ho hu))
    fun _ h => h.1.mpr h.2

end TallIdeal
