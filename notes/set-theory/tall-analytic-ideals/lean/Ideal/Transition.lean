module

public import Ideal.State
public import Ideal.Tower
public import Ideal.Cover
public import Ideal.FactA
public import Ideal.FactB

/-! # Advancing the residual invariant

Each ultrafilter disjoint from the ideal and containing the current
reservoir supplies a tower. After choosing a witness digit on a cylinder,
pin its first unrestricted tower letter. All small subsets of this level
are admissible, giving a new reservoir accepted by the ultrafilter.
-/

@[expose] public section

open Set Filter Topology

namespace TallIdeal

variable {I : Set (Set ℕ)} {hI : Law I} {p : Param I}

/-- Fact A applied to the relation between the rows and the witness. -/
theorem Param.starts_baire {X : Type*} [TopologicalSpace X] (p : Param I)
    (n : ℕ) (s : ℕ → ℕ) {g : X → Set ℕ} (hg : ClopenBits g) :
    BaireMeasurableSet {x | p.Starts n s (g x)} :=
  baireMeasurableSet_projection (p.isClosed_starts n s hg)

/-- Choose a digit and a cylinder where the child relation holds
residually, also after pinning any value at the next letter. -/
theorem Param.choose_slices {g : Row hI × Row hI → Set ℕ} (hg : ClopenBits g)
    {n : ℕ} {s : ℕ → ℕ} (h : {z | p.Starts n s (g z)} ∈ residual _) :
    ∃ (j : ℕ) (u v : Row hI) (m r : ℕ), ∀ a : Cell hI,
      {x | p.Starts (n+1) (Function.update s n j) (g (slice u v m r a x))} ∈ residual _ := by
  let E (j : ℕ) := {z | p.Starts (n+1) (Function.update s n j) (g z)}
  have he : ∃ j, ¬ IsMeagre (E j) := by
    by_contra! hm
    apply not_isMeagre_of_mem_residual h
    exact IsMeagre.mono (fun _ hx => mem_iUnion.mpr (Param.starts_extend hx))
      (isMeagre_iUnion hm)
  obtain ⟨j, hj⟩ := he
  obtain ⟨U, ho, hne, hU⟩ := exists_open_of_not_isMeagre
    (p.starts_baire (n+1) (Function.update s n j) hg) hj
  exact ⟨j, slices_residual ho hne hU⟩

namespace State

variable (b : State hI p) {U : Ultrafilter ℕ} (t : Tower I b.R U)

/-- The new row is free before extending the witness prefix. -/
theorem mixed_residual :
    {z | p.Starts b.n b.s (b.out ∪ t.mix b.G z)} ∈ residual _ := by
  apply factB (p.starts_baire b.n b.s
    ((clopenBits_const b.out).union (t.mix_bits b.bits)))
  · intro x z y h hx
    exact Param.starts_mono hx
      (union_subset_union (Subset.refl _) (t.mix_mono b.mono (show (z, y) ≤ (x, y) from ⟨h, le_rfl⟩)))
  · intro y
    change {x | p.Starts b.n b.s (b.out ∪ (b.G x ∪ t.collect y))} ∈ residual _
    simpa only [union_assoc] using
      b.good (t.collect y) (t.collect_small y) (t.collect_sub y)

/-- Offered sets permit every point choice and the ensuing tail update. -/
def Offers (A : Set ℕ) : Prop :=
  ∀ a ∈ A, ∃ c : State hI p, Step b a c ∧ c.R = A ∩ Ioi a

include t in
/-- The first unrestricted level supplies an offer accepted by U.
The invariant at an output a is obtained by pinning the letter F ∪ {a}
while retaining the empty letter in the new state's row map. -/
theorem tower_offers : ∃ A, b.Offers A ∧ A ∈ U := by
  obtain ⟨j, u, v, m, r, h⟩ := Param.choose_slices
    ((clopenBits_const b.out).union (t.mix_bits b.bits)) (b.mixed_residual t)
  refine ⟨t.A r, ?_, t.large r⟩
  intro a ha
  let W := t.mix b.G ∘ slice u v m r ⊥
  have inv : ∀ F ∈ I, F ⊆ t.A r ∩ Ioi a →
      {x | p.Starts (b.n+1) (Function.update b.s b.n j)
        (insert a b.out ∪ W x ∪ F)} ∈ residual _ := by
    intro F hF hf
    let d : Cell hI := ⟨{a} ∪ F, hI.union (hI.finite (finite_singleton _)) hF⟩
    have hd : d.val ⊆ t.A r :=
      union_subset (singleton_subset_iff.mpr ha) (hf.trans inter_subset_left)
    refine mem_of_superset (h d) ?_
    intro x hx
    change p.Starts _ _ (b.out ∪ t.mix b.G (slice u v m r d x)) at hx
    rw [t.mix_slice b.G u v m r d hd x] at hx
    apply Param.starts_mono hx
    rintro i ((hi | hi) | hi)
    · rcases hi with he | hi
      · exact Or.inr (Or.inr (Or.inl he))
      · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr (Or.inr hi))
  let c : State hI p := {
    R := t.A r ∩ Ioi a
    n := b.n + 1
    s := Function.update b.s b.n j
    out := insert a b.out
    G := W
    bits := (t.mix_bits b.bits).comp (slice_continuous _ _ _ _ _)
    mono := (t.mix_mono b.mono).comp (slice_mono _ _ _ _ _)
    good := inv }
  exact ⟨c, ⟨rfl, fun _ hi => Function.update_of_ne hi.ne _ _, rfl⟩, rfl⟩

/-- A finite list of possible reservoirs covers the current one modulo I. -/
theorem transitions (ht : Tall I) (hr : Ramsey I) :
    ∃ F : Set (Set ℕ), F.Finite ∧ b.R \ ⋃₀ F ∈ I ∧
      ∀ A ∈ F, ∀ a ∈ A, ∃ c : State hI p, Step b a c ∧ c.R = A ∩ Ioi a := by
  have hit : ∀ U : Ultrafilter ℕ, (∀ s ∈ I, s ∉ U) → b.R ∈ U →
      ∃ A ∈ {A | b.Offers A}, A ∈ U := by
    intro U hu hR
    obtain ⟨t⟩ := tower_exists hI ht hr p U hu b.R hR
    exact b.tower_offers t
  obtain ⟨F, hsub, hf, hc⟩ := finite_cover hI b.R _ hit
  exact ⟨F, hf, hc, fun _ hA => hsub hA⟩

end State

end TallIdeal
