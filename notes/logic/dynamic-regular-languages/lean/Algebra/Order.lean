module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Computability.Language
public import Mathlib.Order.UpperLower.Basic

/-!
# Ordered recognition and deletion with protected factors

We use the upward-acceptance convention. Division means a monotone
homomorphic image of a submonoid with the induced order. All the arguments
in this file work without postulating monotonicity of multiplication.
-/

@[expose] public section

namespace UnaryDyn

variable {α β M N : Type}

def letterProd [Monoid M] (f : α → M) (w : List α) : M := (w.map f).prod

theorem letterProd_append [Monoid M] (f : α → M) (u v : List α) :
    letterProd f (u ++ v) = letterProd f u * letterProd f v := by
  simp [letterProd]

theorem letterProd_map [Monoid M] [Monoid N] (h : M →* N) (f : α → M) (w : List α) :
    h (letterProd f w) = letterProd (h ∘ f) w := by
  simp [letterProd, map_list_prod]

/-- Recognition by the inverse image of an upset. -/
def Recognizes (M : Type) [Monoid M] [PartialOrder M] (L : Language α) : Prop :=
  ∃ (f : α → M) (U : Set M), IsUpperSet U ∧ ∀ w, w ∈ L ↔ letterProd f w ∈ U

/-- The smaller monoid is given first. -/
def OrderDivides (N M : Type) [Monoid N] [Monoid M] [PartialOrder N] [PartialOrder M] : Prop :=
  ∃ (S : Submonoid M) (q : S →* N), Function.Surjective q ∧ Monotone q

section

variable [Monoid M] [Monoid N] [PartialOrder M] [PartialOrder N]

/-- Lift each letter, then take the upward closure in the ambient monoid. -/
theorem OrderDivides.recognizes {L : Language α} (h : OrderDivides N M)
    (hL : Recognizes N L) : Recognizes M L := by
  obtain ⟨S, q, hs, hm⟩ := h
  obtain ⟨f, U, hU, hf⟩ := hL
  let p := Function.surjInv hs ∘ f
  let V : Set M := {m | ∃ y : S, q y ∈ U ∧ S.subtype y ≤ m}
  refine ⟨S.subtype ∘ p, V, ?_, ?_⟩
  · rintro a b hab ⟨y, hy, hya⟩
    exact ⟨y, hy, hya.trans hab⟩
  · intro w
    have hp : q ∘ p = f := funext (fun a => Function.surjInv_eq hs (f a))
    rw [hf, ← letterProd_map S.subtype, ← hp, ← letterProd_map q]
    constructor
    · exact fun hw => ⟨_, hw, le_rfl⟩
    · rintro ⟨y, hy, hyw⟩
      exact hU (hm (show y ≤ letterProd p w from hyw)) hy

end

/-- Tags identify factors. Distinct occurrences can be assigned different
tags. Assigning the same tag permits simultaneous deletion of a whole block. -/
def selectTags (w : List (ℕ × α)) (keep : ℕ → Bool) : List (ℕ × α) :=
  w.filter (fun p => keep p.1)

def mapTagged (f : α → β) (w : List (ℕ × α)) : List (ℕ × β) :=
  w.map (fun p => (p.1, f p.2))

theorem selectTags_mapTagged (f : α → β) (w : List (ℕ × α)) (keep : ℕ → Bool) :
    selectTags (mapTagged f w) keep = mapTagged f (selectTags w keep) := by
  unfold selectTags mapTagged
  rw [List.filter_map]
  rfl

def taggedProd [Monoid M] (w : List (ℕ × M)) : M := (w.map Prod.snd).prod

theorem taggedProd_map [Monoid M] [Monoid N] (f : M →* N) (w : List (ℕ × M)) :
    taggedProd (mapTagged f w) = f (taggedProd w) := by
  simp only [taggedProd, mapTagged, map_list_prod, List.map_map]
  rfl

/-- Uniform bounded protection for all tagged sequences in the monoid. -/
def Protectable (M : Type) [Monoid M] [PartialOrder M] : Prop :=
  ∃ k : ℕ, ∀ w : List (ℕ × M), ∃ S : Finset ℕ, S.card ≤ k ∧
    ∀ keep : ℕ → Bool, (∀ j ∈ S, keep j = true) →
      taggedProd w ≤ taggedProd (selectTags w keep)

/-- Union bound for finitely many protection requirements. -/
theorem protect_union {ι : Type} [Fintype ι] (b : ι → ℕ)
    (P : ι → (ℕ → Bool) → Prop)
    (h : ∀ i, ∃ S : Finset ℕ, S.card ≤ b i ∧
      ∀ keep : ℕ → Bool, (∀ j ∈ S, keep j = true) → P i keep) :
    ∃ S : Finset ℕ, S.card ≤ ∑ i, b i ∧
      ∀ keep : ℕ → Bool, (∀ j ∈ S, keep j = true) → ∀ i, P i keep := by
  obtain ⟨S, hS⟩ := Classical.axiomOfChoice h
  refine ⟨Finset.univ.biUnion S,
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => (hS i).1), ?_⟩
  intro keep hkeep i
  exact (hS i).2 keep fun j hj =>
    hkeep j (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hj⟩)

section

variable [Monoid M] [Monoid N] [PartialOrder M] [PartialOrder N]

/-- Restriction to a submonoid. -/
theorem Protectable.submonoid (h : Protectable M) (S : Submonoid M) : Protectable S := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, fun w => ?_⟩
  obtain ⟨T, ht, hT⟩ := hk (mapTagged S.subtype w)
  refine ⟨T, ht, fun keep hkeep => ?_⟩
  have hv := hT keep hkeep
  rw [selectTags_mapTagged, taggedProd_map, taggedProd_map] at hv
  exact hv

/-- Passage to a monotone homomorphic image by lifting the input entries. -/
theorem Protectable.quotient (h : Protectable M) (q : M →* N)
    (hs : Function.Surjective q) (hm : Monotone q) : Protectable N := by
  let lift := Function.surjInv hs
  have project (w : List (ℕ × N)) : q (taggedProd (mapTagged lift w)) = taggedProd w := by
    rw [← taggedProd_map]
    simp [mapTagged, Function.comp_def, lift, Function.surjInv_eq]
  obtain ⟨k, hk⟩ := h
  refine ⟨k, fun w => ?_⟩
  obtain ⟨S, hs', hS⟩ := hk (mapTagged lift w)
  refine ⟨S, hs', fun keep hkeep => ?_⟩
  have hv := hm (hS keep hkeep)
  rwa [selectTags_mapTagged, project, project] at hv

theorem Protectable.divisor (h : Protectable M) (d : OrderDivides N M) :
    Protectable N := by
  obtain ⟨S, q, hs, hm⟩ := d
  exact (h.submonoid S).quotient q hs hm

end

/-- Closure under finite direct products. -/
theorem Protectable.pi {ι : Type} [Finite ι] {F : ι → Type}
    [∀ i, Monoid (F i)] [∀ i, PartialOrder (F i)]
    (h : ∀ i, Protectable (F i)) : Protectable (∀ i, F i) := by
  let := Fintype.ofFinite ι
  unfold Protectable at h
  obtain ⟨k, hk⟩ := Classical.axiomOfChoice h
  refine ⟨∑ i, k i, fun w => ?_⟩
  apply protect_union k (fun i keep => (taggedProd w) i ≤ (taggedProd (selectTags w keep)) i)
  intro i
  obtain ⟨S, hs, hS⟩ := hk i (mapTagged (Pi.evalMonoidHom F i) w)
  refine ⟨S, hs, fun keep hkeep => ?_⟩
  have hv := hS keep hkeep
  rw [selectTags_mapTagged, taggedProd_map, taggedProd_map] at hv
  exact hv

/-- Syntactic order with upward acceptance, quantified over **all** pairs
of contexts. The map from words must be onto. -/
def SyntacticMap [Monoid M] [PartialOrder M] (f : α → M) (L : Language α) : Prop :=
  Function.Surjective (letterProd f) ∧
    ∀ u v : List α, letterProd f u ≤ letterProd f v ↔
      ∀ l r : List α, l ++ u ++ r ∈ L → l ++ v ++ r ∈ L

theorem SyntacticMap.recognizes [Monoid M] [PartialOrder M] {f : α → M} {L : Language α}
    (h : SyntacticMap f L) : Recognizes M L := by
  let U : Set M := {m | ∃ w ∈ L, letterProd f w ≤ m}
  refine ⟨f, U, ?_, fun w => ⟨fun hw => ⟨w, hw, le_rfl⟩, ?_⟩⟩
  · rintro x y hxy ⟨w, hw, hle⟩
    exact ⟨w, hw, hle.trans hxy⟩
  · rintro ⟨v, hv, hle⟩
    simpa using ((h.2 v w).mp hle [] [] (by simpa using hv))

end UnaryDyn
