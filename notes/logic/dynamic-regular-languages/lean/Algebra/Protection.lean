module

public import Algebra.Order
public import Algebra.Static

/-!
# From static ∃∀ formulas to bounded deletion in ordered monoids

We work with both presentations in the ordered-product argument for Conjecture 37.
It suffices to give static formulas on **nonempty** words. An extra protected
tag, if needed, prevents crossing the empty-word boundary.
-/

@[expose] public section

namespace UnaryDyn

variable {α M : Type}

/-- Agreement on all nonempty words allows either convention for the empty word. -/
def StaticLanguage (L : Language α) : Prop :=
  ∃ φ : Static α, ∀ w : List α, w ≠ [] → (φ.Holds w ↔ w ∈ L)

/-- Empty middle factors require no protection. Otherwise one extra tag
ensures the shortened word is still nonempty. -/
theorem protect_language (L : Language α) (φ : Static α)
    (hf : ∀ u : List α, u ≠ [] → (φ.Holds u ↔ u ∈ L))
    (l r : List α) (w : List (ℕ × α)) (h : l ++ w.map Prod.snd ++ r ∈ L) :
    ∃ S : Finset ℕ, S.card ≤ φ.ex + 1 ∧ ∀ keep : ℕ → Bool,
      (∀ i ∈ S, keep i = true) → l ++ (selectTags w keep).map Prod.snd ++ r ∈ L := by
  cases w with
  | nil => exact ⟨∅, Nat.zero_le _, fun _ _ => h⟩
  | cons p w =>
    have h' : φ.Holds (l ++ (p :: w).map Prod.snd ++ r) := (hf _ (by simp)).mpr h
    obtain ⟨S, hs, hS⟩ := φ.protect l r (p :: w) h'
    refine ⟨insert p.1 S, (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hs 1), ?_⟩
    intro keep hk
    have hp := hk p.1 (Finset.mem_insert_self _ _)
    apply (hf _ (by simp [selectTags, hp])).mp
    exact hS keep fun j hj => hk j (Finset.mem_insert_of_mem hj)

variable [Monoid M] [PartialOrder M]

/-- Every principal upset has a static Σ₂[<] inverse image under multiplication. -/
def StaticFibers (M : Type) [Monoid M] [PartialOrder M] : Prop :=
  ∀ m : M, StaticLanguage ({w | m ≤ w.prod} : Language M)

theorem StaticFibers.protectable [Finite M] (h : StaticFibers M) : Protectable M := by
  let := Fintype.ofFinite M
  unfold StaticFibers StaticLanguage at h
  obtain ⟨φ, hφ⟩ := Classical.axiomOfChoice h
  refine ⟨Finset.univ.sup (fun m => (φ m).ex + 1), fun w => ?_⟩
  let m := taggedProd w
  have he : m ≤ ([] ++ w.map Prod.snd ++ []).prod := by
    simp [m, taggedProd]
  obtain ⟨S, hs, hS⟩ := protect_language _ (φ m) (hφ m) [] [] w he
  refine ⟨S, hs.trans (Finset.le_sup (f := fun i => (φ i).ex + 1) (Finset.mem_univ m)), ?_⟩
  intro keep hk
  have hv : m ≤ ([] ++ (selectTags w keep).map Prod.snd ++ []).prod := hS keep hk
  simpa only [List.nil_append, List.append_nil, m, taggedProd] using hv

/-- Spell every monoid element as a word, giving each letter its factor's tag. -/
def spell (rep : M → List α) (w : List (ℕ × M)) : List (ℕ × α) :=
  w.flatMap fun p => (rep p.2).map (fun a => (p.1, a))

omit [Monoid M] [PartialOrder M] in
theorem selectTags_spell (rep : M → List α) (w : List (ℕ × M)) (keep : ℕ → Bool) :
    selectTags (spell rep w) keep = spell rep (selectTags w keep) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    unfold selectTags spell at ih ⊢
    rw [List.flatMap_cons, List.filter_append, ih, List.filter_map]
    cases hp : keep p.1 <;> simp [hp, Function.comp_def]

omit [PartialOrder M] in
theorem spell_prod (f : α → M) (rep : M → List α)
    (hr : ∀ m, letterProd f (rep m) = m) (w : List (ℕ × M)) :
    letterProd f ((spell rep w).map Prod.snd) = taggedProd w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    have he : spell rep (p :: w) = (rep p.2).map (fun a => (p.1, a)) ++ spell rep w := rfl
    rw [he, List.map_append, letterProd_append, ih]
    simp [List.map_map, Function.comp_def, hr, taggedProd]

/-- For each possible product that is not above the original, choose a
separating pair of contexts. Preserving the corresponding contextual word
rules out this new product, regardless of the unprotected tags deleted. -/
theorem SyntacticMap.protectable [Finite M] {f : α → M} {L : Language α}
    (h : SyntacticMap f L) (hL : StaticLanguage L) : Protectable M := by
  let := Fintype.ofFinite M
  obtain ⟨φ, hφ⟩ := hL
  obtain ⟨rep, hr⟩ := h.1.hasRightInverse
  let text (w : List (ℕ × M)) := (spell rep w).map Prod.snd
  have he (w : List (ℕ × M)) : letterProd f (text w) = taggedProd w :=
    spell_prod f rep hr w
  let b := fun _ : M => φ.ex + 1
  refine ⟨∑ i, b i, fun w => ?_⟩
  let P (m : M) (keep : ℕ → Bool) := taggedProd (selectTags w keep) = m → taggedProd w ≤ m
  have hp : ∀ m, ∃ S : Finset ℕ, S.card ≤ b m ∧
      ∀ keep : ℕ → Bool, (∀ j ∈ S, keep j = true) → P m keep := by
    intro m
    by_cases hm : taggedProd w ≤ m
    · exact ⟨∅, Nat.zero_le _, fun _ _ _ => hm⟩
    have hn : ¬ ∀ l r, l ++ text w ++ r ∈ L → l ++ rep m ++ r ∈ L := by
      rw [← h.2, he, hr m]
      exact hm
    obtain ⟨l, hn⟩ := not_forall.mp hn
    obtain ⟨r, hn⟩ := not_forall.mp hn
    obtain ⟨hy, hno⟩ := not_imp.mp hn
    obtain ⟨S, hs, hS⟩ := protect_language L φ hφ l r (spell rep w) hy
    refine ⟨S, hs, fun keep hk heq => ?_⟩
    have hnew := hS keep hk
    rw [selectTags_spell] at hnew
    have hle : letterProd f (text (selectTags w keep)) ≤ letterProd f (rep m) := by
      rw [he, hr m, heq]
    exact False.elim (hno ((h.2 _ _).mp hle l r hnew))
  obtain ⟨S, hs, hS⟩ := protect_union b P hp
  exact ⟨S, hs, fun keep hk => hS keep hk _ rfl⟩

end UnaryDyn
