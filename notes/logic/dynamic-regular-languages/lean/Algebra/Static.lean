module

public import Regular.Syntax
public import Mathlib.Data.Finset.Card

/-!
# Deleting unprotected labels from static existential-universal words

A static sentence has a fixed finite matrix over letters and strict order,
with existential variables followed by universal variables. Either block
may be empty. The proof of `Static.protect` keeps the labels of existential
witnesses. Every assignment of the remaining universal variables lifts to
one with exactly the same order comparisons and letter tests.
-/

@[expose] public section

namespace UnaryDyn

/-- A static Σ₂[<] sentence. Each unary predicate in the matrix tests
the letter named by its predicate symbol. -/
structure Static (α : Type) where
  ex : ℕ
  univ : ℕ
  matrix : QF α (Fin ex ⊕ Fin univ)

namespace Static

variable {α β : Type} (φ : Static α)

open scoped Classical in
/-- Evaluate a sentence on the ordered positions `Fin n` and letter map `f`. -/
def HoldsAt (n : ℕ) (f : Fin n → α) : Prop :=
  ∃ x : Fin φ.ex → Fin n, ∀ y : Fin φ.univ → Fin n,
    let z := Sum.elim x y
    φ.matrix.eval (fun v a => decide (f (z v) = a)) (fun v w => z v < z w)

/-- Usual static semantics on the positions of a word. -/
def Holds (w : List α) : Prop := φ.HoldsAt w.length w.get

private theorem holdsAt_cast {n m : ℕ} (h : n = m) (f : Fin n → α) :
    φ.HoldsAt n f ↔ φ.HoldsAt m (f ∘ Fin.cast h.symm) := by
  subst m
  rfl

private theorem holds_map (w : List β) (f : β → α) :
    φ.Holds (w.map f) ↔ φ.HoldsAt w.length (f ∘ w.get) := by
  unfold Holds
  rw [φ.holdsAt_cast (List.length_map f)]
  have he : (w.map f).get ∘ Fin.cast (List.length_map f).symm = f ∘ w.get := by
    funext i
    simp
  rw [he]

/-- The shorter word embeds into the longer one, and every retained
position has a preimage even when letter values repeat. -/
private theorem filter_embedding (w : List β) (keep : β → Bool) :
    ∃ e : Fin (w.filter keep).length → Fin w.length,
      (∀ i j, e i < e j ↔ i < j) ∧
      (∀ i, w.get (e i) = (w.filter keep).get i) ∧
      ∀ i, keep (w.get i) = true → ∃ j, e j = i := by
  induction w with
  | nil => exact ⟨id, fun _ _ => Iff.rfl, fun _ => rfl, fun i _ => ⟨i, rfl⟩⟩
  | cons a w ih =>
    obtain ⟨e, ho, hl, hc⟩ := ih
    cases ha : keep a with
    | false =>
      have he : (a :: w).filter keep = w.filter keep := by simp [ha]
      rw [he]
      simp only [List.length_cons]
      refine ⟨fun i => (e i).succ, fun i j => Fin.succ_lt_succ_iff.trans (ho i j), hl, ?_⟩
      intro i
      cases i using Fin.cases with
      | zero => simp [ha]
      | succ i =>
        intro h
        obtain ⟨j, hj⟩ := hc i h
        exact ⟨j, congrArg Fin.succ hj⟩
    | true =>
      have he : (a :: w).filter keep = a :: w.filter keep := by simp [ha]
      rw [he]
      simp only [List.length_cons]
      refine ⟨fun i => Fin.cases (motive := fun _ => Fin (w.length + 1)) 0
        (fun j => (e j).succ) i, ?_, ?_, ?_⟩
      · intro i j
        cases i using Fin.cases <;> cases j using Fin.cases <;>
          simp [ho]
      · intro i
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact hl i
      · intro i
        cases i using Fin.cases with
        | zero => exact fun _ => ⟨0, rfl⟩
        | succ i =>
          intro h
          obtain ⟨j, hj⟩ := hc i h
          exact ⟨j.succ, congrArg Fin.succ hj⟩

/-- Protect all labels of the chosen witnesses. The filter is even allowed
to split unprotected labels, provided it keeps every occurrence of each
protected label. -/
private theorem protect_positions (w : List β) (letter : β → α) (label : β → ℕ)
    (h : φ.Holds (w.map letter)) :
    ∃ S : Finset ℕ, S.card ≤ φ.ex ∧ ∀ keep : β → Bool,
      (∀ b, label b ∈ S → keep b = true) →
      φ.Holds ((w.filter keep).map letter) := by
  classical
  obtain ⟨x, hx⟩ := (φ.holds_map w letter).mp h
  refine ⟨Finset.univ.image (fun j => label (w.get (x j))), ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simp)
  intro keep hk
  obtain ⟨e, ho, hl, hc⟩ := filter_embedding w keep
  have hh (j : Fin φ.ex) : ∃ i, e i = x j :=
    hc (x j) (hk _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
  obtain ⟨x', h'⟩ := Classical.axiomOfChoice hh
  apply (φ.holds_map _ letter).mpr
  refine ⟨x', ?_⟩
  intro y
  have he : Sum.elim x (e ∘ y) = e ∘ Sum.elim x' y := by
    funext v
    cases v with
    | inl j => exact (h' j).symm
    | inr j => rfl
  specialize hx (e ∘ y)
  dsimp only at hx ⊢
  rw [he] at hx
  simp only [Function.comp_apply, ho] at hx
  have ht : (fun v a => decide (letter (w.get (e (Sum.elim x' y v))) = a)) =
      (fun v a => decide (letter ((w.filter keep).get (Sum.elim x' y v)) = a)) := by
    funext v a
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_iff, hl])
  rw [ht] at hx
  exact hx

/-- Given arbitrary left and right contexts, preserve satisfaction by
protecting at most one middle label per existential variable. Deleting
any subset of the other labels preserves the sentence. -/
theorem protect (l r : List α) (w : List (ℕ × α))
    (h : φ.Holds (l ++ w.map Prod.snd ++ r)) :
    ∃ S : Finset ℕ, S.card ≤ φ.ex ∧ ∀ keep : ℕ → Bool,
      (∀ i ∈ S, keep i = true) →
      φ.Holds (l ++ (w.filter (fun p => keep p.1)).map Prod.snd ++ r) := by
  let frame (a : α) : Option ℕ × α := (none, a)
  let tag (p : ℕ × α) : Option ℕ × α := (some p.1, p.2)
  let t := l.map frame ++ w.map tag ++ r.map frame
  have ht : φ.Holds (t.map Prod.snd) := by
    simpa [t, List.map_append, List.map_map, Function.comp_def, frame, tag] using h
  -- A witness in a context may harmlessly add 0 to the protected set.
  -- Both contexts are always kept by the extended filter.
  obtain ⟨S, hs, hp⟩ := φ.protect_positions t Prod.snd (fun p => p.1.getD 0) ht
  refine ⟨S, hs, ?_⟩
  intro keep hk
  let sel (p : Option ℕ × α) : Bool := p.1.elim true keep
  have hsel (p : Option ℕ × α) (hmem : p.1.getD 0 ∈ S) : sel p = true := by
    rcases p with ⟨_ | i, a⟩
    · rfl
    · exact hk i hmem
  simpa [t, List.filter_append, List.filter_map, List.map_append, List.map_map,
    Function.comp_def, frame, tag, sel] using hp sel hsel

end Static

end UnaryDyn
