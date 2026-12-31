import ParameterFreeReaders.NamedTypes

namespace ParameterFreeReaders

def aliasGet (E : List Ty) (i : Nat) : Ty := (E[i]?).getD .nat

inductive Declarations : List NamedTy → List Ty → Prop where
  | nil : Declarations [] []
  | snoc {D E A} : Declarations D E → A.general → A.closedAt 0 →
      A.namesBelow D.length →
      Declarations (D++[A]) (E++[A.expand (aliasGet E)])

inductive Acyclic : List NamedTy → Prop where
  | nil : Acyclic []
  | snoc {D A} : Acyclic D → A.general → A.closedAt 0 →
      A.namesBelow D.length → Acyclic (D++[A])

theorem Acyclic.resolve {D} (h : Acyclic D) : ∃ E, Declarations D E := by
  induction h with
  | nil => exact ⟨[],.nil⟩
  | snoc _ hg hc hn ih =>
    obtain ⟨E,he⟩ := ih
    exact ⟨_,.snoc he hg hc hn⟩

theorem Declarations.length {D E} (h : Declarations D E) : D.length=E.length := by
  induction h with
  | nil => rfl
  | snoc _ _ _ _ ih => simp [ih]

theorem aliasGet_append_left {E : List Ty} {a : Ty} {i : Nat}
    (h : i<E.length) : aliasGet (E++[a]) i=aliasGet E i := by
  simp [aliasGet, List.getElem?_append_left h]

theorem aliasGet_append_at (E : List Ty) (a : Ty) :
    aliasGet (E++[a]) E.length=a := by
  simp [aliasGet]

theorem Declarations.closed {D E} (h : Declarations D E) :
    ∀ i, (aliasGet E i).closedAt 0 := by
  induction h with
  | nil => intro i; simp [aliasGet,Ty.closedAt]
  | @snoc D E A h hg hc hn ih =>
    intro i
    by_cases hi : i<E.length
    · rw [aliasGet_append_left hi]; exact ih i
    · by_cases heq : i=E.length
      · subst i
        rw [aliasGet_append_at]
        exact NamedTy.expand_closedAt _ ih _ hc
      · have hnone : (E ++ [NamedTy.expand (aliasGet E) A])[i]? = none :=
          List.getElem?_eq_none_iff.mpr (by simp; omega)
        simp [aliasGet,hnone,Ty.closedAt]

theorem Declarations.names {D E} (h : Declarations D E) {i : Nat} {A : NamedTy}
    (ha : D[i]?=some A) : A.namesBelow i := by
  induction h with
  | nil => simp at ha
  | @snoc D E B h hg hc hn ih =>
    by_cases hi : i<D.length
    · rw [List.getElem?_append_left hi] at ha
      exact ih ha
    · rw [List.getElem?_append_right (by omega),List.getElem?_singleton] at ha
      split at ha
      · rename_i heq
        have : i=D.length := by omega
        subst i
        cases ha
        exact hn
      · contradiction

theorem Declarations.lookup_eq {D E} (h : Declarations D E) {i : Nat} {A : NamedTy}
    (ha : D[i]?=some A) : A.expand (aliasGet E)=aliasGet E i := by
  induction h with
  | nil => simp at ha
  | @snoc D E B h hg hc hn ih =>
    have hl := h.length
    by_cases hi : i<D.length
    · rw [List.getElem?_append_left hi] at ha
      have hn' := h.names ha
      rw [NamedTy.expand_agree hn' (fun j hj => aliasGet_append_left (by omega))]
      rw [aliasGet_append_left (by omega),ih ha]
    · rw [List.getElem?_append_right (by omega),List.getElem?_singleton] at ha
      split at ha
      · rename_i heq
        have : i=E.length := by omega
        subst i
        cases ha
        rw [aliasGet_append_at]
        exact NamedTy.expand_agree hn (fun j hj => aliasGet_append_left (by omega))
      · contradiction

#print axioms Acyclic.resolve
#print axioms Declarations.closed
#print axioms Declarations.lookup_eq

end ParameterFreeReaders
