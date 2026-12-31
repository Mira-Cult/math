import ParameterFreeReaders.BuchholzMajorizerPaths

namespace ParameterFreeReaders.Buchholz

def PureIndex (i : Nat) : Term → Prop
  | .zero => True
  | .cons j a t => j=i ∧ PureIndex i a ∧ PureIndex i t

theorem pureGenEq {i : Nat} {t : Term} (h : PureIndex i t) :
    G 0 t=G i t := by
  induction t with
  | zero => rfl
  | cons j a t ia it =>
    obtain ⟨rfl,ha,ht⟩ := h
    simp [G,ia ha,it ht]

theorem pureBelowWrap {i : Nat} {t : Term} (h : PureIndex i t) (ho : O i t) :
    LT t (D i t) := by
  cases t with
  | zero => exact .zero
  | cons j a t =>
    obtain ⟨rfl,ha,ht⟩ := h
    exact .arg (ho a (by simp [G]))

theorem pureWrapGood {i : Nat} {t : Term} (h : PureIndex i t) (ho : O i t) :
    O i (D i t) := by
  intro a hmem
  simp [D,G] at hmem
  rcases hmem with rfl|hm
  · exact pureBelowWrap h ho
  · exact trans (ho a hm) (pureBelowWrap h ho)

theorem pureWrapLegal {i : Nat} {t : Term} (h : Legal t) (ho : O i t) :
    Legal (D i t) := ⟨h,trivial,ho,trivial⟩

def stock (i : Nat) : Term := D i (D i .zero)

theorem stockRepeatPure (i k : Nat) :
    PureIndex i (rawRepeat i (D i .zero) k) := by
  induction k with
  | zero => trivial
  | succ k ih => exact ⟨rfl,⟨rfl,trivial,trivial⟩,ih⟩

theorem stockRepeatGood (i k : Nat) :
    O i (rawRepeat i (D i .zero) k) := by
  induction k with
  | zero => intro a h; simp [rawRepeat,G] at h
  | succ k ih =>
    intro a h
    simp [rawRepeat,D,G] at h
    rcases h with rfl|rfl|h
    · exact .arg .zero
    · exact .zero
    · -- Every member of the repeated generator list is either Dᵢ0 or 0.
      have aux : ∀ l a, a∈G i (rawRepeat i (D i .zero) l) → a=D i .zero ∨ a=.zero := by
        intro l
        induction l with
        | zero => intro a h; simp [rawRepeat,G] at h
        | succ l ih =>
          intro a h
          simp [rawRepeat,D,G] at h
          rcases h with rfl|rfl|h
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact ih _ h
      rcases aux k a h with rfl|rfl
      · exact .arg .zero
      · exact .zero

theorem stockRepeatLegal (i k : Nat) :
    Legal (rawRepeat i (D i .zero) k) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    refine ⟨⟨trivial,trivial,?_,trivial⟩,ih,?_,?_⟩
    · intro a h; simp [G] at h
    · intro a h; simp [D,G] at h; subst a; exact .zero
    · cases k <;> simp [rawRepeat,headLE]

def wrapIter (i : Nat) : Nat → Term → Term
  | 0,t => t
  | n+1,t => D i (wrapIter i n t)

theorem stockTower (i k n : Nat) :
    let t := wrapIter i n (rawRepeat i (D i .zero) k)
    PureIndex i t ∧ O i t ∧ Legal t := by
  induction n with
  | zero => exact ⟨stockRepeatPure i k,stockRepeatGood i k,stockRepeatLegal i k⟩
  | succ n ih =>
    exact ⟨⟨rfl,ih.1,trivial⟩,pureWrapGood ih.1 ih.2.1,pureWrapLegal ih.2.2 ih.2.1⟩

/-- The actual countable root of the conventional finite-ID proof compiler
is legal for every copy count and number of degree-reduction wrappers. -/
theorem stockRootLegal (i k n : Nat) :
    Legal (D 0 (wrapIter i n (rawRepeat i (D i .zero) k))) := by
  obtain ⟨hp,ho,hl⟩ := stockTower i k n
  apply pureWrapLegal hl
  intro a h
  rw [pureGenEq hp] at h
  exact ho a h

theorem wrapIterStrict (i n : Nat) {a b : Term} (h : LT a b) :
    LT (wrapIter i n a) (wrapIter i n b) := by
  induction n with
  | zero => exact h
  | succ n ih => exact .arg ih

theorem stockRepeatBound (i k : Nat) :
    LT (rawRepeat i (D i .zero) k) (D i (D i (D i .zero))) := by
  cases k with
  | zero => exact .zero
  | succ k => exact .arg (.arg .zero)

/-- The finite-copy root is strictly below the pure tower three
levels above its degree-reduction iteration, as in Appendix A.1. -/
theorem stockRootBound (i k n : Nat) :
    LT (D 0 (wrapIter i n (rawRepeat i (D i .zero) k)))
       (D 0 (wrapIter i n (D i (D i (D i .zero))))) :=
  .arg (wrapIterStrict i n (stockRepeatBound i k))

#print axioms stockRootLegal
#print axioms stockRootBound

end ParameterFreeReaders.Buchholz
