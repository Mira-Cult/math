import Std

/-! Generic positive accessibility rows and tagged independent slices.
These lemmas are the mathematical host-level content of the grouped
row argument in Article 6. They do not assert derivability in an
encoded first-order ID theory. -/
namespace ParameterFreeReaders.Accessibility

variable {X : Type} (R : X → X → Prop)

def Closed (P : X → Prop) : Prop := ∀ x, (∀ y, R y x → P y) → P x

def Least (P : X → Prop) : Prop :=
  Closed R P ∧ ∀ Q : X → Prop, Closed R Q → ∀ x, P x → Q x

theorem accClosed : Closed R (Acc R) :=
  fun x h => Acc.intro x h

theorem accLeast (P : X → Prop) (h : Closed R P) {x} (hx : Acc R x) : P x := by
  induction hx with
  | intro x _ ih => exact h x ih

theorem least_acc {P : X → Prop} (h : Least R P) :
    ∀ x, P x ↔ Acc R x :=
  fun x => ⟨h.2 _ (accClosed R) x, accLeast R P h.1⟩

/-- The path complement is closed under the accessibility operator. -/
theorem complement_closed (f : Nat → X) (hf : ∀ n, R (f (n+1)) (f n)) :
    Closed R (fun x => ∀ n, f n ≠ x) := by
  intro x h n hn
  subst x
  exact h (f (n+1)) (hf n) (n+1) rfl

theorem least_excludes_path {P : X → Prop} (h : Least R P)
    (f : Nat → X) (hf : ∀ n, R (f (n+1)) (f n)) :
    ¬ P (f 0) := by
  intro hp
  exact h.2 _ (complement_closed R f hf) _ hp 0 rfl

namespace Tagged

variable {Tag : Type} {X : Type} (R : Tag → X → X → Prop)

/-- The single disjoint union of all independent tagged rows. -/
def relation (child parent : Tag × X) : Prop :=
  child.1=parent.1 ∧ R parent.1 child.2 parent.2

theorem sliceAcc (i : Tag) {x : X} :
    Acc (relation R) (i,x) ↔ Acc (R i) x := by
  constructor
  · intro h
    suffices ∀ n : Tag × X, Acc (relation R) n → Acc (R n.1) n.2 from this (i,x) h
    intro n h'
    induction h' with
    | intro n hpred ih =>
      apply Acc.intro
      intro y hy
      exact ih (n.1,y) ⟨rfl,hy⟩
  · intro h
    induction h with
    | intro x hp ih =>
      apply Acc.intro
      intro child hc
      rcases child with ⟨j,y⟩
      obtain ⟨hj,hy⟩ := hc
      change j=i at hj
      subst j
      exact ih y hy

theorem leastSlice {P : Tag × X → Prop} (h : Least (relation R) P) (i : Tag) :
    Least (R i) (fun x => P (i,x)) := by
  constructor
  · intro x hx
    apply h.1
    intro child hc
    rcases child with ⟨j,y⟩
    obtain ⟨hj,hy⟩ := hc
    change j=i at hj
    subst j
    exact hx y hy
  · intro Q hQ x hx
    exact accLeast (R i) Q hQ ((sliceAcc R i).mp ((least_acc (relation R) h _).mp hx))

/-- Explicit slice complement with every other tagged slice included.
This is the witness exclusion set used by the grouped-row proof. -/
def excludePath (i : Tag) (f : Nat → X) (n : Tag × X) : Prop :=
  n.1 = i → ∀ k, f k ≠ n.2

theorem excludedSliceClosed (i : Tag) (f : Nat → X)
    (hf : ∀ n, R i (f (n+1)) (f n)) :
    Closed (relation R) (excludePath i f) := by
  intro x hx htag n hpos
  rcases x with ⟨j,y⟩
  change j=i at htag
  subst j
  change f n = y at hpos
  subst y
  exact hx (i,f (n+1)) ⟨rfl,hf n⟩ rfl (n+1) rfl

theorem combinedLeast_excludesSlicePath {P : Tag × X → Prop}
    (h : Least (relation R) P) (i : Tag) (f : Nat → X)
    (hf : ∀ n, R i (f (n+1)) (f n)) :
    ¬P (i,f 0) := by
  intro hp
  exact h.2 _ (excludedSliceClosed R i f hf) _ hp rfl 0 rfl

end Tagged

#print axioms least_acc
#print axioms least_excludes_path
#print axioms Tagged.sliceAcc
#print axioms Tagged.leastSlice
#print axioms Tagged.combinedLeast_excludesSlicePath

end ParameterFreeReaders.Accessibility
