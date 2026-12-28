import GradedClocks.Internal.ApertureDescent

/-! Ordinal interpretation of the rank comparisons. Strictly smaller
means failure of the reverse comparison. Equal ranks can have very
different children. -/
namespace Aperture.Tree
abbrev T := Tree Nat
def Earlier (t u : T) := ¬ u ≼ t
def Same (t u : T) := t ≼ u ∧ u ≼ t

theorem predecessor {t : T} {f : Nat → T} :
    Earlier t (.node f) ↔ ∃ n, t ≼ f n := by
  constructor
  · suffices ∀ u : T, ∀ t, Earlier t u →
        match u with
        | .leaf => False
        | .node k => ∃ i, t ≼ k i from this (.node f) t
    intro u
    induction u with
    | leaf => exact fun _ h => False.elim (h True.intro)
    | node k ih =>
      intro v h
      cases v with
      | leaf => exact ⟨0,True.intro⟩
      | node g =>
        have bad := Classical.not_forall.mp
          (show ¬∀ i, ∃ j, k i ≼ g j from h)
        obtain ⟨i,hi⟩ := bad
        refine ⟨i,?_⟩
        have all (j) := ih i (g j) (fun e => hi ⟨j,e⟩)
        cases e : k i with
        | leaf => exact False.elim (hi ⟨0,by rw [e]; trivial⟩)
        | node l => rw [e] at all; exact all
  · rintro ⟨n,h⟩ e
    exact strict f n (trans e h)

theorem Earlier.le {t u : T} (lt : Earlier t u) : t ≼ u := by
  cases u with
  | leaf => exact False.elim (lt True.intro)
  | node f =>
    obtain ⟨i,h⟩ := predecessor.mp lt
    exact trans h (child f i)

theorem total (t u : T) : t ≼ u ∨ u ≼ t :=
  Classical.or_iff_not_imp_left.mpr fun h => Earlier.le h

theorem wf : WellFounded Earlier := by
  constructor
  intro u
  suffices ∀ t, t ≼ u → Acc Earlier t from this _ (refl _)
  induction u with
  | leaf =>
    intro t ht
    constructor
    exact fun _ e => False.elim (e (trans ht True.intro))
  | node f ih =>
    intro t ht
    constructor
    intro s e
    obtain ⟨n,h⟩ := (predecessor (f := f) (t := s)).mp (fun k => e (trans ht k))
    exact ih n _ h

end Aperture.Tree

namespace Aperture.Descent
open Tree
variable (E : Order)

-- Supply a child at every natural when the segment is nonempty.
-- Unavailable indices alias a real child, preserving the zero segment.
noncomputable def position : Nat → T := by
  classical
  exact E.wf.fix fun x recs =>
    if h : ∃ y, E.lt y x then .node fun i =>
      if e : E.lt i x then recs i e else recs h.choose h.choose_spec
    else .leaf

theorem positionSpec (x : Nat) :
    bounded E (position E x) (below E x) ∧ covers E (position E x) (below E x) := by
  classical
  induction x using E.wf.induction with
  | h x ih =>
    unfold position
    rw [WellFounded.fix_eq]
    split
    next h =>
      constructor
      · intro i
        dsimp only
        split
        next e => exact ⟨i,e,(ih i e).1⟩
        next => exact ⟨_,h.choose_spec,(ih _ h.choose_spec).1⟩
      · intro y hy
        refine ⟨y,?_⟩
        dsimp only
        rw [dite_eq_left (show E.lt y x from hy)]
        exact (ih y hy).2
    next h => exact ⟨True.intro,fun y hy => h ⟨y,hy⟩⟩

theorem lowerSegment {t : T} {A} (c : covers E t A) {x} (hx : A x) :
    Earlier (position E x) t := by
  cases t with
  | leaf => exact False.elim (c x hx)
  | node f =>
    obtain ⟨i,hi⟩ := c x hx
    exact predecessor.mpr ⟨i,compareRanks E (positionSpec E x).1 hi⟩

theorem upperSegment {t u : T} {A} (b : bounded E u A) (h : Earlier t u) :
    ∃ x, A x ∧ t ≼ position E x := by
  cases u with
  | leaf => exact False.elim (h True.intro)
  | node f =>
    obtain ⟨i,hi⟩ := predecessor.mp h
    obtain ⟨x,hx,bx⟩ := b i
    exact ⟨x,hx,Tree.trans hi (compareRanks E bx (positionSpec E x).2)⟩

theorem reflects (x y : Nat) : E.lt x y ↔ Earlier (position E x) (position E y) := by
  constructor
  · exact lowerSegment E (positionSpec E y).2
  intro h
  rcases E.total x y with rfl|lt|gt
  · exact False.elim (h (Tree.refl _))
  · exact lt
  · exact False.elim (h (lowerSegment E (positionSpec E x).2 gt).le)

theorem initial (t : T) : Earlier t (descent E) ↔ ∃ x, Same t (position E x) := by
  constructor
  · intro h
    obtain ⟨x,_,hx⟩ := upperSegment E (rootBound E) h
    suffices ∀ y, t ≼ position E y → ∃ z, Same t (position E z) from this x hx
    intro y
    induction y using E.wf.induction with
    | h y ih =>
      intro hy
      by_cases e : position E y ≼ t
      · exact ⟨y,hy,e⟩
      obtain ⟨z,hz,k⟩ := upperSegment E (positionSpec E y).1 e
      exact ih z hz k
  · rintro ⟨x,l,_⟩ h
    exact lowerSegment E (rootCovers E) (x := x) True.intro (Tree.trans h l)

#print axioms Tree.wf
#print axioms reflects
#print axioms initial
end Aperture.Descent
