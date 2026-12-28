import GradedClocks.Internal.ApertureBatch
namespace Aperture.Descent
open Tree Batch
structure Order where
  lt : Nat → Nat → Prop
  test : DecidableRel lt
  irrefl : ∀ x, ¬lt x x
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  total : ∀ x y, x = y ∨ lt x y ∨ lt y x
  wf : WellFounded lt

attribute [instance] Order.test
variable (E : Order)

-- An initial segment A has rank sup { pos x + 1 | A x }.
-- The two comparisons below use the same successor-inside-sup convention
-- as Tree.Below. In particular a zero segment has no dummy child.
abbrev Segment := Nat → Prop
def below (x : Nat) : Segment := fun y => E.lt y x
def whole : Segment := fun _ => True

def bounded : Tree Nat → Segment → Prop
  | .leaf, _ => True
  | .node k, A => ∀ i, ∃ x, A x ∧ bounded (k i) (below E x)

def covers : Tree Nat → Segment → Prop
  | .leaf, A => ∀ x, ¬ A x
  | .node k, A => ∀ x, A x → ∃ i, covers (k i) (below E x)

theorem compareRanks {t u : Tree Nat} {A : Segment}
    (b : bounded E t A) (c : covers E u A) : t ≼ u := by
  induction t generalizing u A with
  | leaf => trivial
  | node k ih =>
    cases u with
    | leaf =>
      obtain ⟨x,hx,_⟩ := b 0
      exact False.elim (c x hx)
    | node j =>
      intro i
      obtain ⟨x,hx,bx⟩ := b i
      obtain ⟨a,ha⟩ := c x hx
      exact ⟨a,ih i bx ha⟩

noncomputable def check : Nat → Tree Nat :=
  E.wf.fix fun x recs => .node fun y => if h : E.lt y x then recs y h else .leaf

noncomputable def descent := Tree.node (check E)

theorem checkEq (x : Nat) :
    check E x = .node fun y => if E.lt y x then check E y else .leaf := by
  unfold check
  rw [WellFounded.fix_eq]
  congr 1

theorem checkCovers (x : Nat) : covers E (check E x) (below E x) := by
  induction x using E.wf.induction with
  | h x ih =>
    rw [checkEq]
    intro y hy
    exact ⟨y,by simpa only [ite_eq_left (show E.lt y x from hy)] using ih y hy⟩

theorem rootCovers : covers E (descent E) whole :=
  fun x _ => ⟨x,checkCovers E x⟩

-- Even at a finite position, adding the failed edge costs at most one
-- successor. Use the minimum element as the failed-edge witness only
-- when necessary (x itself suffices below a strict successor).
theorem oneMore (x : Nat) : ∀ z, E.lt x z → bounded E (check E x) (below E z) := by
  induction x using E.wf.induction with
  | h x ih =>
    intro z hx
    rw [checkEq]
    intro y
    refine ⟨x,hx,?_⟩
    dsimp only
    split
    · exact ih y ‹_› x ‹_›
    · trivial

def Large (A : Segment) := ∀ n, ∃ y, n < y ∧ A y

theorem absorb (x : Nat) : Large (below E x) → bounded E (check E x) (below E x) := by
  induction x using E.wf.induction with
  | h x ih =>
    intro big
    rw [checkEq]
    intro y
    dsimp only
    split
    next hy =>
      by_cases b : Large (below E y)
      · exact ⟨y,hy,ih y hy b⟩
      · unfold Large at b
        obtain ⟨n,hn⟩ := Classical.not_forall.mp b
        obtain ⟨z,hz,hzx⟩ := big (max n y)
        have hyz : E.lt y z := by
          rcases E.total y z with eq|l|r
          · omega
          · exact l
          · exact False.elim (hn ⟨z,by omega,r⟩)
        exact ⟨z,hzx,oneMore E y z hyz⟩
    next =>
      obtain ⟨z,_,hz⟩ := big 0
      exact ⟨z,hz,True.intro⟩

theorem rootBound : bounded E (descent E) whole := by
  intro x
  by_cases b : Large (below E x)
  · exact ⟨x,True.intro,absorb E x b⟩
  · unfold Large at b
    obtain ⟨n,hn⟩ := Classical.not_forall.mp b
    let z := max n x + 1
    have h : E.lt x z := by
      rcases E.total x z with eq|l|r
      · omega
      · exact l
      · exact False.elim (hn ⟨z,by omega,r⟩)
    exact ⟨z,True.intro,oneMore E x z h⟩

theorem exactOrder (C : Codec) :
    bounded E (descent E) whole ∧ covers E (descent E) whole ∧
    Optimal (path C (bit C) (descent E) 0 0) (descent E) ∧
    Optimal (path C (receipt C) (descent E) 0 0) (descent E) :=
  ⟨rootBound E,rootCovers E,optimalBit C _,optimalReceipt C _⟩

#print axioms exactOrder
end Aperture.Descent
