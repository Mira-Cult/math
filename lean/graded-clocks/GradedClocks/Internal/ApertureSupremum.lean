import GradedClocks.Internal.ApertureAddressed
import GradedClocks.Internal.ApertureHistoryAdapter

namespace Aperture
open Tree Batch Bridge Descent

-- Flatten the first choice. Adding a new root over the family would
-- instead take the supremum of the successors.
def root (s : Tree Nat) (n : Nat) : Tree Nat :=
  match s with
  | .leaf => .leaf
  | .node k => k n

def sup (f : Nat → Tree Nat) :=
  Tree.node fun n => root (f (decode n).1) (decode n).2

theorem member (f : Nat → Tree Nat) (d : Nat) : f d ≼ sup f := by
  cases e : f d with
  | leaf => trivial
  | node k =>
    intro i
    refine ⟨encode d i,?_⟩
    simp only [decoded,e,root]
    exact Tree.refl _

theorem least {f : Nat → Tree Nat} {u : Tree Nat}
    (nonzero : f 0 ≠ .leaf) (bound : ∀ d, f d ≼ u) : sup f ≼ u := by
  cases u with
  | leaf =>
    have e := bound 0
    cases h : f 0 with
    | leaf => exact False.elim (nonzero h)
    | node k => rw [h] at e; exact False.elim e
  | node g =>
    intro n
    dsimp only
    have e := bound (decode n).1
    cases h : f (decode n).1 with
    | leaf => exact ⟨0,True.intro⟩
    | node k =>
      rw [h] at e
      exact e (decode n).2

noncomputable def limit (full : Bool) := sup (Q full)

theorem nonzero (full : Bool) : Q full 0 ≠ .leaf := by
  unfold Q cap
  change branch (fun op => full || prompt op) (.run .dot [.launch]) (accessible (clockStops 0)) ≠ Tree.leaf
  rw [unfoldBranch]
  cases full <;> simp [prompt]

theorem limitSpec (full : Bool) (u : Tree Nat) :
    limit full ≼ u ↔ ∀ d, Q full d ≼ u :=
  ⟨fun h d => Tree.trans (member _ d) h,least (nonzero full)⟩

theorem strictLimit (full : Bool) (d : Nat) :
    Q full d ≼ limit full ∧ ¬ (limit full ≼ Q full d) :=
  ⟨member _ _,fun h => (increasing d full).2 (Tree.trans (member _ (d+1)) h)⟩

theorem sameSupremum {rep : Representation} (s : Stages rep)
    (gen : KB.Generated rep) (full : Bool) (u : Tree Nat) :
    limit full ≼ u ↔ ThetaBound rep u := by
  rw [limitSpec]
  have q := calibration s (KB.internal (KB.generated gen)) diagonal u
  cases full
  · exact q.2.2.2.1.symm
  · exact q.2.2.1.symm

theorem addressedSupremum {rep : Representation} {s : Stages rep}
    {C : Codec} (A : Addressed.Typed s C) (gen : KB.Generated rep)
    (full : Bool) (u : Tree Nat) :
    limit full ≼ u ↔ Addressed.Bounds A u :=
  (sameSupremum s gen full u).trans
    (Addressed.typedCalibration A (KB.generated gen) u).symm

#print axioms strictLimit
#print axioms sameSupremum
#print axioms addressedSupremum
end Aperture

