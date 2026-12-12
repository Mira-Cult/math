import AperturePortCertificates

/-! The numerical reader at unpulsed launch. For a supplied order the
matching reader admits an inverse pair of relabellings. For arbitrary
trees the same interval describes only the ranks: even one extra dummy
leaf at the root prevents literal equality after any relabelling. -/
namespace Aperture.PositivePort.Interval
open Descent Tree Segment Tier.Source
variable {k : Nat}

theorem readback (i : Levels.Present k) :
    Target.tree i.toInput false = descent (Levels.order i) :=
  (Target.orderCap i.toInput (Levels.order i) (fun _ _ => Iff.rfl)).1

theorem stockReaders (kg : 3 ≤ k) (full : Bool) (t : T) :
    descent nat ≼ t ∧ Earlier t (Levels.level k full) ↔
      ∃ i : Levels.Present k, Same t (Target.tree i.toInput false) := by
  simp only [readback,allRanks kg]

theorem reader (kg : 3 ≤ k) (full : Bool) (A : Order) :
    Earlier (descent A) (Levels.level k full) ↔
      ∃ i : Levels.Present k, ∃ m : Identical A (Levels.order i),
        guide m.go (Target.tree i.toInput false) = descent A ∧
        guide m.back (descent A) = Target.tree i.toInput false := by
  rw [exactSpectrum kg]
  constructor
  · rintro ⟨i,⟨m⟩⟩
    refine ⟨i,m,?_⟩
    rw [readback]
    refine ⟨guideEq _ _ _ m.rel,guideEq _ _ _ ?_⟩
    intro x y
    rw [← m.rel,m.right,m.right]
  · rintro ⟨i,m,_⟩;exact ⟨i,⟨m⟩⟩

noncomputable def hole (A : Order) : T := .node fun
  | 0 => .leaf
  | n+1 => check A n

theorem same (A : Order) : Same (hole A) (descent A) := by
  constructor
  · intro i
    cases i with
    | zero => exact ⟨0,True.intro⟩
    | succ j => exact ⟨j,Tree.refl _⟩
  · exact fun i => ⟨i+1,Tree.refl _⟩

theorem missed (A B : Order) (f : Nat → Nat) :
    hole A ≠ guide f (descent B) := by
  intro h
  rw [hole,descent,guide] at h
  have d : Tree.leaf = guide f (check B (f 0)) := congrFun (Tree.node.inj h) 0
  rw [checkEq,guide] at d
  contradiction

/-- A tree of exactly this checked rank, missing from all relabelled
first-failure readers at all finite levels, even without injectivity. -/
theorem obstruction (i : Levels.Present k) :
    ∃ t, Same t (Target.tree i.toInput false) ∧
      ∀ j, ∀ w : Levels.Present j, ∀ f, t ≠ guide f (Target.tree w.toInput false) := by
  refine ⟨hole (Levels.order i),?_,?_⟩
  · rw [readback];exact same _
  · intro j w f;rw [readback];exact missed _ _ _

end Aperture.PositivePort.Interval

#print axioms Aperture.PositivePort.Restrict.accepted
#print axioms Aperture.PositivePort.Restrict.edge
#print axioms Aperture.PositivePort.Restrict.large
#print axioms Aperture.PositivePort.initialStock
#print axioms Aperture.PositivePort.lowerClosed
#print axioms Aperture.PositivePort.exactSpectrum
#print axioms Aperture.PositivePort.positiveSpectrum
#print axioms Aperture.PositivePort.unionSpectrum
#print axioms Aperture.PositivePort.unionPositive
#print axioms Aperture.PositivePort.Interval.infinite
#print axioms Aperture.PositivePort.Interval.bijection
#print axioms Aperture.PositivePort.Interval.relabel
#print axioms Aperture.PositivePort.Interval.chart
#print axioms Aperture.PositivePort.Interval.allRanks
#print axioms Aperture.PositivePort.Interval.positiveRanks
#print axioms Aperture.PositivePort.Interval.unionRanks
#print axioms Aperture.PositivePort.Interval.unionCertificates
#print axioms Aperture.PositivePort.Interval.readback
#print axioms Aperture.PositivePort.Interval.stockReaders
#print axioms Aperture.PositivePort.Interval.reader
#print axioms Aperture.PositivePort.Interval.same
#print axioms Aperture.PositivePort.Interval.missed
#print axioms Aperture.PositivePort.Interval.obstruction
