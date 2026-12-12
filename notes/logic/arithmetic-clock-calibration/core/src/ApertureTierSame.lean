import ApertureJointThree
import ApertureTierPeel

/-! Exact numerical-rank calibration for syntactically bounded closed
seeds. The order in this comparison is the literal proof-side order. -/
namespace Aperture.Tier.Prune
open Tree Descent Bridge Formula
open Joint (triple index)

theorem allExamples (e : Example formula) : Spectrum 1 (descent e.order) := by
  rw [← (Joint.program e).1]
  exact represents (triple e.toInput) (Source.Target.gradeBound _)

theorem boundedStage {t : Tree Nat} (h : Spectrum 1 t) (full : Bool) :
    ∃ d, t ≼ Q full d := by
  obtain ⟨d,p⟩ := two h
  refine ⟨d,?_⟩
  cases full
  · exact Tree.trans p (capQ _ _)
  · exact Tree.trans (Tree.trans p (capQ _ _)) (Code.grows (Nat.le_refl d) false)

theorem exactHistory (d : Nat) :
    ∃ (p : Z3Source.Pf) (h : Code.Proved d p),
      let i := Code.input d p h
      let t := descent (Code.historyOrder d)
      Spectrum 1 t ∧ Earlier (Q true d) t ∧ t ≼ Q false (index i) ∧
        d < index i ∧ Source.Target.tree (triple i) false = t := by
  obtain ⟨p,h,lt,up,inc,obs,_⟩ := Joint.interleave d
  exact ⟨p,h,allExamples (Code.exampleAt d p h),lt,up,inc,obs⟩

theorem calibrated (full : Bool) (u : Tree Nat) :
    limit full ≼ u ↔ ∀ t, Spectrum 1 t → t ≼ u := by
  constructor
  · intro b t p
    obtain ⟨d,h⟩ := boundedStage p full
    exact Tree.trans h ((limitSpec full u).mp b d)
  · intro b
    apply (Joint.calibrated full u).mpr
    exact fun e => b _ (allExamples e)

theorem treeBelow {t u : Tree Nat} (lt : Earlier t u) : Tree.node (fun _ => t) ≼ u := by
  cases u with
  | leaf => exact False.elim (lt True.intro)
  | node k =>
    obtain ⟨j,h⟩ := Tree.predecessor.mp lt
    exact fun _ => ⟨j,h⟩

/-- The supremum of h(t)+1, not the height after adding a fake root
to the comparison ordinal. -/
theorem numerical (full : Bool) (u : Tree Nat) :
    limit full ≼ u ↔ ∀ t, Spectrum 1 t → Tree.node (fun _ => t) ≼ u := by
  constructor
  · intro b t p
    obtain ⟨d,h⟩ := boundedStage p full
    have lt : Earlier t (limit full) := fun r =>
      (strictLimit full d).2 (Tree.trans r h)
    exact Tree.trans (treeBelow lt) b
  · intro b
    apply (calibrated full u).mpr
    exact fun t p => Tree.trans (Tree.child (fun _ => t) 0) (b t p)

theorem strictOrdinal (u : Tree Nat) :
    (∀ t, Spectrum 1 t → Tree.node (fun _ => t) ≼ u) ↔
      ∀ i : StrictInput, descent i.exampleOf.order ≼ u :=
  (numerical false u).symm.trans (Joint.strict false u)

theorem ranks (t : Tree Nat) (full : Bool) :
    Earlier t (limit full) ↔ ∃ v, Spectrum 1 v ∧ Same t v := by
  constructor
  · intro below
    obtain ⟨d,x,eq⟩ := (Joint.cuts full t).mp below
    obtain ⟨_,_,p,_⟩ := exactHistory d
    exact p.down (((initial _ _).mpr ⟨x,eq⟩).le)
  · rintro ⟨v,p,same⟩ rev
    obtain ⟨d,le⟩ := boundedStage p full
    exact (strictLimit full d).2 (Tree.trans (Tree.trans rev same.1) le)

/-- The literal initial segments, not just an arbitrary cofinal family. -/
theorem positions (t : Tree Nat) :
    (∃ v, Spectrum 1 v ∧ Same t v) ↔
      ∃ d x, Same t (position (Code.historyOrder d) x) :=
  (ranks t true).symm.trans (Joint.cuts true t)

end Aperture.Tier.Prune

#print axioms Aperture.Tier.Prune.natural
#print axioms Aperture.Tier.Prune.highOperand
#print axioms Aperture.Tier.Prune.capInst
#print axioms Aperture.Tier.Prune.capLow
#print axioms Aperture.Tier.Prune.At.result
#print axioms Aperture.Tier.Prune.restrict
#print axioms Aperture.Tier.Prune.trimInst
#print axioms Aperture.Tier.Prune.trimWell
#print axioms Aperture.Tier.Prune.Closed.result
#print axioms Aperture.Tier.Prune.sealAt
#print axioms Aperture.Tier.Prune.At.grade
#print axioms Aperture.Tier.Prune.seed
#print axioms Aperture.Tier.Prune.represents
#print axioms Aperture.Tier.Prune.fixedOrder
#print axioms Aperture.Tier.Prune.paid
#print axioms Aperture.Tier.Prune.two
#print axioms Aperture.Tier.Prune.Peel.mapInst
#print axioms Aperture.Tier.Prune.Peel.typed
#print axioms Aperture.Tier.Prune.Peel.child
#print axioms Aperture.Tier.Prune.Peel.control
#print axioms Aperture.Tier.Prune.Spectrum.atIndex
#print axioms Aperture.Tier.Prune.Spectrum.down
#print axioms Aperture.Tier.Prune.allExamples
#print axioms Aperture.Tier.Prune.boundedStage
#print axioms Aperture.Tier.Prune.exactHistory
#print axioms Aperture.Tier.Prune.calibrated
#print axioms Aperture.Tier.Prune.numerical
#print axioms Aperture.Tier.Prune.strictOrdinal
#print axioms Aperture.Tier.Prune.ranks
#print axioms Aperture.Tier.Prune.positions
