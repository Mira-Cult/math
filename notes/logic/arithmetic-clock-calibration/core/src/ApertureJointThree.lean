import ApertureDiagramCalibration
import ApertureTierProofOmega
import ApertureTwoColour

/-! Private cross-draft check: Z3, same Q, same representation, both inequalities. -/
namespace Aperture.Joint
open Tree Bridge Formula Descent Batch
open Tier.Source

def triple (i : Bridge.Input formula) : Target.Input 3 :=
  ⟨i.code,i.proof,i.checked⟩

def index (i : Bridge.Input formula) := (Target.budget (triple i)).2

theorem program (e : Example formula) :
    Target.tree (triple e.toInput) false = descent e.order ∧
    descent e.order ≼ Q false (index e.toInput) := by
  have a : ∀ y x, test (triple e.toInput).code y x = 1 ↔ e.order.lt y x := by
    intro y x
    change test e.code y x = 1 ↔ _
    rw [e.same]
    split <;> simp_all
  exact ⟨(Target.orderCap (triple e.toInput) e.order a).1,
    Tree.trans (Target.fixedOrder (triple e.toInput) (Nat.le_refl _) e.order a).1
      (TwoColour.stages (index e.toInput) false).2⟩

theorem upper (e : Example formula) (full : Bool) :
    descent e.order ≼ Q full (index e.toInput) := by
  cases full
  · exact (program e).2
  · exact Tree.trans (program e).2 (Code.grows (Nat.le_refl _) false)

theorem calibrated (full : Bool) (u : Tree Nat) :
    limit full ≼ u ↔ ThetaBound formula u := by
  rw [limitSpec]
  constructor
  · intro h e
    exact Tree.trans (upper e full) (h _)
  · intro h d
    obtain ⟨p,hp⟩ := Names.Mixed.Numerics.Machine.each d
    exact Tree.trans (Code.grows (Nat.le_refl _) full)
      (Tree.trans (Code.historyStrict d).1 (h (Code.exampleAt d p hp)))

theorem strict (full : Bool) (u : Tree Nat) :
    limit full ≼ u ↔ ∀ i : StrictInput, descent i.exampleOf.order ≼ u :=
  (calibrated full u).trans (strictInputs u)

theorem batch (full : Bool) (C : Codec) (u : Tree Nat) :
    limit full ≼ u ↔ AdaptiveBound formula C u :=
  (calibrated full u).trans (Bridge.adaptive C u).symm

theorem history (full : Bool) (u : Tree Nat) :
    limit full ≼ u ↔ ∀ d, descent (Code.historyOrder d) ≼ u := by
  constructor
  · intro h d
    obtain ⟨p,hp⟩ := Names.Mixed.Numerics.Machine.each d
    exact (calibrated full u).mp h (Code.exampleAt d p hp)
  · intro h
    apply (limitSpec full u).mpr
    intro d
    exact Tree.trans (Code.grows (Nat.le_refl _) full)
      (Tree.trans (Code.historyStrict d).1 (h d))

theorem cuts (full : Bool) (t : Tree Nat) :
    Earlier t (limit full) ↔ ∃ d x, Same t (position (Code.historyOrder d) x) := by
  change ¬(limit full ≼ t) ↔ _
  rw [history]
  constructor
  · intro h
    obtain ⟨d,hd⟩ := Classical.not_forall.mp h
    exact ⟨d,(initial _ t).mp hd⟩
  · rintro ⟨d,hd⟩ h
    exact (initial _ t).mpr hd (h d)

theorem interleave (d : Nat) :
    ∃ (p : Z3Source.Pf) (h : Code.Proved d p),
      let i := Code.input d p h
      let t := descent (Code.historyOrder d)
      Earlier (Q true d) t ∧ t ≼ Q false (index i) ∧ d < index i ∧
        Target.tree (triple i) false = t ∧
        Strategy.Exact (path diagonal (Batch.bit diagonal) t 0 0) t ∧
        Strategy.Exact (path diagonal (receipt diagonal) t 0 0) t := by
  obtain ⟨p,h⟩ := Names.Mixed.Numerics.Machine.each d
  obtain ⟨e,b⟩ := program (Code.exampleAt d p h)
  refine ⟨p,h,(Code.historyStrict d).2,b,?_,e,(Code.historyTasks d).2.2,
    (Code.historyTasks d).2.1⟩
  exact Nat.lt_of_not_ge fun le =>
    (Code.historyStrict d).2 (Tree.trans b (Code.grows le false))

theorem bare (e : Example formula) :
    descent e.order ≼ cap (index e.toInput) false := by
  have a := Target.fixed (triple e.toInput) false
  rw [(program e).1] at a
  exact Tree.trans a (TwoColour.caps (index e.toInput) false).2

theorem caps (full : Bool) (u : Tree Nat) :
    (∀ d, cap d full ≼ u) ↔ ThetaBound formula u := by
  constructor
  · intro h e
    cases full
    · exact Tree.trans (bare e) (h _)
    · exact Tree.trans (bare e) (Tree.trans (fullBound _) (h _))
  · intro h d
    exact Tree.trans (capQ _ _) ((limitSpec full _).mp ((calibrated full u).mpr h) d)

theorem graded (full : Bool) (u : Tree Nat) :
    (∀ d, Graded.cap 1 d full ≼ u) ↔ ∀ i : StrictInput, descent i.exampleOf.order ≼ u :=
  (TwoColour.common full u).symm.trans ((caps full u).trans (strictInputs u))

theorem gradedStages (full : Bool) (u : Tree Nat) :
    (∀ d, Graded.Q 1 full d ≼ u) ↔ ∀ i : StrictInput, descent i.exampleOf.order ≼ u :=
  (TwoColour.stageCommon full u).symm.trans ((limitSpec full u).symm.trans (strict full u))

theorem proper (i : StrictInput) (full : Bool) :
    Earlier (descent i.exampleOf.order) (limit full) :=
  fun rev => (strictLimit full _).2 (Tree.trans rev (upper i.exampleOf full))

theorem exactHistory (d : Nat) (full : Bool) :
    Earlier (descent (Code.historyOrder d)) (limit full) := by
  obtain ⟨p,h⟩ := Names.Mixed.Numerics.Machine.each d
  exact fun rev =>
    (strictLimit full _).2 (Tree.trans rev (upper (Code.exampleAt d p h) full))

#print axioms program
#print axioms bare
#print axioms caps
#print axioms graded
#print axioms gradedStages
#print axioms proper
#print axioms exactHistory
#print axioms calibrated
#print axioms strict
#print axioms history
#print axioms cuts
#print axioms batch
#print axioms interleave
end Aperture.Joint
