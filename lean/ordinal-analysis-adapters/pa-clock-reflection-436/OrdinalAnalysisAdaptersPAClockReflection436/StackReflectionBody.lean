import OrdinalAnalysisAdaptersPAClockReflection436.StackFinitePADerivation
import OrdinalAnalysisAdaptersPAClockReflection436.PRGraphSigma
import L2Logic.RelationFreshQuantifier

/-! Exact syntactic reflection body for each finite-input termination
proof. The sole free variable is the witness slot 1; slot 0 deliberately
does not affect the terminating computation. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000
pa_replay L2Logic.Arithmetized.Relation.compileAllRename

namespace Aperture.PRA.LiteralDiagonal
open Aperture.PRA Aperture.PRA.Packed Aperture.Code Aperture.Bridge
open L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open Aperture.Graded.ArrowFloor.Candidate Aperture.Graded.ArrowFloor.Model
open L2Logic.L2 PAProofReplay.L2Logic.ACA0.ArithmeticHenkin
open PALogic.Spec PALogic.PRRepresentation BeeperPA.CutElim
open scoped Aperture.PRA.Packed
attribute [local irreducible] remainingPR

def haltPred (n : Nat) : PR 1 := eqIf (two remainingPR (constant n) (.proj 0)) .zero (constant 1) .zero
def haltBody (n : Nat) : PA.Form := compile (haltPred n) (fun _=>.var 1) (.num 1)

theorem haltBodySigma (n : Nat) : Sigma1Form (haltBody n) := compileSigma .. 

theorem haltBodyFree (n v : Nat) (h : v∈(haltBody n).freeVars) : v=1 := by
  rcases compile_scope (haltPred n) _ _ _ h with a|⟨i,a⟩
  · simp [PA.Term.num,PA.Term.vars] at a
  · simpa [PA.Term.vars] using a

theorem reflectedGraphDerives (P : PR 1)
    (total : ∀ (M : Type) [Aperture.PRA.Ops M] [Aperture.PRA.Model M] (B : Nat→M→Prop),
      FullInduction B→∃ t:M, at1 P t=O) :
    PA.Derives (.all 0 (.ex 1 (compile P (fun _=>.var 1) (.num 1)))) := by
  apply PA.Derives.gen
  let p : Relation 1 := .check P
  let q := L2Logic.L2.Form.ex0 1 (p.compile (fun _=>.var 1))
  have hp : L2Logic.PAOnly.erase q=.ex 1 (compile P (fun _=>.var 1) (.num 1)) := by
    change PA.Form.neg (.all 1 (.neg (L2Logic.PAOnly.erase (ofPA (compile P (fun _=>.var 1) (.num 1))))))=_
    rw [L2Logic.PAOnly.eraseOfPA];rfl
  rw [←hp]
  apply L2Logic.PAOnly.diagramComplete
  intro s
  let Dg:=s.diagram
  let : Aperture.PRA.Ops (Number Dg) := numberOps Dg
  let : Aperture.PRA.Model (Number Dg) := numberModel Dg
  have hz := (ZValue Dg).symm
  have hs := fun t=>(succValue Dg t).symm
  have h : Dg.Has ((Relation.ex p).compile Fin.elim0) := by
    apply (relationTruth Dg hz hs (Relation.ex p) Fin.elim0).mpr
    have ha := total _ _ (fullInduction Dg hz hs)
    have vv : (fun i:Fin 0=>mkNumber Dg (Fin.elim0 i))=Fin.elim0:=by funext i;exact i.elim0
    rw [vv]
    exact (modelEx _ _ _).mpr ha
  change Dg.Has (.neg ((Relation.all (.neg p)).compile Fin.elim0)) at h
  apply (Dg.neg _).mpr
  intro hg
  apply (Dg.neg _).mp h
  apply (Dg.iffDerivation (fun Γ=>PAProofReplay.L2Logic.Arithmetized.Relation.compileAllRename (Γ:=Γ) (.neg p) Fin.elim0 1 (fun i=>i.elim0))).mp
  change Dg.Has (.all0 1 (.neg (p.compile (fun _=>.var 1)))) at hg
  have ve : (Fin.cases (PA.Term.var 1) Fin.elim0 : Fin 1→PA.Term)=(fun _=>.var 1) := by funext i;exact i.cases rfl (fun j=>j.elim0)
  rw [ve];exact hg

theorem reflectedFiniteDerives (n : Nat) : PA.Derives (.all 0 (.ex 1 (haltBody n))) := by
  classical
  apply reflectedGraphDerives
  intro M _ _ B ind
  obtain ⟨t,ht⟩ := Model.fixedInputHalts ind n
  refine ⟨t,?_⟩
  unfold haltPred at1
  rw [eqIfE',twoE,constE,Equations.proj,Equations.zero]
  rw [constE]
  change (if at2 remainingPR (lit n) t=Z then (O:M) else Z)=O
  rw [ite_eq_left ht]

#print axioms haltBodySigma
#print axioms reflectedFiniteDerives
end Aperture.PRA.LiteralDiagonal
