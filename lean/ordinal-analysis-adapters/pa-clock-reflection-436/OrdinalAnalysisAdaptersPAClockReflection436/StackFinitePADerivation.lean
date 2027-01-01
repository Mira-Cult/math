import OrdinalAnalysisAdaptersPAClockReflection436.StackFiniteTermination
import PAHenkinReplay436.PAFullInduction

/-! Actual original PA derivability of every finite-input termination
sentence, via the genuine first-order model argument. This external
proof family does not yet supply primitive-recursive uniform proof
indices or a syntactically Σ1 reflection family. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
namespace Aperture.PRA.LiteralDiagonal
open Aperture.PRA Aperture.PRA.Packed Aperture.Code Aperture.Bridge
open L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open Aperture.Graded.ArrowFloor.Candidate Aperture.Graded.ArrowFloor.Model
open L2Logic.L2 PAProofReplay.L2Logic.ACA0.ArithmeticHenkin
open PALogic.Spec
open scoped Aperture.PRA.Packed

def haltRel (n : Nat) : Relation 0 := .ex (eqF (two remainingPR (constant n) (.proj 0)) .zero)
def haltSentence (n : Nat) : PA.Form := L2Logic.PAOnly.erase ((haltRel n).compile Fin.elim0)

theorem haltRelExact {M : Type} [Ops M] [Aperture.PRA.Model M] (B : Nat→M→Prop) (n : Nat) :
    modelHolds B (haltRel n) Fin.elim0 ↔ ∃ t : M, at2 remainingPR (lit n) t=Z := by
  simp only [haltRel,modelEx,eqModel,twoE,constE,Equations.zero,Equations.proj,Fin.cases_zero]

theorem finiteInputDerives (n : Nat) : PA.Derives (haltSentence n) := by
  unfold haltSentence
  apply L2Logic.PAOnly.diagramComplete
  intro s
  let Dg:=s.diagram
  let : Aperture.PRA.Ops (Number Dg) := numberOps Dg
  let : Aperture.PRA.Model (Number Dg) := numberModel Dg
  have hz := (ZValue Dg).symm
  have hs := fun t=>(succValue Dg t).symm
  apply (relationTruth Dg hz hs (haltRel n) Fin.elim0).mpr
  have ha := Model.fixedInputHalts (fullInduction Dg hz hs) n
  have vv : (fun i:Fin 0=>mkNumber Dg (Fin.elim0 i))=Fin.elim0:=by funext i;exact i.elim0
  rw [vv]
  exact (haltRelExact _ _).mpr ha

#print axioms finiteInputDerives
end Aperture.PRA.LiteralDiagonal
