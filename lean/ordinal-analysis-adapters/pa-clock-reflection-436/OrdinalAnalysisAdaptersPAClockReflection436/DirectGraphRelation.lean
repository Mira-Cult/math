import OrdinalAnalysisAdaptersPAClockReflection436.DirectGraphWitness
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace L2Logic.DirectGraph
open Aperture.PRA Aperture.PRA.Packed Aperture.Code Aperture.Bridge
open L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open L2Logic.L2 L2Logic.ACA0.Context
open Aperture.Graded.ArrowFloor.Model
open Aperture.Graded.ArrowFloor.Candidate (modelHolds)
open L2Logic.PredicateMacro (Arg)
open PALogic.Schematic.Numeric (NoMem)
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
def ofRelation : {n:Nat}→Relation n→GraphMacro n
  | _,.check p=>.graph p (fun i=>.var i) (.succ .zero)
  | _,.mem ..=>.graph (.zero:PR 1) (fun _=>.zero) .zero
  | _,.imp p q=>.imp (ofRelation p) (ofRelation q)
  | _,.neg p=>.neg (ofRelation p)
  | _,.all p=>.all (ofRelation p)
theorem ofRelationCompile {n:Nat}(r:Relation n)(hr:NoMem r)(ts:Fin n→PALogic.Spec.PA.Term):
    compile (ofRelation r) ts=r.compile ts := by
  induction r with
  | check p=>rfl
  | mem X p=>exact False.elim hr
  | imp p q ih jh=>rw [ofRelation,compile,Relation.compile,ih hr.1,jh hr.2]
  | neg p ih=>rw [ofRelation,compile,Relation.compile,ih hr]
  | all p ih=>rw [ofRelation,compile,Relation.compile,ih hr]
theorem ofRelationHolds (B:Nat→M→Prop){n:Nat}(r:Relation n)(hr:NoMem r)(xs:Fin n→M):
    holds (ofRelation r) xs ↔ modelHolds B r xs := by
  induction r with
  | check p=>rfl
  | mem X p=>exact False.elim hr
  | imp p q ih jh=>simp only [ofRelation,holds,modelHolds,ih hr.1,jh hr.2]
  | neg p ih=>simp only [ofRelation,holds,modelHolds,ih hr]
  | all p ih=>simp only [ofRelation,holds,modelHolds,ih hr]
#print axioms ofRelationCompile
#print axioms ofRelationHolds
end L2Logic.DirectGraph
