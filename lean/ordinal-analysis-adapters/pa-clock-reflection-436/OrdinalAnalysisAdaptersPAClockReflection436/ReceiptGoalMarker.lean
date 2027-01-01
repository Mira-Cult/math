import OrdinalAnalysisAdaptersPAClockReflection436.GraphFalseReady
import OrdinalAnalysisAdaptersPAClockReflection436.TemplateInstantiation
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open PALogic.PRRepresentation
open PALogic.Spec.PA.NumericSyntax.SigmaReceipt
open Aperture.Graded.ArrowFloor.Candidate Aperture.Graded.ArrowFloor.Model
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
variable {M:Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]
attribute [local irreducible] verifyPR

/-- The original receipt-family graph program: slots z,n,f. -/
def goalGraphPR : PR 3 := .comp verifyPR (args3 (.proj 2)
    (packTwoPR (.proj 1) (one first (.proj 0))) (one second (.proj 0)))
def goalN : Nat := bound (fun _ : Fin 1=>.var 0) .zero
def goalZ : Nat := bound (Fin.cases (.var goalN) (fun _ : Fin 1=>.var 0)) .zero
def goalArgs : Fin 3→Term:=Fin.cases (.var goalZ) (Fin.cases (.var goalN) (fun _=>.var 0))
def goalGraph : Form := compile goalGraphPR goalArgs (.num 1)
theorem goalShape : templatePA=.all goalN (.ex goalZ goalGraph):=by
  unfold templatePA templateL2 receiptFamily goalN goalZ goalGraph goalGraphPR goalArgs
  simp only [L2Logic.Arithmetized.Relation.ex,L2Logic.Arithmetized.Relation.compile,L2Logic.PAOnly.erase,L2Logic.PAOnly.eraseOfPA]
  rfl
theorem goalNExact : goalN=12:=by decide
theorem goalZExact : goalZ=13:=by decide
def goalPlan : Plan true goalGraph := (compileFalse goalGraphPR goalArgs (.num 1)).plan
def goalRows : List Row:=rows goalPlan 0
def goalWeight : Nat:=formWeight goalGraph+4

def goalEnv (f n z:M):M:=put goalZ z (put goalN n (put 0 f Z))
theorem goalArgsExact (f n z:M): (fun i=>val (goalArgs i) (goalEnv f n z))=push z (push n (push f Fin.elim0)):=by
  unfold goalArgs
  funext i
  refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>Fin.cases ?_ (fun l=>l.elim0) k) j) i
  · exact valPutSame _ _ _
  · unfold goalEnv
    simp only [Fin.cases_succ,Fin.cases_zero]
    rw [valPutFresh _ _ _ _ (by rw [goalNExact,goalZExact];decide),valPutSame];rfl
  · unfold goalEnv
    simp only [Fin.cases_succ,Fin.cases_zero]
    rw [valPutFresh _ _ _ _ (by rw [goalZExact];decide),valPutFresh _ _ _ _ (by rw [goalNExact];decide),valPutSame];rfl
theorem goalEval (f n z:M):eval goalGraphPR (fun i=>val (goalArgs i) (goalEnv f n z))=
    at3 verifyPR f (packTwoM n (F z)) (G z):=by
  rw [goalArgsExact]
  unfold goalGraphPR
  rw [Equations.comp]
  have eq:(fun i=>eval (args3 (.proj (2:Fin 3)) (packTwoPR (.proj (1:Fin 3)) (one first (.proj 0))) (one second (.proj 0)) i) (push z (push n (push f Fin.elim0))))=push f (push (packTwoM n (F z)) (push (G z) Fin.elim0)):=by
    funext i
    refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>Fin.cases ?_ (fun l=>l.elim0) k) j) i <;>
      simp only [args3,args2,Fin.cases_zero,Fin.cases_succ,constE,packTwoExact,oneE,Equations.proj,fE,gE] <;> rfl
  rw [eq];rfl
theorem goalMarkerBad (f n z:M)(h:at3 verifyPR f (packTwoM n (F z)) (G z)≠O):
    Bad goalPlan (goalEnv f n z):=by
  apply compiledFalse
  rw [goalEval,termValue]
  exact h

theorem goalMarkerGuard (f n z:M)(h:at3 verifyPR f (packTwoM n (F z)) (G z)≠O):
    at1 (markGuardPR goalRows) (mark (row goalPlan 0) (goalEnv f n z))=O:=by
  unfold goalRows
  have nd:((rows goalPlan 0).map Row.label).Nodup:=by rw [rowLabels];exact List.nodup_range'
  exact (markGuardAt _ nd _ (rootMem _ _) _).mpr (goalMarkerBad _ _ _ h)

#print axioms goalShape
#print axioms goalMarkerGuard
end PALogic.Spec.PA.Signed.FalsePlan
