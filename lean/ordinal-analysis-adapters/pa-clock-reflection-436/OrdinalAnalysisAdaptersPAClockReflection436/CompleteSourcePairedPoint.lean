import OrdinalAnalysisAdaptersPAClockReflection436.CompleteSourcePairedDispatch
import OrdinalAnalysisAdaptersPAClockReflection436.PairedProperPoint
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
namespace PALogic.Spec.PA.Signed.Preproof.CompleteSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Signed.MacroPrefix
open Aperture.PRA.LiteralDiagonal.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]

/-- The paired internal source family is an instance of the reusable
proper paired-reduction contract. The literal immutable budget is the
same two actual source budgets used by the installed checker. -/
theorem pairedWrapper : PairedProper.WrapperContract (M:=M) leafCheckPR leafCapPR pairedNodeM
    (fun d=>normMax (MacroPrefix.crossBudget d) (crossBudget d)) := by
  refine ⟨pairedProper,?_,?_⟩
  · intro s d
    have f:=pairedFields s d
    exact ⟨f.2.1,f.2.2.1,f.2.2.2.1,f.2.2.2.2.1⟩
  · intro s d N
    rw [pairedCoreCapBound,normMaxLe]
    exact ⟨fun ⟨a,b,c⟩=>⟨⟨a,b⟩,c⟩,fun ⟨⟨a,b⟩,c⟩=>⟨a,b,c⟩⟩

theorem pairedPoint (grow:PR 1)(gg:GrowLaw (M:=M) grow)(s i d:M)(h:PairedProper.Valid s):
    let p:=pairedNodeM s d
    localPoint leafCheckPR leafCapPR grow p i
      (resultM (at2 rulePR p i) (at2 predPR p i) (at2 receiptPR p i))
      (resultM (at2 rulePR p Z) (at2 predPR p Z) (at2 receiptPR p Z)):=by
  dsimp only
  have a:=pairedResult s i d
  have b:=pairedResult s Z d
  dsimp only at a b
  rw [a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2]
  exact PairedProper.wrappedPoint leafCheckPR leafCapPR grow pairedNodeM
    (fun d=>normMax (MacroPrefix.crossBudget d) (crossBudget d)) pairedWrapper gg s i d h
#print axioms pairedPoint
end PALogic.Spec.PA.Signed.Preproof.CompleteSource
