import OrdinalAnalysisAdaptersPAClockReflection436.InitialFullSourceRoot
import OrdinalAnalysisAdaptersPAClockReflection436.CompleteSourceCongruence
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
namespace PALogic.Spec.PA.Signed.Preproof.InitialSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax.SigmaReceipt PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open PALogic.Spec.PA.Certificate.NumericalCheck PALogic.Spec.PA.Certificate.NumericalCheck.Model
open OrdinalAnalysis.PAReflection
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]

/-- Source root construction for the final expanded checker, retaining
the exact original literal formula and static cap under paired-family
extension. The expansion admits all old leaves and agrees on their
entire embedded resource bound. -/
theorem completeRootFromAccepted (d:FamilySourceData)(extra:PR 1)(hd:d.Valid)(f c s n:M)
    (hs:at3 syntaxPR f Z s=O)(hf:at1 freeOnlyPR (G f)=O)(hc:VProof c (at1 sentencePR f)):
    let q:=sourceInput f c s n
    let e:=fullExtraPR d extra
    properCore CompleteSource.leafCheckPR (sourceRoot d e q)∧
      coreCap CompleteSource.leafCapPR (sourceRoot d e q)≤ₚsideBound d e q∧
      lit 4≤ₚsideBound d e q:=by
  dsimp only
  let q:=sourceInput f c s n
  let e:=fullExtraPR d extra
  have h:=fullRootFromAccepted d extra hd f c s n hs hf hc
  dsimp only at h
  refine ⟨CompleteSource.oldCore _ h.1,?_,(fullSideBound d extra q).2.1⟩
  rw [←coreCapCongrOnProper FullSource.leafCheckPR FullSource.leafCapPR CompleteSource.leafCapPR CompleteSource.oldCapEqual _ h.1]
  exact h.2
#print axioms completeRootFromAccepted
end PALogic.Spec.PA.Signed.Preproof.InitialSource
