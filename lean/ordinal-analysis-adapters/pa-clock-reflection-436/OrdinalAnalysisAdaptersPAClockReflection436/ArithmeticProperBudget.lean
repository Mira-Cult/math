import OrdinalAnalysisAdaptersPAClockReflection436.ArithmeticProperEntry
import OrdinalAnalysisAdaptersPAClockReflection436.SourceMacroBudget
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.Arithmetic.Proper
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Arithmetic PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]

theorem frameEntryBudget (s D:M)(h:VProof (MP.proofM s) (MP.formM s))(hd:G (MP.proofM s)≤ₚD):
    triple (arithCount (frameEntry s))≤ₚMacroPrefix.crossBudget D:=by
  have q:=MacroPrefix.sourceLogicalSize (MP.proofM s) (MP.formM s) (MP.envM s) D h hd
  have hv:=((vFormIff _).mp (proofRead h).2.2).2
  rw [show ground (G (MP.formM s)) (MP.envM s)=groundRange (S (G (MP.formM s))) (G (MP.formM s)) (MP.envM s) from rfl,
      groundRangeSize _ _ hv,←frameEntryCount s h] at q
  have width:MacroPrefix.sourceSizeBound D≤ₚMacroPrefix.widthBudget D:=by
    rw [MacroPrefix.widthBudgetExact]
    exact leTrans (leParts _ _) (leTrans (leStep _) (leParts _ _))
  rw [MacroPrefix.crossBudgetExact]
  exact leTrans (tripleMono (leTrans q width)) (leStep _)

theorem frameEntryPaid (s D k:M)(h:VProof (MP.proofM s) (MP.formM s))(hd:G (MP.proofM s)≤ₚD)
    (bound:MacroPrefix.crossBudget D≤ₚk):
    ReceiptInfo (entryReceipt s) (at1 SourceLeaf.frameRankPR s)
      (appendM (at1 rankPR (frameEntry s)) (consN Z Z)) k:=
  entryPaid _ _ (leTrans (frameEntryBudget _ _ h hd) bound)

#print axioms frameEntryBudget
#print axioms frameEntryPaid
end PALogic.Spec.PA.Signed.Arithmetic.Proper
