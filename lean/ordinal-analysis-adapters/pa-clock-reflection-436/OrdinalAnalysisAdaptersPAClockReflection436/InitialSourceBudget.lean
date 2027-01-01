import OrdinalAnalysisAdaptersPAClockReflection436.InitialEncodedSeed
import OrdinalAnalysisAdaptersPAClockReflection436.SourceMacroBudget
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.Preproof.InitialSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown.Dynamic
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof PALogic.Spec.PA.Signed.Preproof.UnifiedSource
open PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax.SigmaReceipt PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open PALogic.Spec.PA.Certificate.NumericalCheck PALogic.Spec.PA.Certificate.NumericalCheck.Model
open OrdinalAnalysis.PAReflection
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

/-- Literal common-source initial reserve: the original MP cross-reserve
is already in sideBoundPR; include the exact finite logical-size
reserve for all source macro/arith leaves, 4, and any further fixed
concrete leaf reserve supplied by the source registry. -/
def fullExtraPR (d:FamilySourceData)(extra:PR 1):PR 1:=
  normMaxPR (one MacroPrefix.crossBudgetPR (proofBudgetPR d)) (normMaxPR (constant 4) extra)

theorem fullExtraExact (d:FamilySourceData)(extra:PR 1)(q:M):
    at1 (fullExtraPR d extra) q=normMax (MacroPrefix.crossBudget (proofBudget d q)) (normMax (lit 4) (at1 extra q)):=by
  unfold fullExtraPR at1;rw [normMaxExact,normMaxExact,oneE,constE];rfl

theorem fullSideBound (d:FamilySourceData)(extra:PR 1)(q:M):
    MacroPrefix.crossBudget (proofBudget d q)≤ₚsideBound d (fullExtraPR d extra) q∧
    lit 4≤ₚsideBound d (fullExtraPR d extra) q∧at1 extra q≤ₚsideBound d (fullExtraPR d extra) q:=by
  have b:=(sideBounds d (fullExtraPR d extra) q).2.2.2.1
  rw [fullExtraExact,normMaxLe,normMaxLe] at b
  exact ⟨b.1,b.2.1,b.2.2⟩

/-- The old common family0 guard, all original code checks and
the fixed marker absence requirements hold on the actual input
accepted by the original PA checker. -/
theorem guardFromAccepted (d:FamilySourceData)(extra:PR 1)(hd:d.Valid)(f c s n:M)
    (hs:at3 syntaxPR f Z s=O)(hf:at1 freeOnlyPR (G f)=O)(hc:VProof c (at1 sentencePR f)):
    Guard0 (initialFrame d extra (sourceInput f c s n)) (proofBudget d (sourceInput f c s n)):=
  initialFrameGuardData d extra hd f c s n hs hf hc

theorem rootFromAccepted (d:FamilySourceData)(extra:PR 1)(hd:d.Valid)(f c s n:M)
    (hs:at3 syntaxPR f Z s=O)(hf:at1 freeOnlyPR (G f)=O)(hc:VProof c (at1 sentencePR f)):
    let q:=sourceInput f c s n
    properCore leafCheckPR (sourceRoot d extra q)∧
      coreCap leafCapPR (sourceRoot d extra q)≤ₚsideBound d extra q:=by
  dsimp only
  have g:=guardFromAccepted d extra hd f c s n hs hf hc
  have h:properCore leafCheckPR (sourceRoot d extra (sourceInput f c s n)):=by
    rw [sourceRootExact];exact leafProper _ _ _ (.inl ⟨rfl,g⟩)
  exact ⟨h,sourceRootCap _ _ _ h⟩

#print axioms fullSideBound
#print axioms rootFromAccepted
end PALogic.Spec.PA.Signed.Preproof.InitialSource
