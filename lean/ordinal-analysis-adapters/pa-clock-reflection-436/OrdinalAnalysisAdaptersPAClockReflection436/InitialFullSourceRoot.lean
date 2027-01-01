import OrdinalAnalysisAdaptersPAClockReflection436.InitialSourceBudget
import OrdinalAnalysisAdaptersPAClockReflection436.InitialMarkerReady
import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceLeafRead
import OrdinalAnalysisAdaptersPAClockReflection436.SourceLeafCapCore
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.Preproof.InitialSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown.Dynamic
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax.SigmaReceipt PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open PALogic.Spec.PA.Certificate.NumericalCheck PALogic.Spec.PA.Certificate.NumericalCheck.Model
open OrdinalAnalysis.PAReflection
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

theorem fullRootLeafCap (d:FamilySourceData)(extra:PR 1)(q:M):
    at1 FullSource.leafCapPR (sourceRoot d extra q)=
      normMax (MacroPrefix.crossBudget (proofBudget d q))
        (normMax (crossBudget (proofBudget d q)) (at1 UnifiedSource.leafCapPR (sourceRoot d extra q))):=by
  have f:=sourceRootFields d extra q
  unfold FullSource.leafCapPR at1
  simp only [normMaxExact,oneE,crossBudgetExact]
  rw [FullSource.macroChoiceOther]
  · rw [eqIfE',constE]
    change normMax (MacroPrefix.crossBudget (SourceLeaf.budgetM (sourceRoot d extra q)))
      (normMax (crossBudget (SourceLeaf.budgetM (sourceRoot d extra q)))
        (if SourceLeaf.familyM (sourceRoot d extra q)=lit 10 then _ else at1 UnifiedSource.leafCapPR (sourceRoot d extra q)))=_
    rw [f.2.2.2.2.2.1,f.2.2.2.2.2.2.2,ite_eq_right (show (Z:M)≠lit 10 from fun e=>Equations.nz _ e.symm)]
    rfl
  · intro m
    change SourceLeaf.familyM (sourceRoot d extra q)≠lit (FullSource.macroIndex m)
    rw [f.2.2.2.2.2.1]
    cases m <;> exact fun e=>Equations.nz _ e.symm

/-- Actual macro+arithmetic+old common source checker initial root.
Its recursive cap includes the newly added fixed macro reserve. -/
theorem fullRootFromAccepted (d:FamilySourceData)(extra:PR 1)(hd:d.Valid)(f c s n:M)
    (hs:at3 syntaxPR f Z s=O)(hf:at1 freeOnlyPR (G f)=O)(hc:VProof c (at1 sentencePR f)):
    let q:=sourceInput f c s n
    let e:=fullExtraPR d extra
    properCore FullSource.leafCheckPR (sourceRoot d e q)∧
      coreCap FullSource.leafCapPR (sourceRoot d e q)≤ₚsideBound d e q:=by
  dsimp only
  let q:=sourceInput f c s n
  let e:=fullExtraPR d extra
  let p:=sourceRoot d e q
  have h:=rootFromAccepted d e hd f c s n hs hf hc
  have t:= (sourceRootFields d e q).1
  refine ⟨FullSource.oldCore _ h.1,?_⟩
  have b:=(sourceCoreCapBound UnifiedSource.leafCapPR p _ t).mp h.2
  apply (sourceCoreCapBound FullSource.leafCapPR p _ t).mpr
  refine ⟨b.1,?_⟩
  unfold p;rw [fullRootLeafCap]
  exact (normMaxLe _ _ _).mpr ⟨(fullSideBound d extra q).1,
    (normMaxLe _ _ _).mpr ⟨(sideBounds d e q).1,b.2⟩⟩

theorem fullInitialReady (L:CoreLeafOps)(d:FamilySourceData)(extra weight:PR 1)(hd:d.Valid)(f c s n:M)
    (hs:at3 syntaxPR f Z s=O)(hf:at1 freeOnlyPR (G f)=O)(hc:VProof c (at1 sentencePR f)):
    let q:=sourceInput f c s n
    let C:=initializedCode L FullSource.leafCheckPR FullSource.leafCapPR d (fullExtraPR d extra) weight
    at2 C.guard (at1 C.seed q) q=O∧validM (inflationRank (at1 C.rank (at1 C.seed q)))=O:=by
  dsimp only
  have h:=fullRootFromAccepted d extra hd f c s n hs hf hc
  exact initializedSeed _ _ _ _ _ _ _ h.1 h.2 (fullSideBound d extra _).2.1

#print axioms fullRootFromAccepted
#print axioms fullInitialReady
end PALogic.Spec.PA.Signed.Preproof.InitialSource
