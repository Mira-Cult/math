import OrdinalAnalysisAdaptersPAClockReflection436.InitialRootFrame
import OrdinalAnalysisAdaptersPAClockReflection436.InitialElimination
import OrdinalAnalysisAdaptersPAClockReflection436.UnifiedSourceAdmission
import OrdinalAnalysisAdaptersPAClockReflection436.UnifiedSourceCapRead
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.Preproof.InitialSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof PALogic.Spec.PA.Signed.Preproof.UnifiedSource
open PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax.SigmaReceipt PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open PALogic.Spec.PA.Certificate.NumericalCheck PALogic.Spec.PA.Certificate.NumericalCheck.Model
open OrdinalAnalysis.PAReflection
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

def sourceRootPR (d:FamilySourceData)(extra:PR 1):PR 1:=
  UnifiedSource.leafNode .zero (initialFramePR d extra) (proofBudgetPR d)
def sourceRoot (d:FamilySourceData)(extra:PR 1)(q:M):M:=at1 (sourceRootPR d extra) q
theorem sourceRootExact (d:FamilySourceData)(extra:PR 1)(q:M):
    sourceRoot d extra q=leafM Z (initialFrame d extra q) (proofBudget d q):=by
  unfold sourceRoot sourceRootPR at1
  rw [leafNodeRead,Equations.zero,leafRead]
  rfl

def sourceCutFreePR (d:FamilySourceData)(extra:PR 1):PR 1:=one eliminateAllPR (sourceRootPR d extra)
def sourceCutFree (d:FamilySourceData)(extra:PR 1)(q:M):M:=at1 (sourceCutFreePR d extra) q
theorem sourceCutFreeExact (d:FamilySourceData)(extra:PR 1)(q:M):
    sourceCutFree d extra q=eliminateAll (sourceRoot d extra q):=by
  unfold sourceCutFree sourceCutFreePR at1
  rw [oneE];rfl

theorem sourceRootFields (d:FamilySourceData)(extra:PR 1)(q:M):
    let p:=sourceRoot d extra q
    at1 tag p=lit 7∧endM p=consN (goalStart (at1 qFormPR q)) (absentRangeM (sideBound d extra q))∧
    ordM p=at1 SourceLeaf.frameRankPR (initialFrame d extra q)∧
    cutM p=syntaxBudget (proofBudget d q)∧accM p=Z∧
    SourceLeaf.familyM p=Z∧SourceLeaf.stateM p=initialFrame d extra q∧SourceLeaf.budgetM p=proofBudget d q:=by
  dsimp only
  rw [sourceRootExact]
  have f:=fields (Z:M) (initialFrame d extra q) (proofBudget d q)
  unfold endOf ordOf cutOf at f
  simp only [ite_eq_left rfl,ite_eq_right (show (Z:M)≠lit 2 from fun e=>Equations.nz _ e.symm),initialFrameEnd] at f
  exact f

theorem sourceRootCap (d:FamilySourceData)(extra:PR 1)(q:M)(h:properCore leafCheckPR (sourceRoot d extra q)):
    coreCap leafCapPR (sourceRoot d extra q)≤ₚsideBound d extra q:=by
  have f:=sourceRootFields d extra q
  have b:=sideBounds d extra q
  have m:resourceBound (endM (sourceRoot d extra q))≤ₚsideBound d extra q:=by
    rw [f.2.1,resourceCons,goalStart,rawPos,fstPair,ite_eq_right (show (Z:M)≠lit 3 from fun e=>Equations.nz _ e.symm)]
    exact leTrans (absentRangeBound _) ((normMaxLe _ _ _).mpr ⟨b.2.2.2.2,leR _⟩)
  rw [capSource leafCapPR leafCheckPR _ h f.1]
  refine (normMaxLe _ _ _).mpr ⟨m,?_⟩
  change leafCap (sourceRoot d extra q)≤ₚ_
  rw [sourceRootExact,capBound]
  have e: endOf (Z:M) (initialFrame d extra q)=endM (sourceRoot d extra q):=by
    rw [sourceRootExact];exact (fields _ _ _).2.1.symm
  rw [e,ownCap,ite_eq_left rfl,(initialFrameFields d extra q).2.2.1,SourceLeaf.envMaxZero]
  exact ⟨b.1,m,leZ _⟩

/-- The checked source frame is wrapped with exactly its cut degree
many literal E nodes. No cut-free derivation is guessed or enumerated. -/
theorem sourceCutFreeFields (d:FamilySourceData)(extra:PR 1)(q:M)
    (g:Guard0 (initialFrame d extra q) (proofBudget d q)):
    let p:=sourceCutFree d extra q
    properCore leafCheckPR p∧
    endM p=consN (goalStart (at1 qFormPR q)) (absentRangeM (sideBound d extra q))∧
    ordM p=rankTower (syntaxBudget (proofBudget d q)) (at1 SourceLeaf.frameRankPR (initialFrame d extra q))∧
    cutM p=Z∧coreCap leafCapPR p≤ₚsideBound d extra q:=by
  dsimp only
  have h:properCore leafCheckPR (sourceRoot d extra q):=by
    rw [sourceRootExact];exact leafProper _ _ _ (.inl ⟨rfl,g⟩)
  have f:=sourceRootFields d extra q
  have e:=eliminateAllFields leafCheckPR _ h
  rw [sourceCutFreeExact]
  rw [f.2.1,f.2.2.2.1,f.2.2.1] at e
  exact ⟨e.1,e.2.1,e.2.2.1,e.2.2.2,eliminateAllCap _ _ _ _ h (sourceRootCap _ _ _ h)⟩

theorem sourceCutFreeRoster (d:FamilySourceData)(extra:PR 1)(q:M)
    (g:Guard0 (initialFrame d extra q) (proofBudget d q))(a:M)
    (ha:member a (endM (sourceCutFree d extra q))):a=goalStart (at1 qFormPR q)∨F a=lit 3:=by
  rw [(sourceCutFreeFields d extra q g).2.1,memberCons] at ha
  rcases ha with h|h
  · exact .inl h.symm
  · exact .inr (absentRangeOnly _ _ h)

#print axioms sourceRootCap
#print axioms sourceCutFreeFields
#print axioms sourceCutFreeRoster
end PALogic.Spec.PA.Signed.Preproof.InitialSource
