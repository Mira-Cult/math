import OrdinalAnalysisAdaptersPAClockReflection436.InitialCutFreeRoot
import OrdinalAnalysisAdaptersPAClockReflection436.MarkerCoverageStep
import OrdinalAnalysisAdaptersPAClockReflection436.ReadySourceExecutor
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.Preproof.InitialSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown Aperture.PRA.LiteralDiagonal.StepDown.Dynamic
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof PALogic.Spec.PA.Signed.Preproof.UnifiedSource
open PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

/-- Actual proper source code, marker roster, carried cap and the original
receipt-family key. Later transitions need no unbounded external oracle. -/
def encodedSeedPR (d:FamilySourceData)(extra:PR 1):PR 1:=
  pair (sourceCutFreePR d extra) (pair (two initialRosterPR qFormPR qIndexPR)
    (pair (sideBoundPR d extra) (pair qFormPR qIndexPR)))
def encodedSeed (d:FamilySourceData)(extra:PR 1)(q:M):M:=at1 (encodedSeedPR d extra) q

theorem encodedSeedExact (d:FamilySourceData)(extra:PR 1)(q:M):
    encodedSeed d extra q=pairN (sourceCutFree d extra q)
      (pairN (initialRoster (at1 qFormPR q) (at1 qIndexPR q))
        (pairN (sideBound d extra q) (pairN (at1 qFormPR q) (at1 qIndexPR q)))):=by
  unfold encodedSeed encodedSeedPR at1
  simp only [pairE,twoE,initialRosterExact];rfl

def seedRankPR :PR 1:=one ordP first
def seedResourcePR :PR 1:=one first (one second (one second (.proj 0)))
def seedRosterPR :PR 1:=one first second
def seedGoalPR :PR 1:=one second (one second second)

theorem encodedSeedRead (d:FamilySourceData)(extra:PR 1)(q:M):
    F (encodedSeed d extra q)=sourceCutFree d extra q∧
    at1 seedRankPR (encodedSeed d extra q)=ordM (sourceCutFree d extra q)∧
    at1 seedResourcePR (encodedSeed d extra q)=sideBound d extra q∧
    at1 seedRosterPR (encodedSeed d extra q)=initialRoster (at1 qFormPR q) (at1 qIndexPR q)∧
    at1 seedGoalPR (encodedSeed d extra q)=pairN (at1 qFormPR q) (at1 qIndexPR q):=by
  rw [encodedSeedExact]
  unfold seedRankPR seedResourcePR seedRosterPR seedGoalPR at1
  simp only [oneE,fE,gE,fstPair,sndPair,Equations.proj]
  change _ ∧ _ ∧ F (G (G (pairN _ (pairN _ (pairN _ _)))))=sideBound d extra q ∧
    F (G (pairN _ (pairN _ (pairN _ _))))=_ ∧ G (G (G (pairN _ (pairN _ (pairN _ _)))))=_
  simp only [fstPair,sndPair,true_and,and_true]
  change ordM (F (pairN (sourceCutFree d extra q) _))=ordM (sourceCutFree d extra q)
  rw [fstPair]

/-- Exact seed coverage, core cap and inflation validity for the actual
initial cut-free state. The only deferred premise is the source family
admission Guard0, not any marker or termination assumption. -/
theorem encodedSeedValid (d:FamilySourceData)(extra:PR 1)(q:M)
    (g:Guard0 (initialFrame d extra q) (proofBudget d q)):
    let p:=F (encodedSeed d extra q)
    let n:=at1 seedResourcePR (encodedSeed d extra q)
    let w:=at1 seedRosterPR (encodedSeed d extra q)
    let key:=at1 seedGoalPR (encodedSeed d extra q)
    properCore leafCheckPR p∧cutM p=Z∧coreCap leafCapPR p≤ₚn∧
      at2 coveragePR (endM p) (candidateKey key w n (endM p))=O∧
      validM (inflationRank (at1 seedRankPR (encodedSeed d extra q)))=O:=by
  dsimp only
  have rd:=encodedSeedRead d extra q
  rw [rd.1,rd.2.1,rd.2.2.1,rd.2.2.2.1,rd.2.2.2.2]
  have h:=sourceCutFreeFields d extra q g
  have b:=sideBounds d extra q
  refine ⟨h.1,h.2.2.2.1,h.2.2.2.2,?_,?_⟩
  · exact coverageSeed _ _ _ _ b.2.1 b.2.2.1 (sourceCutFreeRoster _ _ _ g)
  · unfold inflationRank inflationExponent
    exact singletonValid _ (singletonValid _ (properCoreFields _ _ h.1).1)

#print axioms encodedSeedRead
#print axioms encodedSeedValid
end PALogic.Spec.PA.Signed.Preproof.InitialSource
