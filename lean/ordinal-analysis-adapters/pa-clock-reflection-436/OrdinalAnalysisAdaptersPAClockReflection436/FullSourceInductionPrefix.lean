import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceGenLocal
import OrdinalAnalysisAdaptersPAClockReflection436.UnifiedSourcePrefix
import OrdinalAnalysisAdaptersPAClockReflection436.SourceLinearReserve
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.Preproof.FullSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Induction PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
private theorem neL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective _ _ e)
private theorem nz3 : (lit 3:M)≠Z:=Equations.nz _
private theorem nz4 : (lit 4:M)≠Z:=Equations.nz _
private theorem bvalid (a b:M)(ha:at1 formHeightPR a≠Z)(hb:at1 formHeightPR b≠Z):at1 formHeightPR (rawImp a b)≠Z:=by
  rw [formImp];exact (bPos _ _).mpr ⟨ha,hb⟩
private theorem uvalid (x a:M)(ha:at1 formHeightPR a≠Z):at1 formHeightPR (rawAll x a)≠Z:=by
  rw [formAll];exact (uPos _).mpr ha
theorem inductionPrefixValid (s:M)(h:VProof (MP.proofM s) (MP.formM s))(tag:F (G (MP.proofM s))=lit 18):
    signedValid (ProperPrefix.outer s)∧signedValid (ProperPrefix.inner s)∧signedValid (ProperPrefix.universal s):=by
  obtain ⟨ha,hg⟩:=acceptedInductionGrounded _ _ (MP.envM s) h tag
  change at1 formHeightPR (ProperPrefix.a s)≠Z at ha
  have a:at1 formHeightPR (rawAll (ProperPrefix.x s) (ProperPrefix.a s))≠Z:=uvalid _ _ ha
  have step:at1 formHeightPR (stepAllM (ProperPrefix.x s) (ProperPrefix.a s))≠Z:=by
    rw [stepAllMExact]
    apply uvalid
    apply bvalid _ _ ha
    exact formSubHeight _ _ (succVarValid _) _ ha
  have iv:at1 formHeightPR (rawImp (stepAllM (ProperPrefix.x s) (ProperPrefix.a s)) (rawAll (ProperPrefix.x s) (ProperPrefix.a s)))≠Z:=bvalid _ _ step a
  refine ⟨(validPos _).mpr ?_,(validPos _).mpr iv,(validPos _).mpr a⟩
  change at1 formHeightPR (axiomRaw (ProperPrefix.x s) (ProperPrefix.a s))≠Z
  unfold axiomRaw
  apply bvalid _ _ _ iv
  unfold instRaw
  exact formSubHeight _ _ (by rw [numeralHeight];exact Equations.nz _) _ ha

theorem prefixEndCap (s:M):resourceBound (ProperPrefix.end1M s)=resourceBound (GroundedMP.frameEnd s)∧
    resourceBound (ProperPrefix.end2M s)=resourceBound (GroundedMP.frameEnd s)∧
    resourceBound (ProperPrefix.end3M s)=resourceBound (GroundedMP.frameEnd s)∧
    resourceBound (ProperPrefix.end4M s)=resourceBound (GroundedMP.frameEnd s):=by
  unfold ProperPrefix.end4M ProperPrefix.end3M ProperPrefix.end2M ProperPrefix.end1M baseLit stepLit
  simp only [resourceCons,rawPos,rawNeg,fstPair,show (Z:M)≠lit 3 from neL 0 3 (by decide),show (O:M)≠lit 3 from neL 1 3 (by decide),ite_false]
  trivial

theorem prefixFields (s d:M):endM (UnifiedSource.leafM (lit 3) s d)=ProperPrefix.endM s∧
    cutM (UnifiedSource.leafM (lit 3) s d)=syntaxBudget d∧accM (UnifiedSource.leafM (lit 3) s d)=Z:=by
  have f:=UnifiedSource.fields (lit 3:M) s d
  rw [f.2.1,f.2.2.2.1,f.2.2.2.2.1]
  unfold UnifiedSource.endOf UnifiedSource.cutOf
  simp only [nz3,show (lit 3:M)≠O from neL 3 1 (by decide),neL 3 2 (by decide),ite_false,ite_true]
  trivial
theorem loopFields (s d:M):endM (UnifiedSource.leafM (lit 4) s d)=Induction.endM s∧
    cutM (UnifiedSource.leafM (lit 4) s d)=syntaxBudget d∧accM (UnifiedSource.leafM (lit 4) s d)=Z:=by
  have f:=UnifiedSource.fields (lit 4:M) s d
  rw [f.2.1,f.2.2.2.1,f.2.2.2.2.1]
  unfold UnifiedSource.endOf UnifiedSource.cutOf
  simp only [nz4,show (lit 4:M)≠O from neL 4 1 (by decide),neL 4 2 (by decide),neL 4 3 (by decide),ite_false,ite_true]
  trivial
theorem frameFields (s d:M):endM (UnifiedSource.leafM Z s d)=GroundedMP.frameEnd s∧cutM (UnifiedSource.leafM Z s d)=syntaxBudget d∧accM (UnifiedSource.leafM Z s d)=Z:=by
  have f:=UnifiedSource.fields (Z:M) s d
  rw [f.2.1,f.2.2.2.1,f.2.2.2.2.1]
  unfold UnifiedSource.endOf UnifiedSource.cutOf
  simp only [show (Z:M)≠lit 2 from neL 0 2 (by decide),ite_false,ite_true]
  trivial

theorem prefixCapBound (s d N:M):coreCap leafCapPR (UnifiedSource.leafM (lit 3) s d)≤ₚN↔
    MacroPrefix.crossBudget d≤ₚN∧crossBudget d≤ₚN∧resourceBound (ProperPrefix.endM s)≤ₚN∧SourceLeaf.envMax (MP.envM (ProperPrefix.frame s))≤ₚN:=by
  rw [oldCoreCapBound]
  · unfold UnifiedSource.endOf UnifiedSource.ownCap
    simp only [nz3,show (lit 3:M)≠O from neL 3 1 (by decide),neL 3 2 (by decide),ite_false,ite_true]
  · intro m;cases m <;> exact neL _ _ (by decide)
  · exact neL 3 10 (by decide)
theorem loopCapBound (s d N:M):coreCap leafCapPR (UnifiedSource.leafM (lit 4) s d)≤ₚN↔
    MacroPrefix.crossBudget d≤ₚN∧crossBudget d≤ₚN∧resourceBound (Induction.endM s)≤ₚN∧Induction.nM s≤ₚN:=by
  rw [oldCoreCapBound]
  · unfold UnifiedSource.endOf UnifiedSource.ownCap
    simp only [nz4,show (lit 4:M)≠O from neL 4 1 (by decide),neL 4 2 (by decide),neL 4 3 (by decide),ite_false,ite_true]
  · intro m;cases m <;> exact neL _ _ (by decide)
  · exact neL 4 10 (by decide)
#print axioms prefixCapBound
end PALogic.Spec.PA.Signed.Preproof.FullSource
