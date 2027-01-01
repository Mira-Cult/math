import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceCapRead
import OrdinalAnalysisAdaptersPAClockReflection436.UnifiedSourceGen
import OrdinalAnalysisAdaptersPAClockReflection436.ProperLocalPoint
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.Preproof.FullSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Signed.MacroPrefix
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

theorem frame0CapBound (s d N:M):coreCap leafCapPR (UnifiedSource.leafM Z s d)≤ₚN↔
    MacroPrefix.crossBudget d≤ₚN∧crossBudget d≤ₚN∧resourceBound (GroundedMP.frameEnd s)≤ₚN∧SourceLeaf.envMax (MP.envM s)≤ₚN:=by
  rw [oldCoreCapBound]
  · unfold UnifiedSource.endOf UnifiedSource.ownCap
    rw [ite_eq_left rfl,ite_eq_left rfl]
  · intro m;cases m <;> first | exact nL 0 5 (by decide) | exact nL 0 6 (by decide) | exact nL 0 7 (by decide) | exact nL 0 8 (by decide) | exact nL 0 9 (by decide)
  · exact nL 0 10 (by decide)

theorem genShape (s i d:M)(h:UnifiedSource.Guard0 s d)(tag:F (G (MP.proofM s))=lit 1):
    ruleShape (UnifiedSource.leafM Z s d) i (NormalizedGen.ruleM s i):=by
  let x:=sourceField 0 (MP.proofM s)
  let a:=groundExcept (G (sourceField 1 (MP.proofM s))) (MP.envM s) x
  let A:=rawPos (rawAll x a)
  let B:=rawPos (instRaw x a i)
  have loc:=NormalizedGen.localRule s i h.1 tag
  change NormalizedGen.ruleM s i=NormalizedIdentity.viewM (lit 3) A i B∧member A (GroundedMP.frameEnd s)∧_ at loc
  rw [loc.1]
  have r:NormalizedIdentity.viewM (lit 3) A i B=ruleViewM (lit 3) A i B:=rfl
  rw [r]
  unfold ruleShape
  dsimp only
  have fields:=ruleViewFields (lit 3:M) A i B
  rw [fields.1,fields.2.1,fields.2.2.1,fields.2.2.2]
  simp only [show (lit 3:M)≠Z from Equations.nz _,nL 3 7 (by decide),nL 3 6 (by decide),show (lit 3:M)≠O from nL 3 1 (by decide),nL 3 2 (by decide),ite_false,ite_true]
  have formV: VForm (sourceField 1 (MP.proofM s)):=(acceptedGenGrounded _ _ (MP.envM s) i h.1 tag).1
  have aV:at1 formHeightPR a≠Z:=groundExceptValid _ _ _ ((vFormIff _).mp formV).2 _
  have av:signedValid A:=(validPos _).mpr (by change at1 formHeightPR (rawAll x a)≠Z;rw [formAll];exact (uPos _).mpr aV)
  have principalView:∀ j:M,principalM A j=PALogic.Spec.PA.Signed.pv 3 (rawPos (instRaw x a j)) Z:=fun j=>principalAllPos _ _ _
  have vt:viewTag A Z=lit 3:=by rw [viewTag,principalView,PALogic.Spec.PA.Signed.pv,fstPair]
  have vb:viewLeft A i=B:=by rw [viewLeft,principalView,PALogic.Spec.PA.Signed.pv,sndPair,fstPair]
  refine ⟨⟨?_,?_,?_⟩,True.intro,?_⟩
  · rw [fields.2.1];exact av
  · rw [fields.2.1,UnifiedSource.frameEnd];exact loc.2.1
  · rw [fields.2.1,fields.1];exact vt
  · exact vb.symm

theorem genStable (s i j d:M)(h:UnifiedSource.Guard0 s d)(tag:F (G (MP.proofM s))=lit 1):
    stableRule (NormalizedGen.ruleM s i) (NormalizedGen.ruleM s j):=by
  rw [(NormalizedGen.localRule s i h.1 tag).1,(NormalizedGen.localRule s j h.1 tag).1]
  unfold stableRule NormalizedIdentity.viewM rtag rprincipal rwitness rbranch
  simp only [fstPair,sndPair,nL 3 4 (by decide),nL 3 2 (by decide),nL 3 5 (by decide),false_or,false_implies,true_and]
  exact ⟨fun _ _=>True.intro,True.intro⟩

theorem genFullCap (s i d N:M)(h:UnifiedSource.Guard0 s d)(tag:F (G (MP.proofM s))=lit 1)
    (hp:coreCap leafCapPR (UnifiedSource.leafM Z s d)≤ₚN)(hi:i≤ₚN):
    coreCap leafCapPR (UnifiedSource.leafM Z (NormalizedGen.nextM s i) d)≤ₚN:=by
  have b:=(frame0CapBound s d N).mp hp
  have raw:UnifiedSource.leafCap (UnifiedSource.leafM Z s d)≤ₚN:=by
    apply (UnifiedSource.capBound Z s d N).mpr
    refine ⟨b.2.1,?_,?_⟩
    · unfold UnifiedSource.endOf;rw [ite_eq_left rfl];exact b.2.2.1
    · unfold UnifiedSource.ownCap;rw [ite_eq_left rfl];exact b.2.2.2
  have child:=(UnifiedSource.capBound Z _ d N).mp (UnifiedSource.genCap s i d N h tag raw hi)
  apply (frame0CapBound _ _ _).mpr
  unfold UnifiedSource.endOf UnifiedSource.ownCap at child
  rw [ite_eq_left rfl,ite_eq_left rfl] at child
  exact ⟨b.1,child.1,child.2.1,child.2.2⟩

#print axioms genShape
#print axioms genStable
#print axioms genFullCap
end PALogic.Spec.PA.Signed.Preproof.FullSource
