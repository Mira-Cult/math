import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceMPMeta
import OrdinalAnalysisAdaptersPAClockReflection436.LoopEndResource
import OrdinalAnalysisAdaptersPAClockReflection436.LoopStateResource
import OrdinalAnalysisAdaptersPAClockReflection436.LoopIdentityReply
import OrdinalAnalysisAdaptersPAClockReflection436.SourcePaddingCap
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
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)
open Induction in
theorem oldCap4 (s d N:M):
    coreCap leafCapPR (UnifiedSource.leafM (lit 4) s d)≤ₚN↔MacroPrefix.crossBudget d≤ₚN∧crossBudget d≤ₚN∧
      resourceBound (Induction.endM s)≤ₚN∧nM s≤ₚN:=by
  apply Iff.trans (oldCoreCapBound (lit 4) s d N _ _)
  · unfold UnifiedSource.endOf UnifiedSource.ownCap
    simp [show (lit 4:M)≠Z from Equations.nz _,show (lit 4:M)≠O from nL 4 1 (by decide),nL 4 2 (by decide),nL 4 3 (by decide)]
  · intro m;cases m <;> first | exact nL 4 5 (by decide) | exact nL 4 6 (by decide) | exact nL 4 7 (by decide) | exact nL 4 8 (by decide) | exact nL 4 9 (by decide)
  · exact nL 4 10 (by decide)

open Induction in
theorem loopWrappedCap (p i d N:M)(h:ProperLoop.SourceGuard p d)
    (old:coreCap leafCapPR (UnifiedSource.leafM (lit 4) p d)≤ₚN):
    coreCap leafCapPR (UnifiedSource.wrappedLoop (nextM p i) d)≤ₚN:=by
  have cap:=(oldCap4 p d N).mp old
  have endCap:resourceBound (Induction.endM (nextM p i))≤ₚN:=by rw [loopEndCap p i d h];exact cap.2.2.1
  rcases ProperLoop.ordinarySourceGuard p i d h with ⟨t,hi⟩|hs
  · unfold UnifiedSource.wrappedLoop;rw [ite_eq_left t]
    apply (oldCap2 _ d N).mpr
    have endEq:NormalizedIdentity.endM (NormalizedIdentity.normalM (innerM (nextM p i)))=Induction.endM (nextM p i):=by
      rw [NormalizedIdentity.endNormal,Induction.endExact,t,ite_eq_right (show (lit 3:M)≠Z from Equations.nz _),ite_eq_left rfl]
    refine ⟨cap.1,cap.2.1,endEq.symm ▸ endCap,?_⟩
    rw [ResourceIdentity.capExact,(NormalizedIdentity.normalFields _).2.1,(NormalizedIdentity.normalFields _).2.2,endEq]
    have zero:=loopIdentityReply p i d h t
    rw [zero]
    exact (normMaxLe _ _ _).mpr ⟨endCap,(normMaxLe _ _ _).mpr ⟨leZ _,leZ _⟩⟩
  · have nt:modeM (nextM p i)≠lit 3:=fun e=>notLT _ (e ▸ hs.1.2.1)
    unfold UnifiedSource.wrappedLoop;rw [ite_eq_right nt]
    exact (oldCap4 _ _ _).mpr ⟨cap.1,cap.2.1,endCap,leTrans hs.2.1 (leTrans (loopStateResource _ _ hs) endCap)⟩

#print axioms loopWrappedCap
end PALogic.Spec.PA.Signed.Preproof.FullSource
