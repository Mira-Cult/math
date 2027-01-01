import OrdinalAnalysisAdaptersPAClockReflection436.ProperSourceDispatch
import OrdinalAnalysisAdaptersPAClockReflection436.ResourceMembers
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.Preproof.SourceLeaf
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

theorem mpMarkerRetained (p i b:M)(h:MP.Valid p)(live:MP.modeM p<ₚlit 3)
    (old:member (pairN (lit 3) b) (GroundedMP.endM p)):
    member (pairN (lit 3) b) (GroundedMP.endM (GroundedMP.nextM p i)) := by
  cases h with
  | stage0 s h tag =>
    have root:GroundedMP.endM (pairN Z s)=GroundedMP.frameEnd s:=by
      rw [GroundedMP.endExact,show MP.modeM (pairN Z s)=Z from fstPair _ _,show MP.payloadM (pairN Z s)=s from sndPair _ _,
        ite_eq_right (show (Z:M)≠lit 1 from fun e=>Equations.nz _ e.symm),ite_eq_right (show (Z:M)≠lit 2 from fun e=>Equations.nz _ e.symm),ite_eq_right (show (Z:M)≠lit 4 from fun e=>Equations.nz _ e.symm)]
    rw [root] at old
    rw [GroundedMP.firstCutPremise _ _ h tag]
    exact memberTail _ _ _ old
  | stage1 s h tag =>
    have root:GroundedMP.endM (pairN O s)=GroundedMP.stage1End s:=by
      rw [GroundedMP.endExact,show MP.modeM (pairN O s)=O from fstPair _ _,show MP.payloadM (pairN O s)=s from sndPair _ _,ite_eq_left (show (O:M)=lit 1 from rfl)]
    rw [root] at old
    rw [GroundedMP.secondCutPremise]
    exact memberTail _ _ _ old
  | stage2 s h tag =>
    have root:GroundedMP.endM (pairN (lit 2) s)=GroundedMP.stage2End s:=by
      rw [GroundedMP.endExact,show MP.modeM (pairN (lit 2) s)=lit 2 from fstPair _ _,show MP.payloadM (pairN (lit 2) s)=s from sndPair _ _,ite_eq_right (nL 2 1 (by decide)),ite_eq_left rfl]
    rw [root] at old
    rw [(GroundedMP.conjunctionPremise s i).2.2]
    exact memberTail _ _ _ old
  | source s h =>
    rw [show MP.modeM (pairN (lit 3) s)=lit 3 from fstPair _ _] at live
    exact False.elim (notLT _ live)
  | identity s h =>
    rw [show MP.modeM (pairN (lit 4) s)=lit 4 from fstPair _ _] at live
    exact False.elim (notLT _ (leTrans live (leStep _)))

theorem wrappedMPMarkerRetained (p i d b:M)(h:NormalizedMP.Guard p d)(live:MP.modeM p<ₚlit 3)
    (old:member (pairN (lit 3) b) (GroundedMP.endM p)):
    member (pairN (lit 3) b) (endM (wrapMPM (GroundedMP.nextM p i) d)):=by
  rw [(wrapMPPreserves _ _ (NormalizedMP.guardStep p i d h)).2.1]
  exact mpMarkerRetained p i b h.1 live old

theorem genMarkerRetained (s i b:M)(h:VProof (MP.proofM s) (MP.formM s))
    (tag:F (G (MP.proofM s))=lit 1)
    (old:member (pairN (lit 3) b) (GroundedMP.frameEnd s)):
    member (pairN (lit 3) b) (GroundedMP.frameEnd (NormalizedGen.nextM s i)) :=by
  rw [(NormalizedGen.localRule s i h tag).2.2]
  exact memberTail _ _ _ (memberTail _ _ _ old)

def markerPR {k:Nat}(b w:PR k):PR k:=two memberPR' (absentPR b) w
theorem markerExact {k:Nat}(b w:PR k)(v:Fin k→M):
    eval (markerPR b w) v=O↔member (pairN (lit 3) (eval b v)) (eval w v) :=by
  unfold markerPR absentPR
  rw [twoE,pairE,constE]
  rfl

#print axioms wrappedMPMarkerRetained
#print axioms genMarkerRetained
end PALogic.Spec.PA.Signed.Preproof.SourceLeaf
