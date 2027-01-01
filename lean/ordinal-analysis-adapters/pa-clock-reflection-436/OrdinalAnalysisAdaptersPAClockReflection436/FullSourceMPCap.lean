import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceMPMeta
import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceMPShape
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
private theorem capPos (a w:M):resourceBound (consN (rawPos a) w)=resourceBound w:=by
  rw [resourceCons,rawPos,fstPair,ite_eq_right (show (Z:M)≠lit 3 from nL 0 3 (by decide))]
private theorem capNeg (a w:M):resourceBound (consN (rawNeg a) w)=resourceBound w:=by
  rw [resourceCons,rawNeg,fstPair,ite_eq_right (show (O:M)≠lit 3 from nL 1 3 (by decide))]
theorem mpResourceNext (p i d:M)(h:UnifiedSource.Guard1 p d):
    resourceBound (GroundedMP.endM (GroundedMP.nextM p i))=resourceBound (GroundedMP.endM p):=by
  have live:=h.2.1
  cases h.1.1 with
  | stage0 s hp tg=>
    rw [GroundedMP.firstCutPremise _ _ hp tg,mpEnd0]
    by_cases z:i=Z
    · rw [ite_eq_left z,capPos]
    · rw [ite_eq_right z,capNeg]
  | stage1 s hp tg=>
    rw [GroundedMP.secondCutPremise,mpEnd1]
    by_cases z:i=Z
    · rw [ite_eq_left z,capPos]
    · rw [ite_eq_right z,capNeg]
  | stage2 s hp tg=>
    rw [(GroundedMP.conjunctionPremise s i).2.2,mpEnd2]
    by_cases z:i=Z
    · rw [ite_eq_left z,capPos]
    · rw [ite_eq_right z,capNeg]
  | source s hp=>
    rw [show MP.modeM (pairN (lit 3) s)=lit 3 from fstPair _ _] at live
    exact False.elim (notLT _ live)
  | identity s hp=>
    rw [show MP.modeM (pairN (lit 4) s)=lit 4 from fstPair _ _] at live
    exact False.elim (notLT _ (leTrans live (leStep _)))

theorem mpEnvNext (p i d:M)(h:UnifiedSource.Guard1 p d)(nt:MP.modeM (GroundedMP.nextM p i)≠lit 4):
    MP.envM (MP.payloadM (GroundedMP.nextM p i))=MP.envM (MP.payloadM p):=by
  have live:=h.2.1
  cases h.1.1 with
  | stage0 s hp tg=>
    rw [GroundedMP.nextExact,show MP.modeM (pairN Z s)=Z from fstPair _ _,show MP.payloadM (pairN Z s)=s from sndPair _ _,ite_eq_left rfl]
    by_cases z:i=Z
    · rw [ite_eq_left z,show MP.payloadM (pairN (lit 3) (GroundedMP.firstChild s))=GroundedMP.firstChild s from sndPair _ _,GroundedMP.firstChildExact,(MP.frameFields _ _ _ _).2.2.1]
    · rw [ite_eq_right z,show MP.payloadM (pairN (lit 1) s)=s from sndPair _ _]
  | stage1 s hp tg=>
    rw [GroundedMP.nextExact,show MP.modeM (pairN O s)=O from fstPair _ _,show MP.payloadM (pairN O s)=s from sndPair _ _,ite_eq_right (show (O:M)≠Z from Equations.nz _),ite_eq_left (show (O:M)=lit 1 from rfl)]
    by_cases z:i=Z
    · rw [ite_eq_left z,show MP.payloadM (pairN (lit 3) (GroundedMP.secondChild s))=GroundedMP.secondChild s from sndPair _ _,GroundedMP.secondChildExact,(MP.frameFields _ _ _ _).2.2.1]
    · rw [ite_eq_right z,show MP.payloadM (pairN (lit 2) s)=s from sndPair _ _]
  | stage2 s hp tg=>
    rw [GroundedMP.nextExact,show MP.modeM (pairN (lit 2) s)=lit 2 from fstPair _ _,show MP.payloadM (pairN (lit 2) s)=s from sndPair _ _,ite_eq_right (show (lit 2:M)≠Z from Equations.nz _),ite_eq_right (nL 2 1 (by decide)),ite_eq_left rfl] at nt
    split at nt <;> exact False.elim (nt (fstPair _ _))
  | source s hp=>
    rw [show MP.modeM (pairN (lit 3) s)=lit 3 from fstPair _ _] at live
    exact False.elim (notLT _ live)
  | identity s hp=>
    rw [show MP.modeM (pairN (lit 4) s)=lit 4 from fstPair _ _] at live
    exact False.elim (notLT _ (leTrans live (leStep _)))

theorem mpNormalCap (p i d:M)(h:UnifiedSource.Guard1 p d)(mode:MP.modeM (GroundedMP.nextM p i)=lit 4):
    ResourceIdentity.cap (NormalizedIdentity.normalM (MP.payloadM (GroundedMP.nextM p i)))=resourceBound (GroundedMP.endM (GroundedMP.nextM p i)):=by
  have r:=UnifiedSource.identityPhase p i h.1.1 h.2.1 mode
  rw [ResourceIdentity.capExact,NormalizedIdentity.endNormal,(NormalizedIdentity.normalFields _).2.1,(NormalizedIdentity.normalFields _).2.2]
  rw [GroundedMP.endExact]
  rw [mode,ite_eq_right (nL 4 1 (by decide)),ite_eq_right (nL 4 2 (by decide)),ite_eq_left rfl]
  -- Actual original MP source terminal-to-identity handoff sets side
  -- and reply fields to zero. It is not an arbitrary admitted identity.
  have zero:Identity.replyM (MP.payloadM (GroundedMP.nextM p i))=Z:=by
    have live:=h.2.1
    cases h.1.1 with
    | stage0 s hp tg=>
      rw [GroundedMP.nextExact,show MP.modeM (pairN Z s)=Z from fstPair _ _,show MP.payloadM (pairN Z s)=s from sndPair _ _,ite_eq_left rfl] at mode
      split at mode
      · exact False.elim (nL 3 4 (by decide) ((fstPair _ _).symm.trans mode))
      · exact False.elim (nL 1 4 (by decide) ((fstPair _ _).symm.trans mode))
    | stage1 s hp tg=>
      rw [GroundedMP.nextExact,show MP.modeM (pairN O s)=O from fstPair _ _,show MP.payloadM (pairN O s)=s from sndPair _ _,ite_eq_right (show (O:M)≠Z from Equations.nz _),ite_eq_left (show (O:M)=lit 1 from rfl)] at mode
      split at mode
      · exact False.elim (nL 3 4 (by decide) ((fstPair _ _).symm.trans mode))
      · exact False.elim (nL 2 4 (by decide) ((fstPair _ _).symm.trans mode))
    | stage2 s hp tg=>
      rw [GroundedMP.nextExact,show MP.modeM (pairN (lit 2) s)=lit 2 from fstPair _ _,show MP.payloadM (pairN (lit 2) s)=s from sndPair _ _,ite_eq_right (show (lit 2:M)≠Z from Equations.nz _),ite_eq_right (nL 2 1 (by decide)),ite_eq_left rfl]
      split
      · unfold MP.payloadM;change Identity.replyM (G (pairN (lit 4) _))=Z;rw [sndPair];exact (Identity.nodeFields _ _ _ _).2.2.2
      · unfold MP.payloadM;change Identity.replyM (G (pairN (lit 4) _))=Z;rw [sndPair];exact (Identity.nodeFields _ _ _ _).2.2.2
    | source s hp=>
      rw [show MP.modeM (pairN (lit 3) s)=lit 3 from fstPair _ _] at live
      exact False.elim (notLT _ live)
    | identity s hp=>
      rw [show MP.modeM (pairN (lit 4) s)=lit 4 from fstPair _ _] at live
      exact False.elim (notLT _ (leTrans live (leStep _)))
  rw [zero,maxRight _ _ (leR _),maxLeft _ _ (leZ _)]

#print axioms mpResourceNext
#print axioms mpEnvNext
#print axioms mpNormalCap
end PALogic.Spec.PA.Signed.Preproof.FullSource
