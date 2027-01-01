import OrdinalAnalysisAdaptersPAClockReflection436.InitialMarkerReady
import OrdinalAnalysisAdaptersPAClockReflection436.ProperSourceReady
import OrdinalAnalysisAdaptersPAClockReflection436.ReadyForwardBridge
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
namespace PALogic.Spec.PA.Signed.Preproof.InitialSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown Aperture.PRA.LiteralDiagonal.StepDown.Dynamic
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax.SigmaReceipt PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open PALogic.Spec.PA.Certificate.NumericalCheck
open OrdinalAnalysis.PAReflection
open scoped Aperture.PRA.Packed

/-- The final remaining concrete source obligation, independent of
structural operators, marker selection and physical payment. -/
def InitialRootLaw (leaf cap:PR 1)(d:FamilySourceData)(extra:PR 1):Prop:=
  ∀ (M:Type)[Ops M][Model M](f c s n:M),
    at3 syntaxPR f Z s=O→at1 freeOnlyPR (G f)=O→at2 checkedPR c (at1 sentencePR f)=O→
    let q:=sourceInput f c s n
    properCore leaf (sourceRoot d extra q)∧
      coreCap cap (sourceRoot d extra q)≤ₚsideBound d extra q∧
      lit 4≤ₚsideBound d extra q

def finalMarkerCode (L:CoreLeafOps)(leaf cap:PR 1)(d:FamilySourceData)(extra:PR 1):ReadySourceCode:=
  actualMarkerCode L leaf cap goalKeyPR (encodedSeedPR d extra) (sideBoundPR d extra) fixedGoalWeightPR

def markerWitnessPR : PR 2:=one first (one stateOutputPR (.proj 0))
def markerReceiptPR : PR 2:=one second (one stateOutputPR (.proj 0))

theorem markerTerminalRead (leaf cap:PR 1)(M:Type)[Ops M][Model M](f c s n p:M)
    (hg:MarkerStateOK leaf cap goalKeyPR (sourceInput f c s n) p)
    (stop:at1 stateStopPR p=O):
    at3 verifyPR f (at2 packedTwo n (at2 markerWitnessPR p (sourceInput f c s n))) (at2 markerReceiptPR p (sourceInput f c s n))=O:=by
    let q:=sourceInput f c s n
    have ho:=markerStateOutput leaf cap goalKeyPR q p hg stop
    dsimp only at ho
    rw [goalKeyExact,fstPair,sndPair,(inputFields f c s n).1,(inputFields f c s n).2.2.2] at ho
    unfold markerWitnessPR markerReceiptPR at2
    simp only [oneE,Equations.proj,fE,gE]
    change at3 verifyPR f (at2 packedTwo n (F (at1 stateOutputPR p))) (G (at1 stateOutputPR p))=O
    have packParity (x y:M):at2 packedTwo x y=packTwoM x y:=by
      change eval (packTwoPR (.proj (0:Fin 2)) (.proj (1:Fin 2))) (push x (push y Fin.elim0))=_
      rw [packTwoExact,Equations.proj,Equations.proj]
      rfl
    rw [packParity]
    exact ho

theorem properForwardSound (L:CoreLeafOps)(leaf cap:PR 1)(d:FamilySourceData)(extra:PR 1)
    (source:∀(M:Type)[Ops M][Model M],SourceLeafLocal (M:=M) L leaf cap quadraticGrowPR)
    (root:InitialRootLaw leaf cap d extra):
    ReadySourceSound (finalMarkerCode L leaf cap d extra) markerWitnessPR markerReceiptPR:=by
  constructor
  · intro M _ _ f c s n hs hf hc
    let q:=sourceInput f c s n
    have h:=root M f c s n hs hf hc
    dsimp only at h
    have ok:=encodedSeedOKOfRoot leaf cap d extra q h.1 h.2.1 h.2.2
    have hr:validM (inflationRank (at1 stateRankPR (encodedSeed d extra q)))=O:=by
      rw [stateRankExact]
      unfold inflationRank inflationExponent
      exact singletonValid _ (singletonValid _ (properCoreFields _ _ ok.2.1).1)
    exact properSourceReady L leaf cap goalKeyPR (encodedSeedPR d extra) (sideBoundPR d extra) q (source M) ok hr
  · intro M _ _ f c s n p hs hf hc
    dsimp only
    intro guard stop
    let q:=sourceInput f c s n
    have hg:MarkerStateOK leaf cap goalKeyPR q p:=(readyGuardExact _ _ _ _).mp guard
    exact markerTerminalRead leaf cap M f c s n p hg stop

theorem properForwardNumerical (L:CoreLeafOps)(leaf cap:PR 1)(d:FamilySourceData)(extra:PR 1)
    (source:∀(M:Type)[Ops M][Model M],SourceLeafLocal (M:=M) L leaf cap quadraticGrowPR)
    (root:InitialRootLaw leaf cap d extra):
    ForwardNumerical (readyChallengePR (finalMarkerCode L leaf cap d extra))
      (readyOutputPR (finalMarkerCode L leaf cap d extra) markerWitnessPR)
      (readyOutputPR (finalMarkerCode L leaf cap d extra) markerReceiptPR):=
  forwardNumericalOfReady _ _ _ (properForwardSound _ _ _ _ _ source root)
/-- The literal quantified PRA forward reduction, with exactly the two
concrete source obligations and no additional ordinal assumption. -/
theorem properForwardReflection (L:CoreLeafOps)(leaf cap:PR 1)(d:FamilySourceData)(extra:PR 1)
    (source:∀(M:Type)[Ops M][Model M],SourceLeafLocal (M:=M) L leaf cap quadraticGrowPR)
    (root:InitialRootLaw leaf cap d extra):
    Aperture.PRA.Quantified.Derives [] (.imp clockFormula literalReflection):=
  forwardReductionOf _ _ _ (properForwardNumerical _ _ _ _ _ source root)
#print axioms markerTerminalRead
#print axioms properForwardSound
#print axioms properForwardNumerical
#print axioms properForwardReflection
end PALogic.Spec.PA.Signed.Preproof.InitialSource
