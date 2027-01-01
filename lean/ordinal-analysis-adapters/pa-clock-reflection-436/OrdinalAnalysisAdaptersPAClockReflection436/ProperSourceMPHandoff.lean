import OrdinalAnalysisAdaptersPAClockReflection436.ProperSourceLeafFields
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof.SourceLeaf
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

/-- The receiving source-frame or identity state is installed directly.
There is no phantom transition from a handoff record to the actual
execution state with the same ordinal. -/
def wrapMP {k:Nat}(p d:PR k):PR k:=
  let t:=one MP.modeP p
  let s:=one MP.payloadP p
  eqIf t (constant 3) (leafNode .zero s d)
    (eqIf t (constant 4) (leafNode (constant 2) (NormalizedIdentity.normal s) d)
      (leafNode (constant 1) p d))
def wrapMPPR:PR 2:=wrapMP (.proj 0) (.proj 1)
def wrapMPM (p d:M):M:=at2 wrapMPPR p d

theorem wrapMPRead {k:Nat}(p d:PR k)(v:Fin k→M):
    eval (wrapMP p d) v=wrapMPM (eval p v) (eval d v) := by
  unfold wrapMPM wrapMPPR at2
  simp only [wrapMP,eqIfE',constE,oneE,nodeRead,Equations.proj,Equations.zero,NormalizedIdentity.normal,pairE]
  rfl

theorem wrapMPExact (p d:M):wrapMPM p d=
    if MP.modeM p=lit 3 then leafM Z (MP.payloadM p) d
    else if MP.modeM p=lit 4 then leafM (lit 2) (NormalizedIdentity.normalM (MP.payloadM p)) d
    else leafM O p d := by
  unfold wrapMPM wrapMPPR at2
  simp only [wrapMP,eqIfE',constE,oneE,nodeRead,Equations.proj,Equations.zero,NormalizedIdentity.normal,pairE]
  rfl

private theorem sourceFields (s:M):
    GroundedMP.endM (pairN (lit 3) s)=GroundedMP.frameEnd s ∧
    NormalizedMP.rankM (pairN (lit 3) s)=at1 frameRankPR s := by
  constructor
  · rw [GroundedMP.endExact,show MP.modeM (pairN (lit 3) s)=lit 3 from fstPair _ _,show MP.payloadM (pairN (lit 3) s)=s from sndPair _ _,ite_eq_right (nL 3 1 (by decide)),ite_eq_right (nL 3 2 (by decide)),ite_eq_right (nL 3 4 (by decide))]
  · rw [NormalizedMP.rankExact,NormalizedMP.coeff3,NormalizedMP.countSource _ _ (nL 3 2 (by decide)) (nL 3 4 (by decide)),frameRankExact]

private theorem identityFields (s:M):
    GroundedMP.endM (pairN (lit 4) s)=NormalizedIdentity.endM (NormalizedIdentity.normalM s) ∧
    NormalizedMP.rankM (pairN (lit 4) s)=NormalizedIdentity.rankM (NormalizedIdentity.normalM s) := by
  constructor
  · rw [GroundedMP.endExact,show MP.modeM (pairN (lit 4) s)=lit 4 from fstPair _ _,show MP.payloadM (pairN (lit 4) s)=s from sndPair _ _,ite_eq_right (nL 4 1 (by decide)),ite_eq_right (nL 4 2 (by decide)),ite_eq_left rfl,NormalizedIdentity.endNormal]
  · rw [NormalizedMP.rankExact,NormalizedMP.coeff4,NormalizedMP.count4,NormalizedIdentity.rankNormal]

theorem wrapMPPreserves (p d:M)(h:NormalizedMP.Guard p d):
    at1 leafCheckPR (wrapMPM p d)=O ∧ endM (wrapMPM p d)=GroundedMP.endM p ∧
      ordM (wrapMPM p d)=NormalizedMP.rankM p := by
  rw [wrapMPExact]
  have hv:=h.1
  rcases (NormalizedMP.validAt p).mp ((NormalizedMP.validExact p).mpr hv) with ⟨t,hi⟩|⟨t,hs⟩|⟨t,hs,ht⟩
  · rw [t,ite_eq_right (nL 4 3 (by decide)),ite_eq_left rfl]
    refine ⟨leafAdmitted _ _ _ (.inr (.inr ⟨rfl,NormalizedIdentity.normalValid _ hi⟩)),?_⟩
    obtain ⟨_,he,ho,_,_,_,_,_⟩:=leafFields (lit 2:M) (NormalizedIdentity.normalM (MP.payloadM p)) d
    rw [he,ho]
    have e:pairN (lit 4) (MP.payloadM p)=p:=by rw [←t];exact decodePair _
    have hfields:=identityFields (MP.payloadM p)
    rw [e] at hfields
    unfold endOf ordOf
    rw [ite_eq_right (show (lit 2:M)≠Z from Equations.nz _),ite_eq_right (show (lit 2:M)≠O from nL 2 1 (by decide)),ite_eq_right (show (lit 2:M)≠Z from Equations.nz _),ite_eq_right (show (lit 2:M)≠O from nL 2 1 (by decide))]
    exact ⟨hfields.1.symm,hfields.2.symm⟩
  · rw [t,ite_eq_left rfl]
    have b:=h.2.resolve_left (fun a=>nL 3 4 (by decide) (t.symm.trans a))
    refine ⟨leafAdmitted _ _ _ (.inl ⟨rfl,hs,b⟩),?_⟩
    obtain ⟨_,he,ho,_,_,_,_,_⟩:=leafFields (Z:M) (MP.payloadM p) d
    rw [he,ho]
    have e:pairN (lit 3) (MP.payloadM p)=p:=by rw [←t];exact decodePair _
    have hfields:=sourceFields (MP.payloadM p)
    rw [e] at hfields
    unfold endOf ordOf
    rw [ite_eq_left rfl,ite_eq_left rfl]
    exact ⟨hfields.1.symm,hfields.2.symm⟩
  · have n3:MP.modeM p≠lit 3:=fun e=>notLT _ (e ▸ t)
    have n4:MP.modeM p≠lit 4:=fun e=>notLT _ (leTrans (e ▸ t) (leStep _))
    rw [ite_eq_right n3,ite_eq_right n4]
    refine ⟨leafAdmitted _ _ _ (.inr (.inl ⟨rfl,h,t⟩)),?_⟩
    obtain ⟨_,he,ho,_,_,_,_,_⟩:=leafFields (O:M) p d
    rw [he,ho]
    unfold endOf ordOf
    rw [ite_eq_right (show (O:M)≠Z from Equations.nz _),ite_eq_left rfl,ite_eq_right (show (O:M)≠Z from Equations.nz _),ite_eq_left rfl]
    exact ⟨rfl,rfl⟩

#print axioms wrapMPPreserves
end PALogic.Spec.PA.Signed.Preproof.SourceLeaf
