import OrdinalAnalysisAdaptersPAClockReflection436.ResourceIdentityCode
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.ResourceIdentity
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.NormalizedIdentity
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

theorem addMarkerFields (p n:M):Identity.phM (addMarker p n)=Identity.phM p∧Identity.formM (addMarker p n)=Identity.formM p∧
    Identity.seqM (addMarker p n)=consN (absent n) (Identity.seqM p)∧Identity.replyM (addMarker p n)=Identity.replyM p:=Identity.nodeFields ..

theorem addMarkerAdmitted (p n:M)(h:Identity.identityAdmitted p):Identity.identityAdmitted (addMarker p n):=by
  apply (Identity.identityAdmittedExact _).mpr
  have hp:Identity.validIdentity p:=(Identity.identityAdmittedExact _).mp h
  obtain ⟨ph,fo,se,re⟩:=addMarkerFields p n
  unfold Identity.validIdentity
  rw [ph,fo,se]
  refine ⟨hp.1,memberTail _ _ _ hp.2.1,memberTail _ _ _ hp.2.2.1,hp.2.2.2.1,?_⟩
  intro o
  have old:=hp.2.2.2.2 o
  unfold Identity.positivePending Identity.positiveView at old ⊢
  rw [fo,re,se]
  exact ⟨old.1,memberTail _ _ _ old.2.1,fun r=>memberTail _ _ _ (old.2.2 r)⟩

theorem addMarkerCount (p n:M):Identity.countM (addMarker p n)=Identity.countM p:=by
  rw [Identity.countExact,Identity.countExact,(addMarkerFields p n).1,(addMarkerFields p n).2.1]

theorem addMarkerOK (p n:M)(h:Identity.phM p=O→Identity.replyM p=n):MarkerOK (addMarker p n):=by
  unfold MarkerOK
  obtain ⟨ph,fo,se,re⟩:=addMarkerFields p n
  rw [ph,fo,se,re]
  intro o _;rw [h o];exact memberHead _ _

theorem markerOrdinaryNext (p i:M)(h:Identity.identityAdmitted p)(nz:F (Identity.ruleM p i)≠Z)(nt:F (Identity.ruleM p i)≠lit 3):MarkerOK (Identity.nextM p i):=by
  have old:Identity.validIdentity p:=(Identity.identityAdmittedExact _).mp h
  rcases old.2.2.2.1 with ph|ph
  · let r:=Identity.ruleM p i
    let w:=consN (F (G r)) (if F r=lit 2 then consN (G (G r)) (Identity.seqM p) else Identity.seqM p)
    have eq:Identity.nextM p i=Identity.nodeM O (Identity.formM p) w i:=by rw [Identity.nextExact,ite_eq_right nz,ite_eq_left ph]
    obtain ⟨t,f,s,k⟩:=Identity.nodeFields (O:M) (Identity.formM p) w i
    rw [←eq] at t f s k
    unfold MarkerOK
    rw [t,f,s,k]
    intro _ tag
    have er:pairN (lit 5) (pairN (F (G (Identity.formM p))) (G (G (Identity.formM p))))=Identity.formM p:=by rw [decodePair,←tag,decodePair]
    have rr:Identity.ruleM p i=pv 3 (rawPos (instRaw (F (G (Identity.formM p))) (G (G (Identity.formM p))) i)) Z:=by rw [Identity.ruleAtZero _ _ ph];nth_rewrite 1 [←er];exact principalAllPos _ _ _
    exact False.elim (nt (by rw [rr,pv,fstPair]))
  · have eq:Identity.nextM p i=Identity.nodeM Z (G (at2 Identity.selectBranchPR p i)) (consN (at2 Identity.selectBranchPR p i) (Identity.seqM p)) Z:=by
      rw [Identity.nextExact,ite_eq_right nz,ph,ite_eq_right (show (O:M)≠Z from Equations.nz _),Identity.selectBranchExact]
    unfold MarkerOK;rw [eq,(Identity.nodeFields _ _ _ _).1]
    intro e;exact False.elim (Equations.nz _ e.symm)

theorem markerAugmentedNext (p i:M)(h:Identity.identityAdmitted p)(nz:F (Identity.ruleM p i)≠Z):MarkerOK (addMarker (Identity.nextM p i) i):=by
  apply addMarkerOK
  have old:Identity.validIdentity p:=(Identity.identityAdmittedExact _).mp h
  rcases old.2.2.2.1 with ph|ph
  · let r:=Identity.ruleM p i
    let w:=consN (F (G r)) (if F r=lit 2 then consN (G (G r)) (Identity.seqM p) else Identity.seqM p)
    have eq:Identity.nextM p i=Identity.nodeM O (Identity.formM p) w i:=by rw [Identity.nextExact,ite_eq_right nz,ite_eq_left ph]
    rw [eq,(Identity.nodeFields _ _ _ _).2.2.2];intro _;rfl
  · have eq:Identity.nextM p i=Identity.nodeM Z (G (at2 Identity.selectBranchPR p i)) (consN (at2 Identity.selectBranchPR p i) (Identity.seqM p)) Z:=by
      rw [Identity.nextExact,ite_eq_right nz,ph,ite_eq_right (show (O:M)≠Z from Equations.nz _),Identity.selectBranchExact]
    rw [eq,(Identity.nodeFields _ _ _ _).1]
    intro e;exact False.elim (Equations.nz _ e.symm)

theorem identityChildValid (s i:M)(h:Valid s)(live:Live s i)(kind:nextKind s i=Z):Valid (nextPayload s i):=by
  have old:=h.1
  rcases casesValid s old with ⟨p,hp,rfl⟩|⟨p,j,hp,t,rfl⟩
  · have nz:F (Identity.ruleM p i)≠Z:=(liveNormal p i).mp live
    rw [nextPayloadNormal,kind,ite_eq_right (show (Z:M)≠O from fun e=>Equations.nz _ e.symm)]
    by_cases tag:F (Identity.ruleM p i)=lit 3
    · rw [ite_eq_left tag]
      exact normalValid _ (addMarkerAdmitted _ _ (Identity.identityStepAdmitted p i hp nz).1) (markerAugmentedNext p i hp nz)
    · rw [ite_eq_right tag,nextNormal]
      by_cases disj:F (Identity.ruleM p i)=lit 2
      · rw [ite_eq_left disj];apply pendingValid _ _ hp disj
        have m:=h.2
        rwa [(normalFields p).2.1] at m
      · rw [ite_eq_right disj]
        exact normalValid _ (Identity.identityStepAdmitted p i hp nz).1 (markerOrdinaryNext p i hp nz tag)
  · rw [nextPayloadPending,nextPending]
    have nz:F (Identity.ruleM p j)≠Z:=by rw [t];exact Equations.nz _
    have nt:F (Identity.ruleM p j)≠lit 3:=by rw [t];intro e;have z:=litInjective 2 3 e;contradiction
    exact normalValid _ (Identity.identityStepAdmitted p j hp nz).1 (markerOrdinaryNext p j hp nz nt)

#print axioms addMarkerAdmitted
#print axioms identityChildValid
end PALogic.Spec.PA.Signed.ResourceIdentity
