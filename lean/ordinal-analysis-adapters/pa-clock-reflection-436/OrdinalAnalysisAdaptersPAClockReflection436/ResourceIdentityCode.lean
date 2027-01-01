import OrdinalAnalysisAdaptersPAClockReflection436.NormalizedIdentityRank
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.ResourceIdentity
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed
open PALogic.Spec.PA.Signed.NormalizedIdentity
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
abbrev absent (n:M):M:=pairN (lit 3) n
abbrev included (n:M):M:=pairN (lit 2) n

/-- Retain the original identity state exactly, but a pending universal
must contain its actual negative numerical membership marker. -/
def MarkerOK (p:M):Prop:=Identity.phM p=O→F (Identity.formM p)=lit 5→member (absent (Identity.replyM p)) (Identity.seqM p)
def Valid (s:M):Prop:=NormalizedIdentity.Valid s∧MarkerOK (original s)
def guardPR :PR 1:=
  let p:=originalP
  let marker:=two memberPR' (absentPR (one Identity.replyP p)) (one Identity.seqP p)
  let mk:=eqIf (one Identity.phaseP p) (constant 1)
    (eqIf (one first (one Identity.formP p)) (constant 5) marker (constant 1)) (constant 1)
  eqIf NormalizedIdentity.guardPR (constant 1) mk .zero

theorem guardExact (s:M):at1 guardPR s=O↔Valid s:=by
  unfold guardPR at1
  simp only [eqIfE',oneE,twoE,constE,Equations.zero,pairE,fE,absentPR]
  change (if at1 NormalizedIdentity.guardPR s=O then
      if Identity.phM (original s)=O then
        if F (Identity.formM (original s))=lit 5 then at2 memberPR' (absent (Identity.replyM (original s))) (Identity.seqM (original s)) else O
        else O else Z)=O↔_
  rw [NormalizedIdentity.guardExact]
  unfold Valid MarkerOK member
  by_cases h:NormalizedIdentity.Valid s
  · rw [ite_eq_left h]
    by_cases ph:Identity.phM (original s)=O <;> by_cases tag:F (Identity.formM (original s))=lit 5 <;> simp [h,ph,tag]
  · simp [h,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]

theorem normalValid (p:M)(h:Identity.identityAdmitted p)(mk:MarkerOK p):Valid (normalM p):=
  ⟨NormalizedIdentity.normalValid p h,by rw [(normalFields p).2.1];exact mk⟩
theorem initialValid (p:M)(h:Identity.identityAdmitted p)(z:Identity.phM p=Z):Valid (normalM p):=
  normalValid p h (by intro e;rw [z] at e;exact False.elim (Equations.nz _ e.symm))
theorem pendingValid (p i:M)(h:Identity.identityAdmitted p)(tag:F (Identity.ruleM p i)=lit 2)(mk:MarkerOK p):Valid (pendingM p i):=
  ⟨NormalizedIdentity.pendingValid p i h tag,by rw [(pendingFields p i).2.1];exact mk⟩

def addMarkerPR {k:Nat}(p n:PR k):PR k:=Identity.node (one Identity.phaseP p) (one Identity.formP p)
  (Identity.prepend (absentPR n) (one Identity.seqP p)) (one Identity.replyP p)
def addMarker (p n:M):M:=Identity.nodeM (Identity.phM p) (Identity.formM p) (consN (absent n) (Identity.seqM p)) (Identity.replyM p)
theorem addMarkerExact {k:Nat}(p n:PR k)(v:Fin k→M):eval (addMarkerPR p n) v=addMarker (eval p v) (eval n v):=by
  unfold addMarkerPR addMarker
  simp only [Identity.nodeExact,oneE,Identity.prepend,absentPR,incE,pairE,constE];rfl

def resourceRankPR : PR 1:=one Identity.finiteOrdinalPR (constant 2)
abbrev resourceRank :M:=Identity.finiteOrdinal (lit 2)
def resourceLeafPR {k:Nat}(n:PR k):PR k:=three Preproof.resourceAxPR n (one Identity.finiteOrdinalPR (constant 2)) .zero
abbrev resourceLeaf (n:M):M:=at3 Preproof.resourceAxPR n (resourceRank:M) Z
theorem resourceLeafExact {k:Nat}(n:PR k)(v:Fin k→M):eval (resourceLeafPR n) v=resourceLeaf (eval n v):=by
  unfold resourceLeafPR
  simp only [Aperture.PRA.Packed.Parametric.threeEActual,oneE,constE,Equations.zero];rfl

/-- A negative universal identity rule is the proper binary existential:
branch zero is the genuine resource axiom, branch nonzero is its matrix. -/
def nextKindPR :PR 2:=
  let s:=PR.proj (0:Fin 2)
  let i:=PR.proj (1:Fin 2)
  let p:=one originalP s
  let tag:=one first (two Identity.rulePR p i)
  chooseZero (one modeP s) (eqIf tag (constant 4) (chooseZero i (constant 1) .zero) .zero) .zero
def nextKind (s i:M):M:=at2 nextKindPR s i

theorem nextKindNormal (p i:M):nextKind (normalM p) i=if F (Identity.ruleM p i)=lit 4∧i=Z then O else Z:=by
  unfold nextKind nextKindPR at2
  rw [chooseE,oneE,Equations.proj]
  change cond (mode (normalM p)) _ _=_
  rw [(normalFields p).1,condZ,eqIfE']
  simp only [oneE,twoE,Equations.proj,constE,fE,Equations.zero,chooseE]
  change (if F (Identity.ruleM (original (normalM p)) i)=lit 4 then cond i O Z else Z)=_
  rw [(normalFields p).2.1]
  by_cases t:F (Identity.ruleM p i)=lit 4 <;> by_cases z:i=Z <;> simp [t,z,condZ,condNZ]
theorem nextKindPending (p i j:M):nextKind (pendingM p i) j=Z:=by
  unfold nextKind nextKindPR at2
  rw [chooseE,oneE,Equations.proj]
  change cond (mode (pendingM p i)) _ _=_
  rw [(pendingFields p i).1,condNZ (show (O:M)≠Z from Equations.nz _),Equations.zero]

def nextPayloadPR :PR 2:=
  let s:=PR.proj (0:Fin 2)
  let i:=PR.proj (1:Fin 2)
  let p:=one originalP s
  let tag:=one first (two Identity.rulePR p i)
  eqIf nextKindPR (constant 1) (resourceLeafPR (two Identity.branchWitnessPR p i))
    (chooseZero (one modeP s)
      (eqIf tag (constant 3) (normal (addMarkerPR (two Identity.nextPR p i) i)) NormalizedIdentity.nextPR)
      NormalizedIdentity.nextPR)
def nextPayload (s i:M):M:=at2 nextPayloadPR s i

theorem nextPayloadNormal (p i:M):nextPayload (normalM p) i=
    if nextKind (normalM p) i=O then resourceLeaf (Identity.branchWitness p i) else
    if F (Identity.ruleM p i)=lit 3 then normalM (addMarker (Identity.nextM p i) i) else NormalizedIdentity.nextM (normalM p) i:=by
  unfold nextPayload nextPayloadPR at2
  rw [eqIfE',resourceLeafExact,constE]
  change (if nextKind (normalM p) i=O then _ else _) = _
  by_cases k:nextKind (normalM p) i=O
  · rw [ite_eq_left k,ite_eq_left k];simp only [twoE,oneE,Equations.proj];change resourceLeaf (Identity.branchWitness (original (normalM p)) i)=_;rw [(normalFields p).2.1]
  · rw [ite_eq_right k,ite_eq_right k,chooseE,oneE,Equations.proj]
    change cond (mode (normalM p)) _ _=_
    rw [(normalFields p).1,condZ,eqIfE']
    simp only [oneE,twoE,Equations.proj,fE,constE,normal,pairE,Equations.zero,addMarkerExact]
    change (if F (Identity.ruleM (original (normalM p)) i)=lit 3 then normalM (addMarker (Identity.nextM (original (normalM p)) i) i) else NormalizedIdentity.nextM (normalM p) i)=_
    rw [(normalFields p).2.1]
theorem nextPayloadPending (p i j:M):nextPayload (pendingM p i) j=NormalizedIdentity.nextM (pendingM p i) j:=by
  unfold nextPayload nextPayloadPR at2
  rw [eqIfE',constE]
  change (if nextKind (pendingM p i) j=O then _ else _)=_
  rw [nextKindPending,ite_eq_right (show (Z:M)≠O from fun e=>Equations.nz _ e.symm),chooseE,oneE,Equations.proj]
  change cond (mode (pendingM p i)) _ _=_
  rw [(pendingFields p i).1,condNZ (show (O:M)≠Z from Equations.nz _)];rfl

/-- Proper selected rule keeps the original tag and witness. Only the left
existential premise is the actual positive numerical resource literal. -/
def rulePR :PR 2:=
  let s:=PR.proj (0:Fin 2)
  let i:=PR.proj (1:Fin 2)
  let p:=one originalP s
  let w:=two Identity.branchWitnessPR p i
  eqIf nextKindPR (constant 1) (view (constant 4) (one Identity.selectedPrincipalPR p) w (memberPR w)) NormalizedIdentity.rulePR

def ruleM (s i:M):M:=at2 rulePR s i
theorem ruleExact (s i:M):ruleM s i=if nextKind s i=O then viewM (lit 4) (Identity.selectedPrincipal (original s)) (Identity.branchWitness (original s) i) (included (Identity.branchWitness (original s) i)) else NormalizedIdentity.ruleM s i:=by
  unfold ruleM rulePR at2
  simp only [eqIfE',view,pairE,constE,memberPR,oneE,twoE,Equations.proj]
  rfl

#print axioms guardExact
#print axioms nextPayloadNormal
#print axioms ruleExact
end PALogic.Spec.PA.Signed.ResourceIdentity
