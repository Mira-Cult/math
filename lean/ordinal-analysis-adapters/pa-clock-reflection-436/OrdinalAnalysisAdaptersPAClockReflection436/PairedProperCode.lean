import OrdinalAnalysisAdaptersPAClockReflection436.PairedProperGuard
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
namespace PALogic.Spec.PA.Signed.PairedProper
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.PairedIdentity
open PALogic.Spec.PA.Signed.NormalizedIdentity
open Aperture.PRA.LiteralDiagonal.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M] {k:Nat}
attribute [local instance] Classical.propDecidable
attribute [local irreducible] principalPR

abbrev absent (n:M):M:=pairN (lit 3) n
def MarkerOK (q:M):Prop:=Identity.phM (G q)=O→F (PairedIdentity.plusM (G q))=lit 5→member (absent (Identity.replyM (G q))) (Identity.seqM (G q))
def admitted (q:M):Prop:=pairedValid q∧MarkerOK q
def Valid (s:M):Prop:= admitted (original s) ∧
  (mode s=Z∨mode s=O∧F (pairRule (G (original s)) (reply s))=lit 2)

def rawMarkerPR : PR 1 :=
  eqIf phase (constant 1) (eqIf (one first plus) (constant 5)
    (two memberPR' (absentPR saved) word) (constant 1)) (constant 1)

def guardPR : PR 1 :=
  let p:=originalP
  let r:=two pairRulePR (one actualP p) replyP
  eqIf (one rawGuardPR p) (constant 1)
    (eqIf (one rawMarkerPR p) (constant 1)
      (chooseZero modeP (constant 1)
        (eqIf modeP (constant 1) (eqIf (one first r) (constant 2) (constant 1) .zero) .zero))
      .zero) .zero

theorem rawMarkerExact (q:M):at1 rawMarkerPR q=O↔MarkerOK q:=by
  unfold rawMarkerPR at1
  simp only [eqIfE',constE,oneE,twoE,fE,absentPR,pairE,phase,plus,saved,word,actualP]
  change (if Identity.phM (G q)=O then
      if F (PairedIdentity.plusM (G q))=lit 5 then
        at2 memberPR' (absent (Identity.replyM (G q))) (Identity.seqM (G q)) else O else O)=O↔_
  unfold MarkerOK member
  by_cases h:Identity.phM (G q)=O <;> by_cases t:F (PairedIdentity.plusM (G q))=lit 5 <;> simp [h,t]

theorem guardExact (s:M):at1 guardPR s=O↔Valid s:=by
  unfold guardPR at1
  simp only [eqIfE',oneE,twoE,fE,chooseE,constE,Equations.zero]
  change (if at1 rawGuardPR (original s)=O then
    if at1 rawMarkerPR (original s)=O then
      cond (mode s) O (if mode s=O then if F (pairRule (G (original s)) (reply s))=lit 2 then O else Z else Z)
      else Z else Z)=O↔_
  rw [rawGuardExact,rawMarkerExact]
  unfold Valid admitted
  by_cases h:pairedValid (original s) <;> by_cases m:MarkerOK (original s)
  · rw [ite_eq_left h,ite_eq_left m]
    by_cases z:mode s=Z
    · rw [z,condZ];simp [h,m]
    · rw [condNZ z]
      by_cases o:mode s=O <;> by_cases t:F (pairRule (G (original s)) (reply s))=lit 2 <;>
        simp [h,m,z,o,t,show (Z:M)≠O from fun e=>Equations.nz _ e.symm,show (O:M)≠Z from Equations.nz _]
  · simp [h,m,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
  · simp [h,m,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
  · simp [h,m,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]

theorem normalValid (q:M)(h:admitted q):Valid (normalM q):=by
  unfold Valid;rw [(normalFields q).1,(normalFields q).2.1];exact ⟨h,.inl rfl⟩
theorem pendingValid (q i:M)(h:admitted q)(t:F (pairRule (G q) i)=lit 2):Valid (pendingM q i):=by
  unfold Valid;rw [(pendingFields q i).1,(pendingFields q i).2.1,(pendingFields q i).2.2];exact ⟨h,.inr ⟨rfl,t⟩⟩

theorem casesValid (s:M)(h:Valid s):
    (∃ q,admitted q∧s=normalM q)∨
    (∃ q i,admitted q∧F (pairRule (G q) i)=lit 2∧s=pendingM q i):=by
  rcases h with ⟨h,z|⟨o,t⟩⟩
  · refine .inl ⟨original s,h,?_⟩
    rw [normalM,originalExact,z,condZ,←z,modeExact,decodePair]
  · refine .inr ⟨original s,reply s,h,t,?_⟩
    rw [pendingM,originalExact,replyExact,o,condNZ (show (O:M)≠Z from Equations.nz _),
      condNZ (show (O:M)≠Z from Equations.nz _),decodePair,←o,modeExact,decodePair]

def endPR : PR 1 :=
  let q:=originalP
  let p:=one actualP q
  let w:=one Identity.seqP p
  chooseZero modeP w (Identity.prepend (Identity.lhsView (two pairRulePR p replyP)) w)
def endM (s:M):M:=at1 endPR s
theorem endNormal (q:M):endM (normalM q)=Identity.seqM (G q):=by
  unfold endM endPR at1
  rw [chooseE]
  change cond (mode (normalM q)) _ _=_
  rw [(normalFields q).1,condZ]
  simp only [oneE]
  change Identity.seqM (G (original (normalM q)))=_
  rw [(normalFields q).2.1]
theorem endPending (q i:M):endM (pendingM q i)=consN (F (G (pairRule (G q) i))) (Identity.seqM (G q)):=by
  unfold endM endPR at1
  rw [chooseE]
  change cond (mode (pendingM q i)) _ _=_
  rw [(pendingFields q i).1,condNZ (show (O:M)≠Z from Equations.nz _)]
  simp only [Identity.prepend,Identity.lhsView,incE,pairE,oneE,twoE,fE,gE]
  change consN (F (G (pairRule (G (original (pendingM q i))) (reply (pendingM q i))))) (Identity.seqM (G (original (pendingM q i))))=_
  rw [(pendingFields q i).2.1,(pendingFields q i).2.2]

/-- Insert the actual negative membership marker into the old paired
state's sequent, keeping the mate witness and all other raw fields. -/
def addMarkerPR (q n:PR k):PR k:=
  let p:=one second q
  pair (one first q) (pairNode (one Identity.phaseP p) (one plusP p) (one minusP p)
    (Identity.prepend (absentPR n) (one Identity.seqP p)) (one Identity.replyP p))
def addMarker (q n:M):M:=pairN (F q) (pairNodeM (Identity.phM (G q)) (PairedIdentity.plusM (G q)) (minusM (G q))
  (consN (absent n) (Identity.seqM (G q))) (Identity.replyM (G q)))
theorem addMarkerExact (q n:PR k)(v:Fin k→M):eval (addMarkerPR q n) v=addMarker (eval q v) (eval n v):=by
  unfold addMarkerPR addMarker
  simp only [pairE,pairNodeExact,Identity.prepend,incE,absentPR,constE,oneE,fE,gE];rfl

theorem markerFields (q n:M):
    F (addMarker q n)=F q ∧ Identity.phM (G (addMarker q n))=Identity.phM (G q) ∧
    PairedIdentity.plusM (G (addMarker q n))=PairedIdentity.plusM (G q) ∧
    minusM (G (addMarker q n))=minusM (G q) ∧
    Identity.seqM (G (addMarker q n))=consN (absent n) (Identity.seqM (G q)) ∧
    Identity.replyM (G (addMarker q n))=Identity.replyM (G q):=by
  unfold addMarker
  rw [fstPair,sndPair]
  exact ⟨rfl,pairNodeFields ..⟩

theorem addMarkerValid (q n:M)(h:pairedValid q):pairedValid (addMarker q n):=by
  obtain ⟨d,ph,ap,bn,w,j⟩:=markerFields q n
  unfold pairedValid MateData.RealizesQF at h ⊢
  rw [d,ap,bn]
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  unfold sequentValid at ⊢
  rw [ph,ap,bn,w,j]
  have old:=h.2.2.2
  refine ⟨memberTail _ _ _ old.1,memberTail _ _ _ old.2.1,old.2.2.1,?_⟩
  intro o;have r:=old.2.2.2 o
  exact ⟨r.1,memberTail _ _ _ r.2.1,fun t=>memberTail _ _ _ (r.2.2 t)⟩

theorem addMarkerCount (q n:M):pairedCount (addMarker q n)=pairedCount q:=by
  unfold pairedCount
  rw [pairCountExact,pairCountExact,(markerFields q n).2.1,(markerFields q n).2.2.1]

/-- Real selected resource premise of the negative universal, not a
synthetic terminal or unrestricted branch. -/
def nextKindPR : PR 2:=
  let s:PR 2:=.proj 0
  let p:=one actualP (one originalP s)
  chooseZero (one modeP s)
    (eqIf (one first (two pairRulePR p (.proj 1))) (constant 4)
      (chooseZero (.proj 1) (constant 1) .zero) .zero) .zero
def nextKind (s i:M):M:=at2 nextKindPR s i
theorem nextKindNormal (q i:M):nextKind (normalM q) i=if F (pairRule (G q) i)=lit 4∧i=Z then O else Z:=by
  unfold nextKind nextKindPR at2
  rw [chooseE,oneE,Equations.proj]
  change cond (mode (normalM q)) _ _=_
  rw [(normalFields q).1,condZ,eqIfE']
  simp only [oneE,twoE,Equations.proj,constE,fE,Equations.zero,chooseE]
  change (if F (pairRule (G (original (normalM q))) i)=lit 4 then cond i O Z else Z)=_
  rw [(normalFields q).2.1]
  by_cases t:F (pairRule (G q) i)=lit 4 <;> by_cases z:i=Z <;> simp [t,z,condZ,condNZ]
theorem nextKindPending (q i j:M):nextKind (pendingM q i) j=Z:=by
  unfold nextKind nextKindPR at2
  rw [chooseE,oneE,Equations.proj]
  change cond (mode (pendingM q i)) _ _=_
  rw [(pendingFields q i).1,condNZ (show (O:M)≠Z from Equations.nz _),Equations.zero]

def nextPayloadPR : PR 2:=
  let s:PR 2:=.proj 0
  let i:PR 2:=.proj 1
  let q:=one originalP s
  let p:=one actualP q
  let tag:=one first (two pairRulePR p i)
  let step:=two pairedAdvancePR q i
  eqIf nextKindPR (constant 1) (ResourceIdentity.resourceLeafPR (two pairWitnessPR p i))
    (chooseZero (one modeP s)
      (eqIf tag (constant 2) (pending q i)
        (eqIf tag (constant 3) (normal (addMarkerPR step i)) (normal step)))
      (normal (two pairedAdvancePR q (one replyP s))))

def nextPayload (s i:M):M:=at2 nextPayloadPR s i
theorem nextPayloadNormal (q i:M):nextPayload (normalM q) i=
   if nextKind (normalM q) i=O then ResourceIdentity.resourceLeaf (pairWitness (G q) i) else
   if F (pairRule (G q) i)=lit 2 then pendingM q i else
   if F (pairRule (G q) i)=lit 3 then normalM (addMarker (pairedAdvance q i) i) else normalM (pairedAdvance q i):=by
  unfold nextPayload nextPayloadPR at2
  rw [eqIfE',constE,ResourceIdentity.resourceLeafExact]
  change (if nextKind (normalM q) i=O then _ else _)=_
  by_cases k:nextKind (normalM q) i=O
  · rw [ite_eq_left k,ite_eq_left k]
    simp only [twoE,oneE,Equations.proj]
    change ResourceIdentity.resourceLeaf (pairWitness (G (original (normalM q))) i)=_
    rw [(normalFields q).2.1]
  · rw [ite_eq_right k,ite_eq_right k,chooseE,oneE,Equations.proj]
    change cond (mode (normalM q)) _ _=_
    rw [(normalFields q).1,condZ]
    simp only [eqIfE',constE,oneE,twoE,fE,Equations.proj,normal,pending,pairE,Equations.zero,addMarkerExact]
    change (if F (pairRule (G (original (normalM q))) i)=lit 2 then pendingM (original (normalM q)) i else
      if F (pairRule (G (original (normalM q))) i)=lit 3 then normalM (addMarker (pairedAdvance (original (normalM q)) i) i) else normalM (pairedAdvance (original (normalM q)) i))=_
    rw [(normalFields q).2.1]

theorem nextPayloadPending (q i j:M):nextPayload (pendingM q i) j=normalM (pairedAdvance q i):=by
  unfold nextPayload nextPayloadPR at2
  rw [eqIfE',constE]
  change (if nextKind (pendingM q i) j=O then _ else _)=_
  rw [nextKindPending,ite_eq_right (show (Z:M)≠O from fun e=>Equations.nz _ e.symm),chooseE,oneE,Equations.proj]
  change cond (mode (pendingM q i)) _ _=_
  rw [(pendingFields q i).1,condNZ (show (O:M)≠Z from Equations.nz _)]
  simp only [normal,pairE,oneE,twoE,Equations.proj,Equations.zero]
  change normalM (pairedAdvance (original (pendingM q i)) (reply (pendingM q i)))=_
  rw [(pendingFields q i).2.1,(pendingFields q i).2.2]

#print axioms guardExact
#print axioms addMarkerValid
#print axioms nextPayloadNormal
end PALogic.Spec.PA.Signed.PairedProper
