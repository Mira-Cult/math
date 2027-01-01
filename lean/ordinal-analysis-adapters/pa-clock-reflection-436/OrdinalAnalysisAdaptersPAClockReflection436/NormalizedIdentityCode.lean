import OrdinalAnalysisAdaptersPAClockReflection436.SmallRankSplit
import OrdinalAnalysisAdaptersPAClockReflection436.IdentityRuleReadback
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.NormalizedIdentity
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

/-- The inserted disjunction phase stores the actual original identity
state and its actual reply. No proof node or intermediate sequent is
chosen by a host search. -/
def normal {k:Nat}(p:PR k):PR k:=pair .zero p
def pending {k:Nat}(p i:PR k):PR k:=pair (constant 1) (pair p i)
def normalM (p:M):M:=pairN Z p
def pendingM (p i:M):M:=pairN O (pairN p i)
def modeP :PR 1:=first
def originalP :PR 1:=chooseZero first second (one first second)
def replyP :PR 1:=chooseZero first .zero (one second second)
def original (s:M):M:=at1 originalP s
def reply (s:M):M:=at1 replyP s
def mode (s:M):M:=at1 modeP s

theorem modeExact (p:M):mode p=F p:=rfl
theorem originalExact (p:M):original p=cond (mode p) (G p) (F (G p)) := by
  unfold original originalP at1
  rw [chooseE,oneE,fE]
  rfl
theorem replyExact (p:M):reply p=cond (mode p) Z (G (G p)) := by
  unfold reply replyP at1
  rw [chooseE,oneE,gE,Equations.zero]
  rfl

theorem normalFields (p:M):mode (normalM p)=Z∧original (normalM p)=p∧reply (normalM p)=Z := by
  rw [originalExact,replyExact,modeExact,normalM,fstPair,sndPair,condZ,condZ]
  exact ⟨rfl,rfl,rfl⟩

theorem pendingFields (p i:M):mode (pendingM p i)=O∧original (pendingM p i)=p∧reply (pendingM p i)=i := by
  rw [originalExact,replyExact,modeExact,pendingM,fstPair,sndPair,fstPair,sndPair,condNZ (show (O:M)≠Z from Equations.nz _),condNZ (show (O:M)≠Z from Equations.nz _)]
  exact ⟨rfl,rfl,rfl⟩

def Valid (s:M):Prop :=
  (mode s=Z∧Identity.identityAdmitted (original s))∨
    (mode s=O∧Identity.identityAdmitted (original s)∧F (Identity.ruleM (original s) (reply s))=lit 2)

def guardPR :PR 1 :=
  let p:=originalP
  let r:=two Identity.rulePR p replyP
  eqIf (one Identity.idCheckPR p) (constant 1)
    (chooseZero modeP (constant 1)
      (eqIf modeP (constant 1) (eqIf (one first r) (constant 2) (constant 1) .zero) .zero)) .zero

theorem guardExact (s:M):at1 guardPR s=O↔Valid s := by
  unfold guardPR at1
  simp only [eqIfE',oneE,twoE,Equations.proj,chooseE,constE,fE,Equations.zero]
  change (if Identity.identityAdmitted (original s) then
    cond (mode s) O (if mode s=O then if F (Identity.ruleM (original s) (reply s))=lit 2 then O else Z else Z) else Z)=O↔_
  unfold Valid
  by_cases h:Identity.identityAdmitted (original s)
  · rw [ite_eq_left h]
    by_cases z:mode s=Z
    · rw [z,condZ];simp [h]
    · rw [condNZ z]
      by_cases o:mode s=O <;> by_cases r:F (Identity.ruleM (original s) (reply s))=lit 2 <;>
        simp [h,z,o,r,show (Z:M)≠O from fun e=>Equations.nz _ e.symm,show (O:M)≠Z from Equations.nz _]
  · simp [h,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]

theorem normalValid (p:M)(h:Identity.identityAdmitted p):Valid (normalM p) := by
  obtain ⟨z,e,_⟩:=normalFields p
  exact .inl ⟨z,e.symm ▸ h⟩
theorem pendingValid (p i:M)(h:Identity.identityAdmitted p)(tag:F (Identity.ruleM p i)=lit 2):Valid (pendingM p i) := by
  obtain ⟨o,e,j⟩:=pendingFields p i
  exact .inr ⟨o,e.symm ▸ h,by rw [e,j];exact tag⟩
theorem casesValid (s:M)(h:Valid s):
    (∃ p,Identity.identityAdmitted p∧s=normalM p)∨
    (∃ p i,Identity.identityAdmitted p∧F (Identity.ruleM p i)=lit 2∧s=pendingM p i) := by
  rcases h with ⟨z,h⟩|⟨o,h,t⟩
  · refine .inl ⟨original s,h,?_⟩
    have e:original s=G s:=by rw [originalExact,z,condZ]
    rw [normalM,e,←z,modeExact]
    exact (decodePair s).symm
  · refine .inr ⟨original s,reply s,h,t,?_⟩
    have e:original s=F (G s):=by rw [originalExact,o,condNZ (show (O:M)≠Z from Equations.nz _)]
    have j:reply s=G (G s):=by rw [replyExact,o,condNZ (show (O:M)≠Z from Equations.nz _)]
    rw [pendingM,e,j,decodePair,←o,modeExact]
    exact (decodePair s).symm

def endPR :PR 1 :=
  let p:=originalP
  let w:=one Identity.seqP p
  chooseZero modeP w (Identity.prepend (Identity.lhsView (two Identity.rulePR p replyP)) w)
def endM (s:M):M:=at1 endPR s
theorem endNormal (p:M):endM (normalM p)=Identity.seqM p := by
  unfold endM endPR at1
  rw [chooseE]
  change cond (mode (normalM p)) _ _=_
  rw [(normalFields p).1,condZ,oneE]
  change Identity.seqM (original (normalM p))=_
  rw [(normalFields p).2.1]
theorem endPending (p i:M):endM (pendingM p i)=consN (F (G (Identity.ruleM p i))) (Identity.seqM p) := by
  unfold endM endPR at1
  rw [chooseE]
  change cond (mode (pendingM p i)) _ _=_
  rw [(pendingFields p i).1,condNZ (show (O:M)≠Z from Equations.nz _)]
  simp only [Identity.prepend,Identity.lhsView,incE,pairE,oneE,twoE,fE,gE]
  change consN (F (G (Identity.ruleM (original (pendingM p i)) (reply (pendingM p i)))))
    (Identity.seqM (original (pendingM p i)))=_
  rw [(pendingFields p i).2.1,(pendingFields p i).2.2]

def nextPR :PR 2 :=
  let s:=PR.proj (0:Fin 2)
  let i:=PR.proj (1:Fin 2)
  let p:=one originalP s
  let mode:=one modeP s
  let tag:=one first (two Identity.rulePR p i)
  chooseZero mode
    (eqIf tag (constant 2) (pending p i) (normal (two Identity.nextPR p i)))
    (normal (two Identity.nextPR p (one replyP s)))
def nextM (s i:M):M:=at2 nextPR s i

theorem nextNormal (p i:M):nextM (normalM p) i=
    if F (Identity.ruleM p i)=lit 2 then pendingM p i else normalM (Identity.nextM p i) := by
  unfold nextM nextPR at2
  rw [chooseE,oneE,Equations.proj]
  change cond (mode (normalM p)) _ _=_
  rw [(normalFields p).1,condZ,eqIfE']
  simp only [normal,pending,oneE,twoE,Equations.proj,constE,pairE,fE,Equations.zero]
  change (if F (Identity.ruleM (original (normalM p)) i)=lit 2 then pendingM (original (normalM p)) i
    else normalM (Identity.nextM (original (normalM p)) i))=_
  rw [(normalFields p).2.1]

theorem nextPending (p i j:M):nextM (pendingM p i) j=normalM (Identity.nextM p i) := by
  unfold nextM nextPR at2
  rw [chooseE,oneE,Equations.proj]
  change cond (mode (pendingM p i)) _ _=_
  rw [(pendingFields p i).1,condNZ (show (O:M)≠Z from Equations.nz _)]
  simp only [normal,pairE,oneE,twoE,Equations.proj,Equations.zero]
  change normalM (Identity.nextM (original (pendingM p i)) (reply (pendingM p i)))=_
  rw [(pendingFields p i).2.1,(pendingFields p i).2.2]

#print axioms guardExact
#print axioms nextNormal
#print axioms nextPending
end PALogic.Spec.PA.Signed.NormalizedIdentity
