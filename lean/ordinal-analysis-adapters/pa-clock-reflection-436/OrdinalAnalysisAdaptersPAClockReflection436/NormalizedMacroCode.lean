import OrdinalAnalysisAdaptersPAClockReflection436.RawMacroFamily
import OrdinalAnalysisAdaptersPAClockReflection436.ProperResource
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.NormalizedMacro
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Parametric
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity
open PALogic.Spec.PA.Signed.MacroPrefix
open PALogic.Spec.PA.Signed.MacroPrefix.RawFamily
open BeeperPA.Ordinal.Coding.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M] {k:Nat}
attribute [local instance] Classical.propDecidable

/-- Proper macro state keeps the literal original macro state and the
extra numerical absence roster. Phase 1 additionally records the
actual raw reply for the second half of a two-disjunct step. -/
def normal (p r:PR k):PR k:=pair .zero (pair p r)
def pending (p r j:PR k):PR k:=pair (constant 1) (pair p (pair r j))
def normalM (p r:M):M:=pairN Z (pairN p r)
def pendingM (p r j:M):M:=pairN O (pairN p (pairN r j))
def modeP :PR 1:=first
def originalP :PR 1:=one first second
def rosterP :PR 1:=chooseZero first (one second second) (one first (one second second))
def replyP :PR 1:=chooseZero first .zero (one second (one second second))
def mode (s:M):M:=at1 modeP s
def original (s:M):M:=at1 originalP s
def roster (s:M):M:=at1 rosterP s
def reply (s:M):M:=at1 replyP s

theorem normalRead (p r:PR k)(v:Fin k→M):eval (normal p r) v=normalM (eval p v) (eval r v):=by unfold normal normalM;simp only [pairE,Equations.zero]
theorem pendingRead (p r j:PR k)(v:Fin k→M):eval (pending p r j) v=pendingM (eval p v) (eval r v) (eval j v):=by unfold pending pendingM;simp only [pairE,constE];rfl
theorem modeExact (s:M):mode s=F s:=rfl
theorem originalExact (s:M):original s=F (G s):=by unfold original originalP at1;rw [oneE,fE];rfl
theorem rosterExact (s:M):roster s=cond (mode s) (G (G s)) (F (G (G s))):=by unfold roster rosterP at1;rw [chooseE];simp only [oneE,fE,gE];rfl
theorem replyExact (s:M):reply s=cond (mode s) Z (G (G (G s))):=by unfold reply replyP at1;rw [chooseE];simp only [oneE,fE,gE,Equations.zero];rfl
theorem normalFields (p r:M):mode (normalM p r)=Z∧original (normalM p r)=p∧roster (normalM p r)=r∧reply (normalM p r)=Z:=by
  rw [modeExact,originalExact,rosterExact,replyExact,modeExact];unfold normalM
  simp only [fstPair,sndPair,condZ,true_and]
theorem pendingFields (p r j:M):mode (pendingM p r j)=O∧original (pendingM p r j)=p∧roster (pendingM p r j)=r∧reply (pendingM p r j)=j:=by
  rw [modeExact,originalExact,rosterExact,replyExact,modeExact];unfold pendingM
  simp only [fstPair,sndPair,condNZ (show (O:M)≠Z from Equations.nz _),true_and]

def Valid (f:RawFamily)(s:M):Prop:=f.valid (original s)∧f.marked (original s) (roster s)∧
  (mode s=Z∨mode s=O∧f.tagM (original s) (reply s)=lit 8)
def guardPR (f:RawFamily):PR 1:=
  let p:=originalP
  let mark:=two f.marker p rosterP
  eqIf (one f.guard p) (constant 1)
    (eqIf mark (constant 1) (chooseZero modeP (constant 1)
      (eqIf modeP (constant 1) (eqIf (one first (two f.rule p replyP)) (constant 8) (constant 1) .zero) .zero)) .zero) .zero
theorem guardExact (f:RawFamily)(s:M):at1 (guardPR f) s=O↔Valid f s:=by
  unfold guardPR at1
  simp only [eqIfE',oneE,twoE,constE,Equations.zero,chooseE,fE]
  change (if f.valid (original s) then if f.marked (original s) (roster s) then
    cond (mode s) O (if mode s=O then if f.tagM (original s) (reply s)=lit 8 then O else Z else Z) else Z else Z)=O↔_
  unfold Valid
  by_cases h:f.valid (original s) <;> by_cases m:f.marked (original s) (roster s)
  · rw [ite_eq_left h,ite_eq_left m]
    by_cases z:mode s=Z
    · rw [z,condZ];simp [h,m]
    · rw [condNZ z];by_cases o:mode s=O <;> by_cases t:f.tagM (original s) (reply s)=lit 8 <;> simp [h,m,z,o,t,show (Z:M)≠O from fun e=>Equations.nz _ e.symm,show (O:M)≠Z from Equations.nz _]
  · simp [h,m,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
  · simp [h,m,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
  · simp [h,m,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]

theorem normalValid (f:RawFamily)(p r:M)(h:f.valid p)(m:f.marked p r):Valid f (normalM p r):=by
  unfold Valid;rw [(normalFields p r).1,(normalFields p r).2.1,(normalFields p r).2.2.1];exact ⟨h,m,.inl rfl⟩
theorem pendingValid (f:RawFamily)(p r j:M)(h:f.valid p)(m:f.marked p r)(t:f.tagM p j=lit 8):Valid f (pendingM p r j):=by
  unfold Valid;rw [(pendingFields p r j).1,(pendingFields p r j).2.1,(pendingFields p r j).2.2.1,(pendingFields p r j).2.2.2];exact ⟨h,m,.inr ⟨rfl,t⟩⟩

theorem casesValid (f:RawFamily)(s:M)(h:Valid f s):
    (∃ p r,f.valid p∧f.marked p r∧s=normalM p r)∨(∃ p r j,f.valid p∧f.marked p r∧f.tagM p j=lit 8∧s=pendingM p r j):=by
  rcases h with ⟨hp,hm,z|⟨o,t⟩⟩
  · refine .inl ⟨original s,roster s,hp,hm,?_⟩
    rw [normalM,originalExact,rosterExact,z,condZ,decodePair,←z,modeExact]
    exact (decodePair s).symm
  · refine .inr ⟨original s,roster s,reply s,hp,hm,t,?_⟩
    rw [pendingM,originalExact,rosterExact,replyExact,o,condNZ (show (O:M)≠Z from Equations.nz _),condNZ (show (O:M)≠Z from Equations.nz _),decodePair,decodePair,←o,modeExact]
    exact (decodePair s).symm

def wordWithRoster (f:RawFamily)(p r:PR k):PR k:=two appendPR r (one f.endWord p)
def endPR (f:RawFamily):PR 1:=
  let p:=originalP
  let w:=wordWithRoster f p rosterP
  chooseZero modeP w (Identity.prepend (one second (one second (one second (two f.rule p replyP)))) w)
def endM (f:RawFamily)(s:M):M:=at1 (endPR f) s
theorem endNormal (f:RawFamily)(p r:M):endM f (normalM p r)=appendM r (f.endM p):=by
  unfold endM endPR at1
  rw [chooseE];change cond (mode (normalM p r)) _ _=_
  rw [(normalFields p r).1,condZ,wordWithRoster,twoE,oneE]
  change appendM (roster (normalM p r)) (f.endM (original (normalM p r)))=_
  rw [(normalFields p r).2.1,(normalFields p r).2.2.1]
theorem endPending (f:RawFamily)(p r j:M):endM f (pendingM p r j)=consN (G (G (G (f.ruleM p j)))) (appendM r (f.endM p)):=by
  unfold endM endPR at1
  rw [chooseE];change cond (mode (pendingM p r j)) _ _=_
  rw [(pendingFields p r j).1,condNZ (show (O:M)≠Z from Equations.nz _)]
  simp only [Identity.prepend,wordWithRoster,incE,pairE,oneE,twoE,gE]
  change consN (G (G (G (f.ruleM (original (pendingM p r j)) (reply (pendingM p r j)))))) (appendM (roster (pendingM p r j)) (f.endM (original (pendingM p r j))))=_
  rw [(pendingFields p r j).2.1,(pendingFields p r j).2.2.1,(pendingFields p r j).2.2.2]

/-- Augment an exiting ordinary identity state by the retained resource
roster. All other fields remain literally identical. -/
def attachRosterPR (q r:PR k):PR k:=Identity.node (one Identity.phaseP q) (one Identity.formP q) (two appendPR r (one Identity.seqP q)) (one Identity.replyP q)
def attachRoster (q r:M):M:=Identity.nodeM (Identity.phM q) (Identity.formM q) (appendM r (Identity.seqM q)) (Identity.replyM q)
theorem attachRead (q r:PR k)(v:Fin k→M):eval (attachRosterPR q r) v=attachRoster (eval q v) (eval r v):=by unfold attachRosterPR attachRoster;simp only [Identity.nodeExact,oneE,twoE];rfl
theorem attachFields (q r:M):Identity.phM (attachRoster q r)=Identity.phM q∧Identity.formM (attachRoster q r)=Identity.formM q∧Identity.seqM (attachRoster q r)=appendM r (Identity.seqM q)∧Identity.replyM (attachRoster q r)=Identity.replyM q:=Identity.nodeFields ..
theorem attachCount (q r:M):Identity.countM (attachRoster q r)=Identity.countM q:=by rw [Identity.countExact,Identity.countExact,(attachFields q r).1,(attachFields q r).2.1]
theorem attachAdmitted (q r:M)(h:Identity.identityAdmitted q):Identity.identityAdmitted (attachRoster q r):=by
  apply (Identity.identityAdmittedExact _).mpr
  have hp:Identity.validIdentity q:=(Identity.identityAdmittedExact _).mp h
  obtain ⟨ph,fo,se,re⟩:=attachFields q r
  unfold Identity.validIdentity
  rw [ph,fo,se]
  refine ⟨hp.1,(memberAppend _ _ _).mpr (.inr hp.2.1),(memberAppend _ _ _).mpr (.inr hp.2.2.1),hp.2.2.2.1,?_⟩
  intro o
  have old:=hp.2.2.2.2 o
  unfold Identity.positivePending Identity.positiveView at old ⊢
  rw [fo,re,se]
  exact ⟨old.1,(memberAppend _ _ _).mpr (.inr old.2.1),fun t=>(memberAppend _ _ _).mpr (.inr (old.2.2 t))⟩

#print axioms guardExact
#print axioms attachAdmitted
end PALogic.Spec.PA.Signed.NormalizedMacro
