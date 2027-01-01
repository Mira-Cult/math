import OrdinalAnalysisAdaptersPAClockReflection436.IdentityRuleReadback
import OrdinalAnalysisAdaptersPAClockReflection436.IdentityProofLeaf
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.PairedIdentity
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M] {k:Nat}
attribute [local instance] Classical.propDecidable
attribute [local irreducible] principalPR logicalSizePR
/-- The paired identity state stores distinct raw positive/negative
formula codes. Its phase, retained sequent and reply use the exact
same packing as ordinary identity. This is needed when source terms
are closed but not literally numerals. -/
def plusP :PR 1:=one first formP
def minusP :PR 1:=one second formP
def plusM (p:M):M:=at1 plusP p
def minusM (p:M):M:=at1 minusP p
def pairNode (ph a b w n:PR k):PR k:=node ph (Aperture.Code.pair a b) w n
def pairNodeM (ph a b w n:M):M:=nodeM ph (pairN a b) w n

theorem pairNodeExact (ph a b w n:PR k)(v:Fin k→M):eval (pairNode ph a b w n) v=pairNodeM (eval ph v) (eval a v) (eval b v) (eval w v) (eval n v):=by unfold pairNode pairNodeM;rw [nodeExact,pairE]
theorem pairNodeFields (ph a b w n:M):
    let p:=pairNodeM ph a b w n
    phM p=ph∧plusM p=a∧minusM p=b∧seqM p=w∧replyM p=n:=by
  dsimp only
  obtain ⟨hph,hf,hw,hn⟩:=nodeFields ph (pairN a b) w n
  unfold plusM minusM plusP minusP at1
  rw [oneE,oneE]
  change phM _=ph∧at1 first (formM (pairNodeM ph a b w n))=a∧at1 second (formM (pairNodeM ph a b w n))=b∧seqM _=w∧replyM _=n
  rw [pairNodeM,hf,fE,gE,fstPair,sndPair]
  exact ⟨hph,rfl,rfl,hw,hn⟩

def pairRulePR :PR 2:=
  let p:=PR.proj (0:Fin 2)
  let ph:=one phaseP p
  two principalPR (chooseZero ph (positivePR (one plusP p)) (negativePR (one minusP p)))
    (chooseZero ph (.proj 1) (one replyP p))
def pairRule (p i:M):M:=at2 pairRulePR p i

theorem pairRulePos (p i:M)(h:phM p=Z):pairRule p i=principalM (rawPos (plusM p)) i:=by
  unfold pairRule pairRulePR at2; simp only [twoE,chooseE,oneE,Equations.proj,positivePR,negativePR,pairE,Equations.zero,constE]
  change at2 principalPR (cond (phM p) (rawPos (plusM p)) (rawNeg (minusM p))) (cond (phM p) i (replyM p))=_
  rw [h,condZ,condZ];rfl

theorem pairRuleNeg (p i:M)(h:phM p=O):pairRule p i=principalM (rawNeg (minusM p)) (replyM p):=by
  unfold pairRule pairRulePR at2; simp only [twoE,chooseE,oneE,Equations.proj,positivePR,negativePR,pairE,Equations.zero,constE]
  change at2 principalPR (cond (phM p) (rawPos (plusM p)) (rawNeg (minusM p))) (cond (phM p) i (replyM p))=_
  rw [h,condNZ (show (O:M)≠Z from Equations.nz _),condNZ (show (O:M)≠Z from Equations.nz _)];rfl

/-- Two-stage local selector: the positive principal is expanded first,
and its chosen universal reply is saved. The negative principal then
chooses the paired child, with branch index only at conjunctions.
The child's two codes are swapped iff the negative principal's child
has positive sign. -/
def pairNextPR :PR 2:=
  let p:=PR.proj (0:Fin 2)
  let a:=one plusP p;let b:=one minusP p;let w:=one seqP p
  let r:=two pairRulePR p (.proj 1)
  let tag:=one first r
  let l:=lhsView r;let rr:=rhsView r
  let rp:=two principalPR (positivePR a) (one replyP p)
  let ch:=eqIf tag (constant 1) (chooseZero (.proj 1) l rr) l
  let cp:=eqIf tag (constant 1) (chooseZero (.proj 1) (lhsView rp) (rhsView rp)) (lhsView rp)
  chooseZero tag p
    (chooseZero (one phaseP p)
      (pairNode (constant 1) a b (prepend l (eqIf tag (constant 2) (prepend rr w) w)) (.proj 1))
      (pairNode .zero (chooseZero (one first ch) (one second ch) (one second cp))
        (chooseZero (one first ch) (one second cp) (one second ch)) (prepend ch w) .zero))
def pairNext (p i:M):M:=at2 pairNextPR p i

/-- All original principal views remain literal in the positive step. -/
theorem pairNextPos (p i:M)(h:phM p=Z)(nz:F (pairRule p i)≠Z):
    pairNext p i=pairNodeM O (plusM p) (minusM p)
      (consN (F (G (pairRule p i))) (if F (pairRule p i)=lit 2 then consN (G (G (pairRule p i))) (seqM p) else seqM p)) i:=by
  unfold pairNext pairNextPR at2
  let v:=push p (push i Fin.elim0)
  change eval _ v=_
  have vp:eval (PR.proj 0) v=p:=by rw [Equations.proj];rfl
  have vr:eval (two pairRulePR (.proj 0) (.proj 1)) v=pairRule p i:=by rw [twoE,Equations.proj,Equations.proj];rfl
  have vk:eval (one first (two pairRulePR (.proj 0) (.proj 1))) v=F (pairRule p i):=by rw [oneE,fE,vr]
  rw [chooseE,vk,condNZ nz,chooseE,oneE,vp]
  change cond (phM p) _ _=_
  rw [h,condZ,pairNodeExact,constE]
  simp only [prepend,incE,pairE,lhsView,rhsView,oneE,fE,gE,vr,eqIfE',Equations.proj,constE]
  rfl

/-- Actual negative-phase step readback. Both code children come from
the original principal view at the stored common numeral reply. -/
theorem pairNextNeg (p i:M)(h:phM p=O)(nz:F (pairRule p i)≠Z):
    let rp:=principalM (rawPos (plusM p)) (replyM p)
    let rn:=pairRule p i
    let ch:=if F rn=O then if i=Z then F (G rn) else G (G rn) else F (G rn)
    let cp:=if F rn=O then if i=Z then F (G rp) else G (G rp) else F (G rp)
    pairNext p i=pairNodeM Z (if F ch=Z then G ch else G cp) (if F ch=Z then G cp else G ch) (consN ch (seqM p)) Z:=by
  dsimp only
  unfold pairNext pairNextPR at2
  let v:=push p (push i Fin.elim0)
  change eval _ v=_
  have vp:eval (PR.proj 0) v=p:=by rw [Equations.proj];rfl
  have vr:eval (two pairRulePR (.proj 0) (.proj 1)) v=pairRule p i:=by rw [twoE,Equations.proj,Equations.proj];rfl
  have vk:eval (one first (two pairRulePR (.proj 0) (.proj 1))) v=F (pairRule p i):=by rw [oneE,fE,vr]
  rw [chooseE,vk,condNZ nz,chooseE,oneE,vp]
  change cond (phM p) _ _=_
  rw [h,condNZ (show (O:M)≠Z from Equations.nz _),pairNodeExact,Equations.zero]
  simp only [prepend,incE,pairE,lhsView,rhsView,oneE,fE,gE,twoE,vr,eqIfE',chooseE,Equations.proj,constE,positivePR,Equations.zero]
  have v0:v 0=p:=rfl;have v1:v 1=i:=rfl
  simp only [v0,v1]
  have condIf (a b c:M):cond a b c=if a=Z then b else c:=by
    by_cases hz:a=Z
    · rw [hz,condZ,ite_eq_left rfl]
    · rw [condNZ hz,ite_eq_right hz]
  simp only [condIf,show (lit 1:M)=O from rfl]
  rfl
#print axioms pairRulePos
#print axioms pairNextPos
#print axioms pairNextNeg
end PALogic.Spec.PA.Signed.PairedIdentity
