import OrdinalAnalysisAdaptersPAClockReflection436.SignedPrincipal
import OrdinalAnalysisAdaptersPAClockReflection436.SequentMembership
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.Identity
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] principalPR logicalSizePR

/-- Finite operational code of the cut-free identity sequent proof:
stage 0 introduces the positive principal, stage 1 its dual. The
state retains the entire indexed sequent, and a universal reply is
recorded for the subsequent existential witness. -/
def phaseP :PR 1:=first
def formP :PR 1:=one first second
def seqP :PR 1:=one first (one second second)
def replyP :PR 1:=one second (one second second)
def node {k:Nat}(ph a w n:PR k):PR k:=pair ph (pair a (pair w n))
def nodeM (ph a w n:M):M:=pairN ph (pairN a (pairN w n))
def phM (p:M):M:=at1 phaseP p
def formM (p:M):M:=at1 formP p
def seqM (p:M):M:=at1 seqP p
def replyM (p:M):M:=at1 replyP p
private theorem atOne (f g:PR 1)(x:M):at1 (one f g) x=at1 f (at1 g x):=by unfold at1;rw [oneE];rfl
private theorem atFirst (a b:M):at1 first (pairN a b)=a:=fstPair _ _
private theorem atSecond (a b:M):at1 second (pairN a b)=b:=sndPair _ _
theorem nodeFields (ph a w n:M):
    let p:=nodeM ph a w n
    phM p=ph∧formM p=a∧seqM p=w∧replyM p=n := by
  simp only [phM,formM,seqM,replyM,phaseP,formP,seqP,replyP,nodeM,atOne,atFirst,atSecond,true_and,and_true]
theorem nodeExact {k:Nat}(ph a w n:PR k)(v:Fin k→M):
    eval (node ph a w n) v=nodeM (eval ph v) (eval a v) (eval w v) (eval n v) := by
  simp [node,nodeM,pairE]
def prepend {k:Nat}(a w:PR k):PR k:=inc (pair a w)
def startPR :PR 2:=node .zero (.proj 0) (prepend (positivePR (.proj 0)) (prepend (negativePR (.proj 0)) (.proj 1))) .zero
theorem startExact (a w:M):at2 startPR a w=nodeM Z a (consN (rawPos a) (consN (rawNeg a) w)) Z := by
  unfold startPR at2 prepend positivePR negativePR
  simp only [nodeExact,Equations.zero,Equations.proj,incE,pairE,constE]
  rfl
def rulePR :PR 2:=
  let p:=PR.proj (0:Fin 2)
  let a:=one formP p
  let ph:=one phaseP p
  two principalPR (chooseZero ph (positivePR a) (negativePR a)) (chooseZero ph (.proj 1) (one replyP p))
def ruleM (p i:M):M:=at2 rulePR p i
def lhsView {k:Nat}(p:PR k):PR k:=one first (one second p)
def rhsView {k:Nat}(p:PR k):PR k:=one second (one second p)
def selectBranchPR :PR 2:=
  let r:=two rulePR (.proj 0) (.proj 1)
  eqIf (one first r) (constant 1) (chooseZero (.proj 1) (lhsView r) (rhsView r)) (lhsView r)
theorem selectBranchExact (p i:M):at2 selectBranchPR p i=
    if F (ruleM p i)=O then if i=Z then F (G (ruleM p i)) else G (G (ruleM p i)) else F (G (ruleM p i)) := by
  unfold selectBranchPR at2
  rw [eqIfE']
  simp only [lhsView,rhsView,oneE,twoE,Equations.proj,fE,gE,constE]
  change (if F (ruleM p i)=O then _ else F (G (ruleM p i)))=_
  by_cases h:F (ruleM p i)=O
  · rw [ite_eq_left h,ite_eq_left h,chooseE,Equations.proj]
    simp only [lhsView,rhsView,oneE,twoE,Equations.proj,fE,gE]
    change cond i (F (G (ruleM p i))) (G (G (ruleM p i)))=_
    by_cases z:i=Z
    · rw [z,condZ,ite_eq_left (show (Z:M)=Z from rfl)]
    · rw [condNZ z,ite_eq_right z]
  · rw [ite_eq_right h,ite_eq_right h]
def nextPR :PR 2:=
  let p:=PR.proj (0:Fin 2)
  let a:=one formP p
  let w:=one seqP p
  let r:=two rulePR p (.proj 1)
  let k:=one first r
  let l:=lhsView r
  let rr:=rhsView r
  let ch:=two selectBranchPR p (.proj 1)
  chooseZero k p
    (chooseZero (one phaseP p)
      (node (constant 1) a (prepend l (eqIf k (constant 2) (prepend rr w) w)) (.proj 1))
      (node .zero (one second ch) (prepend ch w) .zero))
def nextM (p i:M):M:=at2 nextPR p i
theorem ruleAtZero (p i:M)(h:phM p=Z):ruleM p i=principalM (rawPos (formM p)) i := by
  unfold ruleM rulePR at2 positivePR negativePR
  simp only [twoE,chooseE,oneE,Equations.proj,pairE,Equations.zero,constE]
  change at2 principalPR (cond (phM p) (rawPos (formM p)) (rawNeg (formM p))) (cond (phM p) i (replyM p))=_
  rw [h,condZ,condZ];rfl
theorem ruleAtOne (p i:M)(h:phM p=O):ruleM p i=principalM (rawNeg (formM p)) (replyM p) := by
  unfold ruleM rulePR at2 positivePR negativePR
  simp only [twoE,chooseE,oneE,Equations.proj,pairE,Equations.zero,constE]
  change at2 principalPR (cond (phM p) (rawPos (formM p)) (rawNeg (formM p))) (cond (phM p) i (replyM p))=_
  rw [h,condNZ (show (O:M)≠Z from Equations.nz _),condNZ (show (O:M)≠Z from Equations.nz _)];rfl
theorem nextExact (p i:M):
    nextM p i=
      if F (ruleM p i)=Z then p else
        if phM p=Z then
          nodeM O (formM p) (consN (F (G (ruleM p i))) (if F (ruleM p i)=lit 2 then consN (G (G (ruleM p i))) (seqM p) else seqM p)) i
        else
          let c:=if F (ruleM p i)=O then if i=Z then F (G (ruleM p i)) else G (G (ruleM p i)) else F (G (ruleM p i))
          nodeM Z (G c) (consN c (seqM p)) Z := by
  unfold nextM nextPR at2
  let v:=push p (push i Fin.elim0)
  change eval _ v=_
  have vp:eval (PR.proj 0) v=p:=by rw [Equations.proj];rfl
  have vr:eval (two rulePR (.proj 0) (.proj 1)) v=ruleM p i:=by rw [twoE,Equations.proj,Equations.proj];rfl
  have vk:eval (one first (two rulePR (.proj 0) (.proj 1))) v=F (ruleM p i):=by rw [oneE,fE,vr]
  rw [chooseE,vk]
  by_cases hz:F (ruleM p i)=Z
  · rw [hz,condZ,vp,ite_eq_left (show (Z:M)=Z from rfl)]
  · rw [condNZ hz,ite_eq_right hz,chooseE,oneE,vp]
    change cond (phM p) _ _=_
    by_cases h:phM p=Z
    · rw [h,condZ,ite_eq_left rfl,nodeExact,constE,oneE,vp]
      simp only [prepend,incE,pairE,lhsView,rhsView,oneE,fE,gE,vr,eqIfE',Equations.proj,constE]
      have vi:v 1=i:=rfl
      have v0:v 0=p:=rfl
      simp only [vi,v0]
      rfl
    · rw [condNZ h,ite_eq_right h,nodeExact,Equations.zero]
      simp only [prepend,incE,pairE,oneE,twoE,Equations.proj,gE]
      change nodeM Z (G (at2 selectBranchPR p i)) (consN (at2 selectBranchPR p i) (seqM p)) Z=_
      rw [selectBranchExact]

def countPR :PR 1:=
  let s:=one logicalSizePR formP
  let d:=add s s
  chooseZero phaseP (inc d) d
def countM (p:M):M:=at1 countPR p
theorem countExact (p:M):countM p=if phM p=Z then S (at1 logicalSizePR (formM p)⊕ₚat1 logicalSizePR (formM p))
    else at1 logicalSizePR (formM p)⊕ₚat1 logicalSizePR (formM p) := by
  unfold countM countPR at1
  simp only [chooseE,incE,addE,oneE]
  change cond (phM p) _ _=_
  by_cases h:phM p=Z
  · rw [h,condZ,ite_eq_left (show (Z:M)=Z from rfl)];rfl
  · rw [condNZ h,ite_eq_right h];rfl
theorem countPhaseZeroToOne (p q:M)(hp:phM p=Z)(hq:phM q=O)(same:formM p=formM q):countM q<ₚcountM p := by
  rw [countExact,countExact,ite_eq_left hp,hq,ite_eq_right (show (O:M)≠Z from Equations.nz _),same]
  exact leR _
theorem countPhaseOneToZero (p q:M)(hp:phM p=O)(hq:phM q=Z)(desc:at1 logicalSizePR (formM q)<ₚat1 logicalSizePR (formM p)):countM q<ₚcountM p := by
  rw [countExact,countExact,ite_eq_left hq,hp,ite_eq_right (show (O:M)≠Z from Equations.nz _)]
  have e:=leTrans (leAddRight desc (S (at1 logicalSizePR (formM q)))) (leAddLeft (at1 logicalSizePR (formM p)) desc)
  rw [addS,addSucc] at e
  exact e
#print axioms nextExact
#print axioms countPhaseOneToZero
end PALogic.Spec.PA.Signed.Identity
