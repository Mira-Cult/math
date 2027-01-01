import OrdinalAnalysisAdaptersPAClockReflection436.StepDownOrder
import OrdinalAnalysisAdaptersPAClockReflection436.StackUniformRank
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
namespace Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model
open OrdinalProperties.Goodstein.Coded OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
def nodePR {k:Nat}(tag top bot base arg l r:PR k):PR k :=
  pair tag (pair top (pair bot (pair base (pair arg (pair l r)))))
theorem nodePRExact {k:Nat}(tag top bot base arg l r:PR k)(v:Fin k→M):
    eval (nodePR tag top bot base arg l r) v=nodeM (eval tag v) (eval top v) (eval bot v) (eval base v) (eval arg v) (eval l v) (eval r v) := by
  simp [nodePR,nodeM,pairE]
def fundReceiptPR : PR 2 :=
  nodePR .zero (.proj 0) (one second (two dataPR (.proj 0) (.proj 1))) (.proj 1) .zero .zero .zero
def composeReceiptPR : PR 2 :=
  nodePR (constant 1) (one topP (.proj 0)) (one bottomP (.proj 1)) (normMaxPR (one baseP (.proj 0)) (one baseP (.proj 1))) .zero (.proj 0) (.proj 1)
def prefixReceiptPR : PR 2 :=
  nodePR (constant 2) (two appendPR (.proj 0) (one topP (.proj 1))) (two appendPR (.proj 0) (one bottomP (.proj 1)))
    (one baseP (.proj 1)) (.proj 0) (.proj 1) .zero
def omegaReceiptPR : PR 1 :=
  nodePR (constant 3) (omegaP (one topP (.proj 0))) (omegaP (one bottomP (.proj 0))) (one baseP (.proj 0)) .zero (.proj 0) .zero
theorem fundReceiptExact (a n:M):at2 fundReceiptPR a n=nodeM Z a (fundM a n) n Z Z Z := by
  unfold fundReceiptPR at2
  simp only [nodePRExact,Equations.zero,Equations.proj,oneE,twoE,gE]
  rfl
theorem composeReceiptExact (l r:M):at2 composeReceiptPR l r=
    nodeM O (topM l) (bottomM r) (normMax (baseM l) (baseM r)) Z l r := by
  unfold composeReceiptPR at2
  simp only [nodePRExact,Equations.zero,Equations.proj,oneE,normMaxExact,constE]
  rfl
theorem prefixReceiptExact (a s:M):at2 prefixReceiptPR a s=
    nodeM (lit 2) (appendM a (topM s)) (appendM a (bottomM s)) (baseM s) a s Z := by
  unfold prefixReceiptPR at2
  simp only [nodePRExact,Equations.zero,Equations.proj,oneE,twoE,constE]
  rfl
theorem omegaReceiptExact (s:M):at1 omegaReceiptPR s=
    nodeM (lit 3) (consN (topM s) Z) (consN (bottomM s) Z) (baseM s) Z s Z := by
  unfold omegaReceiptPR at1 omegaP
  simp only [nodePRExact,Equations.zero,Equations.proj,oneE,incE,pairE,constE]
  rfl

theorem payloadLt (tag p:M)(h:Z<ₚtag):p<ₚpairN tag p :=
  leTrans (leSucc (sndSmall Z p)) (pairStrictLeft _ _ _ h)
theorem nodeLeftLt (tag top bot base arg l r:M)(h:Z<ₚtag):l<ₚnodeM tag top bot base arg l r := by
  unfold nodeM
  exact leTrans (leSucc (leTrans (fstSmall _ _) (leTrans (sndSmall _ _) (leTrans (sndSmall _ _) (leTrans (sndSmall _ _) (sndSmall _ _)))))) (payloadLt _ _ h)
theorem nodeRightLt (tag top bot base arg l r:M)(h:Z<ₚtag):r<ₚnodeM tag top bot base arg l r := by
  unfold nodeM
  exact leTrans (leSucc (leTrans (sndSmall _ _) (leTrans (sndSmall _ _) (leTrans (sndSmall _ _) (leTrans (sndSmall _ _) (sndSmall _ _)))))) (payloadLt _ _ h)

theorem fundReceiptAccepted (a n:M)(ha:validM a=O):stepAccept (at2 fundReceiptPR a n) := by
  rw [fundReceiptExact,stepLocal]
  obtain ⟨t,u,v,w,x,y,z⟩:=nodeFields (Z:M) a (fundM a n) n Z Z Z
  rw [t,u,v,w]
  have hf:=fundDomainD (depthM a) a n ((domainCheckIff _ _).mpr ⟨ha,leR _⟩)
  exact ⟨ha,((domainCheckIff _ _).mp hf).1,.inl ⟨rfl,rfl⟩⟩

theorem composeReceiptAccepted (l r:M)(hl:stepAccept l)(hr:stepAccept r)(hm:bottomM l=topM r):stepAccept (at2 composeReceiptPR l r) := by
  rw [composeReceiptExact,stepLocal]
  let tag: M:=O
  let top:=topM l
  let bot:=bottomM r
  let base:=normMax (baseM l) (baseM r)
  obtain ⟨t,u,v,w,x,y,z⟩:=nodeFields tag top bot base Z l r
  rw [t,u,v,w,y,z]
  refine ⟨((stepLocal _).mp hl).1,((stepLocal _).mp hr).2.1,.inr (.inl ⟨rfl,?_,?_,rfl,rfl,hm,rfl⟩)⟩
  · exact ⟨nodeLeftLt _ _ _ _ _ _ _ (leR _),hl⟩
  · exact ⟨nodeRightLt _ _ _ _ _ _ _ (leR _),hr⟩

theorem prefixReceiptAccepted (a s:M)(hs:stepAccept s)
    (ht:validM (appendM a (topM s))=O)(hb:validM (appendM a (bottomM s))=O):stepAccept (at2 prefixReceiptPR a s) := by
  rw [prefixReceiptExact,stepLocal]
  obtain ⟨t,u,v,w,x,y,z⟩:=nodeFields (lit 2:M) (appendM a (topM s)) (appendM a (bottomM s)) (baseM s) a s Z
  rw [t,u,v,w,x,y]
  exact ⟨ht,hb,.inr (.inr (.inl ⟨rfl,⟨nodeLeftLt _ _ _ _ _ _ _ (leSucc (leZ _)),hs⟩,rfl,rfl,rfl⟩))⟩

theorem omegaReceiptAccepted (s:M)(hs:stepAccept s):stepAccept (at1 omegaReceiptPR s) := by
  rw [omegaReceiptExact,stepLocal]
  obtain ⟨t,u,v,w,x,y,z⟩:=nodeFields (lit 3:M) (consN (topM s) Z) (consN (bottomM s) Z) (baseM s) Z s Z
  rw [t,u,v,w,y]
  have vt:=((stepLocal _).mp hs).1
  have vb:=((stepLocal _).mp hs).2.1
  refine ⟨?_,?_,.inr (.inr (.inr ⟨rfl,⟨nodeLeftLt _ _ _ _ _ _ _ (leSucc (leZ _)),hs⟩,rfl,rfl,rfl⟩))⟩
  · rw [validCons,vt,validZero];simp [show (O:M)≠Z from Equations.nz _]
  · rw [validCons,vb,validZero];simp [show (O:M)≠Z from Equations.nz _]
#print axioms fundReceiptAccepted
#print axioms composeReceiptAccepted
#print axioms prefixReceiptAccepted
#print axioms omegaReceiptAccepted
end Aperture.PRA.LiteralDiagonal.StepDown
