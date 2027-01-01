import OrdinalAnalysisAdaptersPAClockReflection436.ReceiptSmall
import OrdinalAnalysisAdaptersPAClockReflection436.FundParameter
import OrdinalAnalysisAdaptersPAClockReflection436.ReductionLocal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Coded OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
def ReceiptInfo (s top bottom k:M):Prop:=stepAccept s∧topM s=top∧bottomM s=bottom∧baseM s≤ₚk
theorem composeBounded {top mid bot l r k:M}
    (hl:ReceiptInfo l top mid k)(hr:ReceiptInfo r mid bot k):
    ReceiptInfo (at2 composeReceiptPR l r) top bot k := by
  refine ⟨composeReceiptAccepted l r hl.1 hr.1 (hl.2.2.1.trans hr.2.1.symm),?_⟩
  rw [composeReceiptExact]
  obtain ⟨_,ht,hb,hbase,_⟩:=nodeFields (O:M) (topM l) (bottomM r) (normMax (baseM l) (baseM r)) Z l r
  rw [ht,hb,hbase,hl.2.1,hr.2.2.1]
  exact ⟨rfl,rfl,(normMaxLe _ _ _).mpr ⟨hl.2.2.2,hr.2.2.2⟩⟩
theorem liftOmegaBounded {s top bot k:M}(h:ReceiptInfo s top bot k):
    ReceiptInfo (at1 omegaReceiptPR s) (consN top Z) (consN bot Z) k := by
  refine ⟨omegaReceiptAccepted s h.1,?_⟩
  rw [omegaReceiptExact]
  obtain ⟨_,ht,hb,hbase,_⟩:=nodeFields (lit 3:M) (consN (topM s) Z) (consN (bottomM s) Z) (baseM s) Z s Z
  rw [ht,hb,hbase,h.2.1,h.2.2.1]
  exact ⟨rfl,rfl,h.2.2.2⟩
theorem liftPrefixBounded {s top bot k a:M}(h:ReceiptInfo s top bot k)
    (vt:validM (appendM a top)=O)(vb:validM (appendM a bot)=O):
    ReceiptInfo (at2 prefixReceiptPR a s) (appendM a top) (appendM a bot) k := by
  refine ⟨prefixReceiptAccepted a s h.1 (by rw [h.2.1];exact vt) (by rw [h.2.2.1];exact vb),?_⟩
  rw [prefixReceiptExact]
  obtain ⟨_,ht,hb,hbase,_⟩:=nodeFields (lit 2:M) (appendM a (topM s)) (appendM a (bottomM s)) (baseM s) a s Z
  rw [ht,hb,hbase,h.2.1,h.2.2.1]
  exact ⟨rfl,rfl,h.2.2.2⟩
theorem fundamentalBounded (a n k:M)(v:validM a=O)(le:n≤ₚk):
    ReceiptInfo (at2 fundReceiptPR a n) a (fundM a n) k := by
  refine ⟨fundReceiptAccepted a n v,?_⟩
  rw [fundReceiptExact]
  obtain ⟨_,ht,hb,hbase,_⟩:=nodeFields (Z:M) a (fundM a n) n Z Z Z
  rw [ht,hb,hbase]
  exact ⟨rfl,rfl,le⟩

theorem succOrdinalNZ (a:M):appendM a (consN Z Z)≠Z := by
  intro z
  have h:=PALogic.Spec.PA.Signed.Preproof.ordinalIncrementStrict a
  rw [z,lessZeroRight] at h
  exact Equations.nz _ h.symm
theorem fundOmegaSucc (a n:M):
    fundM (consN (appendM a (consN Z Z)) Z) n=copiesM (S n) a Z := by
  rw [fundCons,ite_eq_left rfl,ite_eq_right (succOrdinalNZ a)]
  rw [succAppend a (consN Z Z) _ (show consN (Z:M) Z≠Z from Equations.nz _),succOneParam,
    ite_eq_right (show (O:M)≠Z from Equations.nz _),fundAppend a (consN Z Z) _ (show consN (Z:M) Z≠Z from Equations.nz _),fundOneParam,appendRightZero]

theorem oneOrdinalValid : validM (consN (Z:M) Z)=O:=singletonValid _ validZero
theorem twoRepeatValid (a:M)(v:validM a=O):validM (consN a (consN a Z))=O := by
  rw [validCons,v,singletonValid _ v]
  simp [show (O:M)≠Z from Equations.nz _,show consN a (Z:M)≠Z from Equations.nz _,show F (P (consN a Z))=a by rw [consN,predS,fstPair],lessIrreflexive]
theorem threeRepeatValid (a:M)(v:validM a=O):validM (consN a (consN a (consN a Z)))=O := by
  rw [validCons,v,twoRepeatValid _ v]
  simp [show (O:M)≠Z from Equations.nz _,show consN a (consN a (Z:M))≠Z from Equations.nz _,show F (P (consN a (consN a Z)))=a by rw [consN,predS,fstPair],lessIrreflexive]
theorem appendOneCopyValid (a:M)(v:validM a=O):validM (consN a (consN Z Z))=O := by
  rw [validCons,v,oneOrdinalValid]
  simp [show (O:M)≠Z from Equations.nz _,show consN (Z:M) Z≠Z from Equations.nz _,show F (P (consN (Z:M) Z))=Z by rw [consN,predS,fstPair],lessZeroRight]
theorem appendOneTwoCopiesValid (a:M)(v:validM a=O):validM (consN a (consN a (consN Z Z)))=O := by
  rw [validCons,v,appendOneCopyValid _ v]
  simp [show (O:M)≠Z from Equations.nz _,show consN a (consN (Z:M) Z)≠Z from Equations.nz _,show F (P (consN a (consN Z Z)))=a by rw [consN,predS,fstPair],lessIrreflexive]

def eUnaryTailPR :PR 1 :=
  let a:=PR.proj (0:Fin 1)
  let w:=singletonOrdinal a
  let a1:=two appendPR a oneOrdinal
  two composeReceiptPR
    (two fundReceiptPR (singletonOrdinal a1) (constant 1))
    (two prefixReceiptPR w (one oneReceiptPR w))
def eCutTailPR :PR 1 :=
  let a:=PR.proj (0:Fin 1)
  let w:=singletonOrdinal a
  let a1:=two appendPR a oneOrdinal
  two composeReceiptPR
    (two fundReceiptPR (singletonOrdinal a1) (constant 2))
    (two prefixReceiptPR (inc (pair a w)) (one oneReceiptPR w))
def eUnaryTail (a:M):M:=at1 eUnaryTailPR a
def eCutTail (a:M):M:=at1 eCutTailPR a
theorem eUnaryTailExact (a:M):eUnaryTail a=
    at2 composeReceiptPR (at2 fundReceiptPR (consN (appendM a (consN Z Z)) Z) O)
      (at2 prefixReceiptPR (consN a Z) (oneReceipt (consN a Z))) := by
  unfold eUnaryTail eUnaryTailPR at1 singletonOrdinal oneOrdinal
  simp only [twoE,oneE,Equations.proj,incE,pairE,Equations.zero,constE]
  rfl
theorem eCutTailExact (a:M):eCutTail a=
    at2 composeReceiptPR (at2 fundReceiptPR (consN (appendM a (consN Z Z)) Z) (lit 2))
      (at2 prefixReceiptPR (consN a (consN a Z)) (oneReceipt (consN a Z))) := by
  unfold eCutTail eCutTailPR at1 singletonOrdinal oneOrdinal
  simp only [twoE,oneE,Equations.proj,incE,pairE,Equations.zero,constE]
  rfl

theorem eUnaryTailInfo (a k:M)(v:validM a=O)(v1:validM (appendM a (consN Z Z))=O)(hk:O≤ₚk):
    ReceiptInfo (eUnaryTail a) (consN (appendM a (consN Z Z)) Z) (appendM (consN a Z) (consN Z Z)) k := by
  rw [eUnaryTailExact]
  have h:=fundamentalBounded (consN (appendM a (consN Z Z)) Z) O k (singletonValid _ v1) hk
  rw [fundOmegaSucc] at h
  change ReceiptInfo _ _ (copiesM (S (S Z)) a Z) _ at h
  rw [copiesSucc,copiesSucc,copiesZero] at h
  have on:=oneReceiptInfo (consN a Z) (singletonValid _ v) (Equations.nz _)
  have on':ReceiptInfo (oneReceipt (consN a Z)) (consN a Z) (consN Z Z) k:=
    ⟨on.1,on.2.1,on.2.2.1,by rw [on.2.2.2];exact leZ _⟩
  have t:=liftPrefixBounded (a:=consN a Z) on'
    (by rw [appendCons,appendZero];exact twoRepeatValid a v)
    (by rw [appendCons,appendZero];exact appendOneCopyValid a v)
  simp only [appendCons,appendZero] at t ⊢
  exact composeBounded h t

theorem eCutTailInfo (a k:M)(v:validM a=O)(v1:validM (appendM a (consN Z Z))=O)(hk:lit 2≤ₚk):
    ReceiptInfo (eCutTail a) (consN (appendM a (consN Z Z)) Z) (appendM (consN a (consN a Z)) (consN Z Z)) k := by
  rw [eCutTailExact]
  have h:=fundamentalBounded (consN (appendM a (consN Z Z)) Z) (lit 2) k (singletonValid _ v1) hk
  rw [fundOmegaSucc] at h
  change ReceiptInfo _ _ (copiesM (S (S (S Z))) a Z) _ at h
  rw [copiesSucc,copiesSucc,copiesSucc,copiesZero] at h
  have on:=oneReceiptInfo (consN a Z) (singletonValid _ v) (Equations.nz _)
  have on':ReceiptInfo (oneReceipt (consN a Z)) (consN a Z) (consN Z Z) k:=
    ⟨on.1,on.2.1,on.2.2.1,by rw [on.2.2.2];exact leZ _⟩
  have t:=liftPrefixBounded (a:=consN a (consN a Z)) on'
    (by rw [appendCons,appendCons,appendZero];exact threeRepeatValid a v)
    (by rw [appendCons,appendCons,appendZero];exact appendOneTwoCopiesValid a v)
  simp only [appendCons,appendZero] at t ⊢
  exact composeBounded h t

/-- E-lift exact local step receipt: input endpoint is child+1,
output endpoint is the exponentiated child+1. -/
def eUnaryReceiptPR :PR 2:=two composeReceiptPR (one omegaReceiptPR (.proj 0)) (one eUnaryTailPR (.proj 1))
theorem eUnaryReceiptInfo (s a top k:M)
    (h:ReceiptInfo s top (appendM a (consN Z Z)) k)(v:validM a=O)(hk:O≤ₚk):
    ReceiptInfo (at2 eUnaryReceiptPR s a) (consN top Z) (appendM (consN a Z) (consN Z Z)) k := by
  have v1:=((stepLocal s).mp h.1).2.1
  rw [h.2.2.1] at v1
  have h' := composeBounded (liftOmegaBounded h) (eUnaryTailInfo a k v v1 hk)
  unfold eUnaryReceiptPR at2
  simp only [twoE,oneE,Equations.proj]
  exact h'

/-- E-cut exact local step receipt: input ends at a+1; output
ends at 2 copies of ω^a plus one, as required for the finite R child. -/
def eCutReceiptPR :PR 2:=two composeReceiptPR (one omegaReceiptPR (.proj 0)) (one eCutTailPR (.proj 1))
theorem eCutReceiptInfo (s a top k:M)
    (h:ReceiptInfo s top (appendM a (consN Z Z)) k)(v:validM a=O)(hk:lit 2≤ₚk):
    ReceiptInfo (at2 eCutReceiptPR s a) (consN top Z) (appendM (consN a (consN a Z)) (consN Z Z)) k := by
  have v1:=((stepLocal s).mp h.1).2.1
  rw [h.2.2.1] at v1
  have h' := composeBounded (liftOmegaBounded h) (eCutTailInfo a k v v1 hk)
  unfold eCutReceiptPR at2
  simp only [twoE,oneE,Equations.proj]
  exact h'
#print axioms eUnaryReceiptInfo
#print axioms eCutReceiptInfo
end Aperture.PRA.LiteralDiagonal.StepDown
