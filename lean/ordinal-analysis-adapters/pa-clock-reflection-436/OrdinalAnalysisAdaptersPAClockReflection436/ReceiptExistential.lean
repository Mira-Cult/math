import OrdinalAnalysisAdaptersPAClockReflection436.ReceiptExponent
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Coded OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

def twoOrdinal {k:Nat}:PR k:=inc (pair .zero oneOrdinal)
def omegaToTwoPR :PR 1:=
  two composeReceiptPR (one omegaReceiptPR oneReceiptPR)
    (two fundReceiptPR (singletonOrdinal oneOrdinal) (constant 1))
def omegaToTwo (a:M):M:=at1 omegaToTwoPR a
theorem omegaToTwoExact (a:M):omegaToTwo a=
    at2 composeReceiptPR (at1 omegaReceiptPR (oneReceipt a))
      (at2 fundReceiptPR (consN (consN Z Z) Z) O) := by
  unfold omegaToTwo omegaToTwoPR singletonOrdinal oneOrdinal at1
  simp only [twoE,oneE,Equations.proj,incE,pairE,constE,Equations.zero]
  rfl
theorem omegaToTwoInfo (a k:M)(v:validM a=O)(nz:a≠Z)(hk:O≤ₚk):
    ReceiptInfo (omegaToTwo a) (consN a Z) (consN Z (consN Z Z)) k := by
  rw [omegaToTwoExact]
  have on:=omegaOneReceiptInfo a v nz
  have on':ReceiptInfo (at1 omegaReceiptPR (oneReceipt a)) (consN a Z) (consN (consN Z Z) Z) k:=
    ⟨on.1,on.2.1,on.2.2.1,by rw [on.2.2.2];exact leZ _⟩
  have f:=fundamentalBounded (consN (consN Z Z) Z) O k (singletonValid _ oneOrdinalValid) hk
  rw [fundCons,ite_eq_left rfl,ite_eq_right (show consN (Z:M) Z≠Z from Equations.nz _),succOneParam,
    ite_eq_right (show (O:M)≠Z from Equations.nz _),fundOneParam] at f
  change ReceiptInfo _ _ (copiesM (S (S Z)) Z Z) _ at f
  rw [copiesSucc,copiesSucc,copiesZero] at f
  exact composeBounded on' f

theorem appendTwoCopyValid (a:M)(v:validM a=O):validM (consN a (consN Z (consN Z Z)))=O := by
  rw [validCons,v,twoRepeatValid Z validZero]
  simp [show (O:M)≠Z from Equations.nz _,show consN (Z:M) (consN Z Z)≠Z from Equations.nz _,show F (P (consN (Z:M) (consN Z Z)))=Z by rw [consN,predS,fstPair],lessZeroRight]

def eExistentialTailPR :PR 1 :=
  let a:=PR.proj (0:Fin 1)
  let w:=singletonOrdinal a
  let a1:=two appendPR a oneOrdinal
  let a2:=two appendPR a1 oneOrdinal
  two composeReceiptPR
    (one omegaReceiptPR (two fundReceiptPR a2 .zero))
    (two composeReceiptPR (two fundReceiptPR (singletonOrdinal a1) (constant 1))
      (two prefixReceiptPR w (one omegaToTwoPR a)))
def eExistentialTail (a:M):M:=at1 eExistentialTailPR a
theorem eExistentialTailExact (a:M):eExistentialTail a=
    at2 composeReceiptPR
      (at1 omegaReceiptPR (at2 fundReceiptPR (appendM (appendM a (consN Z Z)) (consN Z Z)) Z))
      (at2 composeReceiptPR (at2 fundReceiptPR (consN (appendM a (consN Z Z)) Z) O)
        (at2 prefixReceiptPR (consN a Z) (omegaToTwo a))) := by
  unfold eExistentialTail eExistentialTailPR at1 singletonOrdinal oneOrdinal
  simp only [twoE,oneE,Equations.proj,incE,pairE,Equations.zero,constE]
  rfl
theorem eExistentialTailInfo (a k:M)(v:validM a=O)(nz:a≠Z)
    (v2:validM (appendM (appendM a (consN Z Z)) (consN Z Z))=O)(hk:O≤ₚk):
    ReceiptInfo (eExistentialTail a) (consN (appendM (appendM a (consN Z Z)) (consN Z Z)) Z)
      (appendM (appendM (consN a Z) (consN Z Z)) (consN Z Z)) k := by
  rw [eExistentialTailExact]
  have f:=fundamentalBounded (appendM (appendM a (consN Z Z)) (consN Z Z)) Z k v2 (leZ _)
  rw [fundAppend (appendM a (consN Z Z)) (consN Z Z) _ (show consN (Z:M) Z≠Z from Equations.nz _),fundOneParam,appendRightZero] at f
  have v1:=((stepLocal _).mp f.1).2.1
  rw [f.2.2.1] at v1
  have g:=fundamentalBounded (consN (appendM a (consN Z Z)) Z) O k (singletonValid _ v1) hk
  rw [fundOmegaSucc] at g
  change ReceiptInfo _ _ (copiesM (S (S Z)) a Z) _ at g
  rw [copiesSucc,copiesSucc,copiesZero] at g
  have o:=omegaToTwoInfo a k v nz hk
  have pref:=liftPrefixBounded (a:=consN a Z) o
    (by rw [appendCons,appendZero];exact twoRepeatValid a v)
    (by rw [appendCons,appendZero];exact appendTwoCopyValid a v)
  simp only [appendCons,appendZero] at pref ⊢
  exact composeBounded (liftOmegaBounded f) (composeBounded g pref)

/-- E's witness rule preserves the two-unit debt needed by the
subsequent principal existential R redex. -/
def eExistentialReceiptPR :PR 2:=two composeReceiptPR (one omegaReceiptPR (.proj 0)) (one eExistentialTailPR (.proj 1))
theorem eExistentialReceiptInfo (s a top k:M)
    (h:ReceiptInfo s top (appendM (appendM a (consN Z Z)) (consN Z Z)) k)
    (v:validM a=O)(nz:a≠Z)(hk:O≤ₚk):
    ReceiptInfo (at2 eExistentialReceiptPR s a) (consN top Z)
      (appendM (appendM (consN a Z) (consN Z Z)) (consN Z Z)) k := by
  have v2:=((stepLocal s).mp h.1).2.1
  rw [h.2.2.1] at v2
  have h' := composeBounded (liftOmegaBounded h) (eExistentialTailInfo a k v nz v2 hk)
  unfold eExistentialReceiptPR at2
  simp only [twoE,oneE,Equations.proj]
  exact h'
#print axioms omegaToTwoInfo
#print axioms eExistentialReceiptInfo
end Aperture.PRA.LiteralDiagonal.StepDown
