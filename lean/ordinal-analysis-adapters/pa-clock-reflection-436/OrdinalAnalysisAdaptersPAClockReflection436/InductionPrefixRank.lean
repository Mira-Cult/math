import OrdinalAnalysisAdaptersPAClockReflection436.InductionPrefixRule
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Induction.ProperPrefix
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Induction
open PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
local notation "oneOrd"=>consN (Z:M) Z
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

def countPR:PR 1 :=
  eqIf stageP (constant 1) (constant 4)
    (eqIf stageP (constant 2) (constant 3)
      (eqIf stageP (constant 3) (constant 2) (constant 1)))
def count (p:M):M:=at1 countPR p
theorem countExact (p:M):count p=if stage p=lit 1 then lit 4 else if stage p=lit 2 then lit 3 else if stage p=lit 3 then lit 2 else O := by
  unfold count countPR at1
  simp only [eqIfE',constE];rfl
theorem count1 (s:M):count (mkM (lit 1) s)=lit 4:=by rw [countExact,stageRead,ite_eq_left rfl]
theorem count2 (s:M):count (mkM (lit 2) s)=lit 3:=by rw [countExact,stageRead,ite_eq_right (nL 2 1 (by decide)),ite_eq_left rfl]
theorem count3 (s:M):count (mkM (lit 3) s)=lit 2:=by rw [countExact,stageRead,ite_eq_right (nL 3 1 (by decide)),ite_eq_right (nL 3 2 (by decide)),ite_eq_left rfl]
theorem count4 (s:M):count (mkM (lit 4) s)=O:=by rw [countExact,stageRead,ite_eq_right (nL 4 1 (by decide)),ite_eq_right (nL 4 2 (by decide)),ite_eq_right (nL 4 3 (by decide))]

def rankPR:PR 1:=two scaledRankPR (constant 2) countPR
def rankM (p:M):M:=at1 rankPR p
theorem rankExact (p:M):rankM p=scaledRank (lit 2) (count p):=by unfold rankM rankPR at1;rw [twoE,constE];rfl
def prefixReceiptPR:PR 1:=NormalizedIdentity.at4Expr regularReceiptPR (constant 2) countPR (constant 2) (one countPR nextPrefixPR)
def prefixReceipt (p:M):M:=at1 prefixReceiptPR p
theorem prefixReceiptExact (p:M):prefixReceipt p=SmallRank.at4 regularReceiptPR (lit 2) (count p) (lit 2) (count (nextPrefix p)):=by
  unfold prefixReceipt prefixReceiptPR at1
  rw [NormalizedIdentity.at4ExprExact,constE,oneE];rfl
theorem prefixPaid (p c:M)(h:stage p=lit 1∨stage p=lit 2∨stage p=lit 3):
    ReceiptInfo (prefixReceipt p) (rankM p) (appendM (rankM (nextPrefix p)) oneOrd) c:=by
  rw [prefixReceiptExact,rankExact,rankExact]
  apply regularInfo
  · right;refine ⟨rfl,?_⟩
    have rp:mkM (stage p) (frame p)=p:=decodePair _
    rw [nextPrefixExact,←rp] at *
    simp only [stageRead,frameRead] at *
    rcases h with t|t|t
    · rw [t,count1,show S (lit 1:M)=lit 2 from rfl,count2];exact leR _
    · rw [t,count2,show S (lit 2:M)=lit 3 from rfl,count3];exact leR _
    · rw [t,count3,show S (lit 3:M)=lit 4 from rfl,count4];exact leR _
  · exact fun h=>False.elim (notLT _ h)

def rootReceiptPR:PR 1:=
  NormalizedIdentity.at4Expr regularReceiptPR (inc MP.twiceHeightPR) .zero (constant 2) (constant 4)
def rootReceipt (s:M):M:=at1 rootReceiptPR s
theorem rootReceiptExact (s:M):rootReceipt s=SmallRank.at4 regularReceiptPR (S (MP.twice (F (MP.proofM s)))) Z (lit 2) (lit 4):=by
  unfold rootReceipt rootReceiptPR at1
  rw [NormalizedIdentity.at4ExprExact,incE,Equations.zero,constE,constE]
  unfold MP.twiceHeightPR MP.twice
  simp only [addE,oneE,fE];rfl
theorem rootPaid (s c:M)(h:VProof (MP.proofM s) (MP.formM s))
    (paid:triple (lit 4:M)≤ₚc):
    ReceiptInfo (rootReceipt s) (at1 SourceLeaf.frameRankPR s) (appendM (rankM (mkM (lit 1) s)) oneOrd) c :=by
  rw [rootReceiptExact,SourceLeaf.frameRankExact,rankExact,count1]
  apply regularInfo
  · left
    have nz: F (MP.proofM s)≠Z:=(proofRead h).1
    rcases casesZS (F (MP.proofM s)) with z|⟨u,e⟩
    · exact False.elim (nz z)
    · rw [e];unfold MP.twice
      have hh':(lit 2:M)≤ₚS u⊕ₚS u:=by
        have a:O≤ₚS u:=leSucc (leZ _)
        have e:=leTrans (leAddRight a O) (leAddLeft _ a)
        change O⊕ₚO≤ₚ_ at e
        rw [show (O:M)⊕ₚO=lit 2 by rw [show (O:M)=S Z from rfl,addS,addZ];rfl] at e
        exact e
      exact leSucc hh'
  · exact fun _=>paid

def universalReceiptPR:PR 2:=
  let p:PR 2:=.proj 0
  NormalizedIdentity.at4Expr regularReceiptPR (constant 2) (one countPR p) .zero (one ResourceRank.countPR nextLoopPR)
def universalReceipt (p i:M):M:=at2 universalReceiptPR p i
theorem universalReceiptExact (p i:M):universalReceipt p i=
    SmallRank.at4 regularReceiptPR (lit 2) (count p) Z (ResourceRank.count (nextLoop p i)):=by
  unfold universalReceipt universalReceiptPR at2
  rw [NormalizedIdentity.at4ExprExact,constE,oneE,Equations.zero,oneE,Equations.proj]
  rfl
theorem universalPaid (p i c:M)(paid:triple (ResourceRank.count (nextLoop p i))≤ₚc):
    ReceiptInfo (universalReceipt p i) (rankM p) (appendM (ResourceRank.rankM (nextLoop p i)) oneOrd) c := by
  rw [universalReceiptExact,rankExact,ResourceRank.rankExact]
  exact regularInfo _ _ _ _ _ (.inl (leSucc (leZ _))) (fun _=>paid)

#print axioms prefixPaid
#print axioms rootPaid
#print axioms universalPaid
end PALogic.Spec.PA.Signed.Induction.ProperPrefix
