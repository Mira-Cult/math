import OrdinalAnalysisAdaptersPAClockReflection436.InductionLoopLocal
import OrdinalAnalysisAdaptersPAClockReflection436.SmallRankPadding
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Induction.ProperLoop
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Induction
open PALogic.Spec.PA.Signed.Preproof
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
local notation "oneOrd"=>consN (Z:M) Z

/-- Equal sibling rank independent of the selected branch. Existential
steps reserve two successor ticks, every other live step one. -/
def commonTailPR:PR 1:=
  let t:=one pred (triplePR ResourceRank.countPR)
  eqIf modeP (constant 1) (one pred t) t
def commonTail (p:M):M:=at1 commonTailPR p
theorem commonTailExact (p:M):commonTail p=
    if modeM p=O then P (P (triple (ResourceRank.count p))) else P (triple (ResourceRank.count p)):=by
  unfold commonTail commonTailPR at1
  simp only [eqIfE',constE,oneE,predE,tripleExact];rfl

def commonRankPR:PR 1:=two SmallRank.rankPR .zero commonTailPR
def commonRank (p:M):M:=at1 commonRankPR p
theorem commonRankExact (p:M):commonRank p=rank Z (commonTail p):=by unfold commonRank commonRankPR at1;rw [twoE,Equations.zero];rfl

theorem ordinaryChildLe (p i:M)(h:LiveGuard p):
    triple (ResourceRank.count (nextM p i))≤ₚcommonTail p :=by
  have live:modeM p≠lit 3:=fun e=>notLT _ (e ▸ h.2.1)
  have lt:=ResourceRank.countStrict p i h.1 (.inl live)
  have b:=tripleMono lt
  change triple (S (ResourceRank.count (nextM p i)))≤ₚtriple (ResourceRank.count p) at b
  rw [tripleSucc] at b
  rcases casesZS (triple (ResourceRank.count p)) with z|⟨u,e⟩
  · rw [z] at b;exact False.elim (noSuccZ _ b)
  · rw [e] at b
    have b1:=lePred b
    rcases casesZS u with z|⟨v,f⟩
    · rw [z] at b1;exact False.elim (noSuccZ _ b1)
    · rw [f] at b1
      have b2:=lePred b1
      rw [commonTailExact,e,f,predS,predS]
      split
      · exact leTrans (leStep _) b2
      · exact leTrans (leTrans (leStep _) b2) (leStep _)

theorem witnessResourceLe (x a n w:M):
    S (S n)≤ₚcommonTail (nodeM O x a n w):=by
  let p:=nodeM O x a n w
  have cnt:ResourceRank.count p=S (S (S (doubleSize a)))⊕ₚtriple n:=by
    dsimp [p]
    rw [ResourceRank.countExact,ResourceRank.reserveWitness]
    obtain ⟨t,_,ar,_,_⟩:=nodeFields (O:M) x a n w
    rw [Induction.countExact,t,ar,ite_eq_right (show (O:M)≠Z from Equations.nz _),ite_eq_left rfl]
  have nle:n≤ₚtriple n:=leTrans (leParts n n) (leParts _ _)
  have a3:lit 3≤ₚS (S (S (doubleSize a))):=leSucc (leSucc (leSucc (leZ _)))
  have b:=leTrans (leAddLeft (lit 3) nle) (leAddRight a3 (triple n))
  rw [show (lit 3:M)⊕ₚn=S (S (S n)) by change S (S (S Z))⊕ₚn=_;rw [addSucc,addSucc,addSucc,addZero],←cnt] at b
  have one:O≤ₚResourceRank.count p:=leTrans (leSucc (leZ _)) (leTrans (leStep _) (leTrans (leStep _) b))
  have more:S (ResourceRank.count p)≤ₚResourceRank.count p⊕ₚResourceRank.count p:=by
    have h:=leAddLeft (ResourceRank.count p) one
    change ResourceRank.count p⊕ₚS Z≤ₚ_ at h
    rw [addS,addZ] at h;exact h
  have b':S (S (S (S n)))≤ₚtriple (ResourceRank.count p):=
    leTrans (leSucc b) (leTrans more (leParts _ _))
  have ht:modeM p=O:=(nodeFields _ _ _ _ _).1
  rw [commonTailExact,ht,ite_eq_left rfl]
  rcases casesZS (triple (ResourceRank.count p)) with z|⟨u,e⟩
  · rw [z] at b';exact False.elim (noSuccZ _ b')
  · rw [e] at b'
    have b1:=lePred b'
    rcases casesZS u with z|⟨v,f⟩
    · rw [z] at b1;exact False.elim (noSuccZ _ b1)
    · rw [f] at b1
      rw [e,f,predS,predS]
      exact lePred b1

/-- The parent receipt is literal identity because the selected
common padded rank plus its exact debt is the original parent. -/
def equalReceiptPR:PR 1:=one identityPR ResourceRank.rankPR
def equalReceipt (p:M):M:=at1 equalReceiptPR p
theorem equalReceiptExact (p:M):equalReceipt p=identityReceipt (ResourceRank.rankM p):=by unfold equalReceipt equalReceiptPR at1;rw [oneE];rfl

theorem equalDebt (p:M)(h:LiveGuard p):
    (if modeM p=O then appendM (appendM (commonRank p) oneOrd) oneOrd
      else appendM (commonRank p) oneOrd)=ResourceRank.rankM p:=by
  have live:modeM p≠lit 3:=fun e=>notLT _ (e ▸ h.2.1)
  have lt:=ResourceRank.countStrict p Z h.1 (.inl live)
  have b:=tripleMono lt
  change triple (S (ResourceRank.count (nextM p Z)))≤ₚtriple (ResourceRank.count p) at b
  rw [tripleSucc] at b
  rw [commonRankExact,commonTailExact,ResourceRank.rankExact,scaledRankExact]
  rcases casesZS (triple (ResourceRank.count p)) with z|⟨u,e⟩
  · rw [z] at b;exact False.elim (noSuccZ _ b)
  · rw [e] at b
    have b1:=lePred b
    rcases casesZS u with z|⟨v,f⟩
    · rw [z] at b1;exact False.elim (noSuccZ _ b1)
    · rw [f] at b1
      rw [e,f,predS]
      by_cases o:modeM p=O
      · rw [ite_eq_left o,ite_eq_left o,predS,rankFiniteSucc,rankFiniteSucc]
      · rw [ite_eq_right o,ite_eq_right o,rankFiniteSucc]

theorem equalStepPaid (p k:M)(h:LiveGuard p):
    ReceiptInfo (equalReceipt p) (ResourceRank.rankM p)
      (if modeM p=O then appendM (appendM (commonRank p) oneOrd) oneOrd
       else appendM (commonRank p) oneOrd) k:=by
  rw [equalReceiptExact,equalDebt p h]
  have v:validM (ResourceRank.rankM p)=O:=by rw [ResourceRank.rankExact,scaledRankExact];exact rankValid _ _
  have r:=identityInfo (ResourceRank.rankM p) v
  exact ⟨r.1,r.2.1,r.2.2.1,r.2.2.2 ▸ leZ _⟩

#print axioms ordinaryChildLe
#print axioms witnessResourceLe
#print axioms equalStepPaid
end PALogic.Spec.PA.Signed.Induction.ProperLoop
