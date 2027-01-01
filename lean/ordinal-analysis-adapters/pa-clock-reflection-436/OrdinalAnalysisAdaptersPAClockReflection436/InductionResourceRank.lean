import OrdinalAnalysisAdaptersPAClockReflection436.GroundInductionIngress
import OrdinalAnalysisAdaptersPAClockReflection436.SmallRankSplit
import OrdinalAnalysisAdaptersPAClockReflection436.NormalizedIdentityRank
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Induction.ResourceRank
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Induction
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
local notation "oneOrd"=>consN (Z:M) Z

/-- Reserve numerical room for the genuinely constructed resource
branch at an arbitrary induction witness. The original finite template
count remains unchanged as a component. -/
def reservePR:PR 1 :=
  ltIf modeP (constant 2) (triplePR nP) .zero
def reserve (p:M):M:=at1 reservePR p
def countPR:PR 1:=add Induction.countPR reservePR
def count (p:M):M:=at1 countPR p
theorem countExact (p:M):count p=Induction.countM p⊕ₚreserve p := by
  unfold count countPR at1;rw [addE];rfl

theorem reserveAt (p:M):reserve p=if modeM p<ₚlit 2 then triple (nM p) else Z:=by
  unfold reserve reservePR at1
  by_cases h:modeM p<ₚlit 2
  · rw [ltIfYes _ _ _ _ _ (show eval modeP (push p Fin.elim0)<ₚeval (constant 2) (push p Fin.elim0) by rw [constE];exact h),tripleExact,ite_eq_left h];rfl
  · rw [ltIfNo _ _ _ _ _ (show eval (constant 2) (push p Fin.elim0)≤ₚeval modeP (push p Fin.elim0) by rw [constE];exact (leOrLt _ _).resolve_right h),Equations.zero,ite_eq_right h]
theorem reserveLoop (x a n w:M):reserve (nodeM Z x a n w)=triple n := by
  obtain ⟨t,_,_,j,_⟩:=nodeFields (Z:M) x a n w
  rw [reserveAt,t,j,ite_eq_left (show (Z:M)<ₚlit 2 from leSucc (leZ _))]
theorem reserveWitness (x a n w:M):reserve (nodeM O x a n w)=triple n := by
  obtain ⟨t,_,_,j,_⟩:=nodeFields (O:M) x a n w
  rw [reserveAt,t,j,ite_eq_left (show (O:M)<ₚlit 2 from leR _)]
theorem reserveConj (x a n w:M):reserve (nodeM (lit 2) x a n w)=Z := by
  rw [reserveAt,(nodeFields (lit 2:M) x a n w).1,ite_eq_right (fun h=>notLT _ h)]
theorem reserveIdentity (p:M):reserve (pairN (lit 3) p)=Z := by
  rw [reserveAt,show modeM (pairN (lit 3) p)=lit 3 from fstPair _ _,ite_eq_right (show ¬ (lit 3:M)<ₚlit 2 from fun h=>notLT _ (leTrans h (leStep _)))]

theorem reserveMono (p i:M)(h:Valid p):reserve (nextM p i)≤ₚreserve p := by
  cases h with
  | loop x a n w ha hb hs=>
    rcases casesZS n with z|⟨k,e⟩
    · rw [z,loopZeroNext,reserveIdentity];exact leZ _
    · rw [e,loopSuccNext,reserveLoop]
      by_cases z:i=Z
      · rw [ite_eq_left z,reserveLoop];exact tripleMono (leStep _)
      · rw [ite_eq_right z,reserveWitness];exact tripleMono (leStep _)
  | witness x a n w ha hp hq hs=>
    rw [witnessNext,reserveConj];exact leZ _
  | conj x a n w ha hp hq hc=>
    rw [conjNext]
    by_cases z:i=Z <;> first | rw [ite_eq_left z,reserveIdentity];exact leZ _ | rw [ite_eq_right z,reserveIdentity];exact leZ _
  | identity p h=>rw [identityNext,reserveIdentity,reserveIdentity];exact leR _

theorem countStrict (p i:M)(h:Valid p)
    (live:modeM p≠lit 3∨F (Identity.ruleM (innerM p) i)≠Z):
    count (nextM p i)<ₚcount p := by
  rw [countExact,countExact]
  have a:=nextCountStrict p i h live
  have b:=reserveMono p i h
  have r:=leTrans (leAddRight a _) (leAddLeft _ b)
  rw [addSucc] at r
  exact r

def rankPR:PR 1:=two scaledRankPR .zero countPR
def rankM (p:M):M:=at1 rankPR p
theorem rankExact (p:M):rankM p=scaledRank Z (count p) := by
  unfold rankM rankPR at1;rw [twoE,Equations.zero];rfl
def receiptPR:PR 2:=NormalizedIdentity.at4Expr regularReceiptPR .zero (one countPR (.proj 0)) .zero (one countPR Induction.nextPR)
def receiptM (p i:M):M:=at2 receiptPR p i
theorem receiptExact (p i:M):receiptM p i=at4 regularReceiptPR Z (count p) Z (count (Induction.nextM p i)) := by
  unfold receiptM receiptPR at2
  rw [NormalizedIdentity.at4ExprExact];simp only [Equations.zero,oneE,Equations.proj];rfl
theorem stepReceipt (p i k:M)(h:Valid p)(live:modeM p≠lit 3∨F (Identity.ruleM (innerM p) i)≠Z):
    ReceiptInfo (receiptM p i) (rankM p) (appendM (rankM (nextM p i)) oneOrd) k := by
  rw [receiptExact,rankExact,rankExact]
  exact regularInfo _ _ _ _ _ (.inr ⟨rfl,countStrict p i h live⟩) (fun h=>False.elim (notLT _ h))

theorem resourceRoom (x a n w:M):
    S (S n)<ₚtriple (count (nodeM O x a n w)) := by
  rw [countExact,reserveWitness]
  have ro:Induction.countM (nodeM O x a n w)=S (S (S (doubleSize a))) := by
    obtain ⟨ht,_,ha,_,_⟩:=nodeFields (O:M) x a n w
    rw [Induction.countExact,ht,ha,ite_eq_right (show (O:M)≠Z from Equations.nz _),ite_eq_left rfl]
  rw [ro]
  have nn:n≤ₚtriple n:=leTrans (leParts n n) (leParts _ _)
  have aa:S (S (S (Z:M)))≤ₚS (S (S (doubleSize a))):=leSucc (leSucc (leSucc (leZ _)))
  -- use the same order with the reserve lower bound in correct direction
  have lower:=leTrans (leAddLeft (S (S (S (Z:M)))) nn) (leAddRight aa (triple n))
  rw [show S (S (S (Z:M)))⊕ₚn=S (S (S n)) by simp only [addSucc,addZero]] at lower
  exact leTrans lower (leTrans (leParts _ _) (leParts _ _))

#print axioms stepReceipt
#print axioms resourceRoom
end PALogic.Spec.PA.Signed.Induction.ResourceRank
