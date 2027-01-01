import OrdinalAnalysisAdaptersPAClockReflection436.NormalizedIdentityStep
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.NormalizedIdentity
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
local notation "oneOrd" => consN (Z:M) Z

def rankPR :PR 1 :=
  let p:=originalP
  let j:=replyP
  chooseZero modeP (two scaledRankPR .zero (one Identity.countPR p))
    (two intermediatePR .zero (one Identity.countPR (two Identity.nextPR p j)))
def rankM (s:M):M:=at1 rankPR s

theorem rankNormal (p:M):rankM (normalM p)=scaledRank Z (Identity.countM p) := by
  unfold rankM rankPR at1
  rw [chooseE]
  change cond (mode (normalM p)) _ _=_
  rw [(normalFields p).1,condZ,twoE,Equations.zero,oneE]
  change scaledRank Z (Identity.countM (original (normalM p)))=_
  rw [(normalFields p).2.1]

theorem rankPending (p i:M):rankM (pendingM p i)=intermediate Z (Identity.countM (Identity.nextM p i)) := by
  unfold rankM rankPR at1
  rw [chooseE]
  change cond (mode (pendingM p i)) _ _=_
  rw [(pendingFields p i).1,condNZ (show (O:M)≠Z from Equations.nz _),twoE,Equations.zero,oneE,twoE]
  change at2 intermediatePR Z (Identity.countM (Identity.nextM (original (pendingM p i)) (reply (pendingM p i))))=_
  rw [(pendingFields p i).2.1,(pendingFields p i).2.2,intermediateExact]

theorem rankValid (s:M)(h:Valid s):validM (rankM s)=O := by
  rcases casesValid s h with ⟨p,h,rfl⟩|⟨p,i,h,t,rfl⟩
  · rw [rankNormal,scaledRankExact];exact SmallRank.rankValid _ _
  · rw [rankPending];exact SmallRank.rankValid _ _

def at4Expr {k:Nat}(p:PR 4)(a b c d:PR k):PR k :=
  .comp p (Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d Fin.elim0))))
theorem at4ExprExact {k:Nat}(p:PR 4)(a b c d:PR k)(v:Fin k→M):
    eval (at4Expr p a b c d) v=SmallRank.at4 p (eval a v) (eval b v) (eval c v) (eval d v) := by
  unfold at4Expr SmallRank.at4;rw [Equations.comp];congr 1;funext i
  refine Fin.cases ?_ (fun i=>Fin.cases ?_ (fun i=>Fin.cases ?_ (fun i=>Fin.cases ?_ (fun j=>Fin.elim0 j) i) i) i) i <;> rfl

def receiptPR :PR 2 :=
  let s:=PR.proj (0:Fin 2)
  let i:=PR.proj (1:Fin 2)
  let p:=one originalP s
  let n:=one Identity.countPR p
  let childCount:=one Identity.countPR (two Identity.nextPR p i)
  let storedChildCount:=one Identity.countPR (two Identity.nextPR p (one replyP s))
  chooseZero (one modeP s)
    (eqIf (one first (two Identity.rulePR p i)) (constant 2)
      (at4Expr splitFirstPR .zero n .zero childCount)
      (at4Expr regularReceiptPR .zero n .zero childCount))
    (two splitSecondPR .zero storedChildCount)
def receiptM (s i:M):M:=at2 receiptPR s i

theorem receiptNormal (p i:M):receiptM (normalM p) i=
    if F (Identity.ruleM p i)=lit 2 then SmallRank.at4 splitFirstPR Z (Identity.countM p) Z (Identity.countM (Identity.nextM p i))
    else SmallRank.at4 regularReceiptPR Z (Identity.countM p) Z (Identity.countM (Identity.nextM p i)) := by
  unfold receiptM receiptPR at2
  rw [chooseE,oneE,Equations.proj]
  change cond (mode (normalM p)) _ _=_
  rw [(normalFields p).1,condZ,eqIfE']
  simp only [at4ExprExact,oneE,twoE,Equations.proj,Equations.zero,constE,fE]
  change (if F (Identity.ruleM (original (normalM p)) i)=lit 2 then
    SmallRank.at4 splitFirstPR Z (Identity.countM (original (normalM p))) Z (Identity.countM (Identity.nextM (original (normalM p)) i))
    else SmallRank.at4 regularReceiptPR Z (Identity.countM (original (normalM p))) Z (Identity.countM (Identity.nextM (original (normalM p)) i)))=_
  rw [(normalFields p).2.1]

theorem receiptPending (p i j:M):receiptM (pendingM p i) j=
    at2 splitSecondPR Z (Identity.countM (Identity.nextM p i)) := by
  unfold receiptM receiptPR at2
  rw [chooseE,oneE,Equations.proj]
  change cond (mode (pendingM p i)) _ _=_
  rw [(pendingFields p i).1,condNZ (show (O:M)≠Z from Equations.nz _)]
  simp only [twoE,Equations.zero,oneE,Equations.proj]
  change at2 splitSecondPR Z (Identity.countM (Identity.nextM (original (pendingM p i)) (reply (pendingM p i))))=_
  rw [(pendingFields p i).2.1,(pendingFields p i).2.2]
  rfl

/-- Both normalized steps carry actual accepted original StepDown
receipts with the correct successor debt. Here all ranks are finite,
so base zero is sufficient and therefore bounded by any actual
current numerical stack value. -/
theorem stepReceipt (s i k:M)(h:Valid s)(live:Live s i):
    ReceiptInfo (receiptM s i) (rankM s) (appendM (rankM (nextM s i)) oneOrd) k := by
  rcases casesValid s h with ⟨p,hp,rfl⟩|⟨p,j,hp,t,rfl⟩
  · have nz: F (Identity.ruleM p i)≠Z:=(liveNormal p i).mp live
    have lt:Identity.countM (Identity.nextM p i)<ₚIdentity.countM p:=(Identity.identityStepAdmitted p i hp nz).2
    rw [receiptNormal,rankNormal,nextNormal]
    by_cases z:F (Identity.ruleM p i)=lit 2
    · rw [ite_eq_left z,ite_eq_left z,rankPending]
      exact splitFirstInfo _ _ _ _ _ (.inr ⟨rfl,lt⟩) (fun e=>False.elim (ltNe e rfl))
    · rw [ite_eq_right z,ite_eq_right z,rankNormal]
      exact regularInfo _ _ _ _ _ (.inr ⟨rfl,lt⟩) (fun e=>False.elim (ltNe e rfl))
  · rw [receiptPending,rankPending,nextPending,rankNormal]
    exact splitSecondInfo _ _ _

#print axioms rankValid
#print axioms stepReceipt
end PALogic.Spec.PA.Signed.NormalizedIdentity
