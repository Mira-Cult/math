import OrdinalAnalysisAdaptersPAClockReflection436.ReceiptExistential
import OrdinalAnalysisAdaptersPAClockReflection436.DynamicHardyReceipt
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
namespace Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]

/-- The proper existential introduction retains two successor units
for later reduction. At actual execution it pays a single one by
the same original stack trajectory; first take the literal base-zero
successor step to the required child+1 endpoint. -/
def payDebtTwoPR :PR 1 :=
  two composeReceiptPR (.proj 0) (two fundReceiptPR bottomP .zero)
theorem payDebtTwoExact (s:M):at1 payDebtTwoPR s=
    at2 composeReceiptPR s (at2 fundReceiptPR (bottomM s) Z) := by
  unfold payDebtTwoPR at1
  simp only [twoE,Equations.proj,Equations.zero]
  rfl
theorem payDebtTwoInfo (s a top k:M)
    (h:ReceiptInfo s top (appendM (appendM a (consN Z Z)) (consN Z Z)) k):
    ReceiptInfo (at1 payDebtTwoPR s) top (appendM a (consN Z Z)) k := by
  rw [payDebtTwoExact,h.2.2.1]
  have v:=((stepLocal s).mp h.1).2.1
  rw [h.2.2.1] at v
  have f:=fundamentalBounded _ Z k v (leZ _)
  rw [fundAppend (appendM a (consN Z Z)) (consN Z Z) _ (show consN (Z:M) Z≠Z from Equations.nz _),fundOneParam,appendRightZero] at f
  exact composeBounded h f

/-- Direct use of the existing original dynamic Hardy stack payment:
no weaker ordinal comparison or alternate trajectory is substituted. -/
theorem receiptInfoPaid (t stack s a k:M)
    (h:ReceiptInfo s (rankM stack) (appendM a (consN Z Z)) k)
    (base:k≤ₚG stack)(term:F (runState t stack)=Z):
    let i:=Dynamic.stackHit t stack s
    S i≤ₚt∧rankM (runState (S i) stack)=a∧
      G (runState (S i) stack)=S (G (runState i stack))∧G stack<ₚG (runState (S i) stack) :=
  Dynamic.stackReceiptPaid t stack s a h.1 h.2.1 (leTrans h.2.2.2 base) h.2.2.1 term

theorem receiptTwoPaid (t stack s a k:M)
    (h:ReceiptInfo s (rankM stack) (appendM (appendM a (consN Z Z)) (consN Z Z)) k)
    (base:k≤ₚG stack)(term:F (runState t stack)=Z):
    let p:=at1 payDebtTwoPR s
    let i:=Dynamic.stackHit t stack p
    S i≤ₚt∧rankM (runState (S i) stack)=a∧
      G (runState (S i) stack)=S (G (runState i stack))∧G stack<ₚG (runState (S i) stack) :=
  receiptInfoPaid t stack _ a k (payDebtTwoInfo _ _ _ _ h) base term
#print axioms payDebtTwoInfo
#print axioms receiptInfoPaid
#print axioms receiptTwoPaid
end Aperture.PRA.LiteralDiagonal.StepDown
