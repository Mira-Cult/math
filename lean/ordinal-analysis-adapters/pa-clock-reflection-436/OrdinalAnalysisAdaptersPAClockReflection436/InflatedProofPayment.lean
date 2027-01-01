import OrdinalAnalysisAdaptersPAClockReflection436.ReceiptInflation
import OrdinalAnalysisAdaptersPAClockReflection436.HardyInflatedPayment
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.LiteralDiagonal.StepDown.Dynamic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
/-- A proper original one-debt proof step is paid within the
original supplied terminal Hardy trajectory at the double-exponent
rank, reaching the actual inflated child rank and the verified
double-exponential reserve growth. -/
theorem inflatedProofPaid (t stack s a top base depth:M)
    (h:ReceiptInfo s top (appendM a (consN Z Z)) base)
    (v:validM a=O)(nz:a≠Z)(baseOne:O≤ₚbase)
    (rank:rankM stack=inflationRank top)(current:lit 4≤ₚG stack)
    (le:base≤ₚG stack)(dom:domainM (S depth) (rankM stack)=O)(term:F (runState t stack)=Z):
    let p:=at2 inflatedReceiptPR s a
    let i:=inflationReceiptTicks t stack p a
    i≤ₚt∧rankM (runState i stack)=inflationRank a∧reserveGrowth (G stack)≤ₚG (runState i stack) := by
  have pay:=inflatedReceiptInfo s a top base h v baseOne
  exact inflationReceiptPaid t stack _ a depth nz current pay.1 (pay.2.1.trans rank.symm)
    (leTrans pay.2.2.2 le) pay.2.2.1 dom term
theorem inflatedProofTwoPaid (t stack s a top base depth:M)
    (h:ReceiptInfo s top (appendM (appendM a (consN Z Z)) (consN Z Z)) base)
    (v:validM a=O)(nz:a≠Z)(baseOne:O≤ₚbase)
    (rank:rankM stack=inflationRank top)(current:lit 4≤ₚG stack)
    (le:base≤ₚG stack)(dom:domainM (S depth) (rankM stack)=O)(term:F (runState t stack)=Z):
    let p:=at2 inflatedTwoReceiptPR s a
    let i:=inflationReceiptTicks t stack p a
    i≤ₚt∧rankM (runState i stack)=inflationRank a∧reserveGrowth (G stack)≤ₚG (runState i stack) := by
  have pay:=inflatedTwoReceiptInfo s a top base h v baseOne
  exact inflationReceiptPaid t stack _ a depth nz current pay.1 (pay.2.1.trans rank.symm)
    (leTrans pay.2.2.2 le) pay.2.2.1 dom term
#print axioms inflatedProofPaid
#print axioms inflatedProofTwoPaid
end Aperture.PRA.LiteralDiagonal.StepDown.Dynamic
