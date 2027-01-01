import OrdinalAnalysisAdaptersPAClockReflection436.ReceiptPay
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open BeeperPA.Ordinal.Coding.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
/-- Two actual ordinal exponent lifts reserve the numerical growth
interval before the next transformed proof rank. No numerical
computation or choice is hidden in this receipt. -/
def inflatedReceiptPR :PR 2:=one omegaReceiptPR (two eUnaryReceiptPR (.proj 0) (.proj 1))
theorem inflatedReceiptInfo (s a top k:M)
    (h:ReceiptInfo s top (appendM a (consN Z Z)) k)(v:validM a=O)(hk:O≤ₚk):
    ReceiptInfo (at2 inflatedReceiptPR s a) (consN (consN top Z) Z)
      (consN (appendM (consN a Z) (consN Z Z)) Z) k := by
  unfold inflatedReceiptPR at2
  rw [oneE,twoE,Equations.proj,Equations.proj]
  exact liftOmegaBounded (eUnaryReceiptInfo _ _ _ _ h v hk)
def inflatedTwoReceiptPR :PR 2:=
  two inflatedReceiptPR (one payDebtTwoPR (.proj 0)) (.proj 1)
theorem inflatedTwoReceiptInfo (s a top k:M)
    (h:ReceiptInfo s top (appendM (appendM a (consN Z Z)) (consN Z Z)) k)
    (v:validM a=O)(hk:O≤ₚk):
    ReceiptInfo (at2 inflatedTwoReceiptPR s a) (consN (consN top Z) Z)
      (consN (appendM (consN a Z) (consN Z Z)) Z) k := by
  unfold inflatedTwoReceiptPR at2
  rw [twoE,oneE,Equations.proj,Equations.proj]
  exact inflatedReceiptInfo _ _ _ _ (payDebtTwoInfo _ _ _ _ h) v hk
#print axioms inflatedReceiptInfo
#print axioms inflatedTwoReceiptInfo
end Aperture.PRA.LiteralDiagonal.StepDown
