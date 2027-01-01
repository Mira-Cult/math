import OrdinalAnalysisAdaptersPAClockReflection436.StepDownConstructors
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
-- The canonical single CNF entry ω^0=1 makes one fundamental step to 0.
#eval test fundReceiptPR 1 0
#eval unary stepAcceptPR (test fundReceiptPR 1 0)
#eval unary topP (test fundReceiptPR 1 0)
#eval unary bottomP (test fundReceiptPR 1 0)
#eval unary baseP (test fundReceiptPR 1 0)

theorem smallFundAccepted : stepAccept (at2 fundReceiptPR (consN (Z:Nat) Z) Z) := by
  apply fundReceiptAccepted
  rw [validCons,validZero]
  simp [show (O:Nat)≠Z from Equations.nz _]
theorem smallFundTop : topM (at2 fundReceiptPR (consN (Z:Nat) Z) Z)=consN Z Z := by
  rw [fundReceiptExact]
  exact (nodeFields _ _ _ _ _ _ _).2.1
theorem smallFundBottom : bottomM (at2 fundReceiptPR (consN (Z:Nat) Z) Z)=Z := by
  rw [fundReceiptExact,(nodeFields _ _ _ _ _ _ _).2.2.1]
  rw [fundCons,ite_eq_left rfl,ite_eq_left rfl]
#print axioms smallFundAccepted
#print axioms smallFundBottom
end Aperture.PRA.LiteralDiagonal.StepDown
