import StockSponsorPRADelayedWitnessCost

/-!
**Search terms** · exact emitted bill | source quotation | byte equality for quantifier rules
-/
set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
namespace StockSponsor.PRA.Delayed.Witness
open Aperture.Bridge (PR)
theorem bytes19 (g : PR 4) : UnaryBill 19 (allShell g).bill := ⟨_,rfl,rfl,rfl⟩
theorem bytes21 (g : PR 4) : UnaryBill 21 (exShell g).bill := ⟨_,rfl,rfl,rfl⟩

#print axioms bytes19
#print axioms bytes21
end StockSponsor.PRA.Delayed.Witness
