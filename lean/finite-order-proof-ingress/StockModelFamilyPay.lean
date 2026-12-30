import StockLegacyAndDebit
import StockSponsorPRAWalletBridge

set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelFamilyPay
open Bridge Code
open StockStackScore (withTwo)
open StockLegacyAndDebit (useSlots use_slot_fill)
open StockSponsor.Number (nextPR fillPR)
open StockSponsor.PRA (withdrawM withdrawM_eq_strip)
variable {M : Type} [Ops M] [Model M]

def fn (P g : M) := withTwo 2 P g
def send (x : M) := fn (useSlots 0 1) (consN x Z)
def app (p q : M) := withTwo 3 p q

/-- Stock's actual `send` plan, not a credit-transfer abstraction. -/
theorem send_first (x y : M) :
    at1 nextPR (app (send x) y) = S (app y x) := by
  unfold app send fn
  rw [StockNextRows.next_actual_apply,use_slot_fill]
  simp only [StockWordFields.nth,StockWordFields.tailN,headCons,tailCons]

/-- Two `send` applications expose the same original request and
family closure; the third applies exactly the immutable original Plan
to the capture with the saved caller consed once, as the typed
principal family/request used to do. All inputs are words in M. -/
theorem three (P g request : M) :
    withdrawM (lit 3) (app (send (fn P g)) (send request)) =
      S (at2 fillPR P (consN request g)) := by
  rw [withdrawM_eq_strip]
  unfold StockPaidStrip.withdraw
  change run (StockPaidStrip.optional nextPR) (S (S (S Z)))
      (S (app (send (fn P g)) (send request))) = _
  rw [runS,runS,runS,runZ,StockPaidStrip.optional_some,send_first,
    StockPaidStrip.optional_some,send_first,StockPaidStrip.optional_some]
  exact StockNextRows.next_actual_apply _ _ _

#print axioms three
end Aperture.PRA.StockModelFamilyPay

