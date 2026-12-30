import StockModelFamilyPay
import StockPRAStackGo

/-! Exact original proof-normalization debit for principal conjunction.
The literal ordered captured operands are read once as left then right;
the fixed 2-unit certificate is the actual StockSponsor.nextPR. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelPairSplitPay
open Bridge Code
open StockStackScore (withOne withTwo)
open StockModelFamilyPay (fn send app send_first)
open StockModelFillInspect (fill_split)
open StockSponsor.PRA (withdrawM withdrawM_eq_strip)
open StockSponsor.Number (fillPR nextPR)
open StockWordFields (nth)
variable {M : Type} [Ops M] [Model M]

def pairWord (l r : M) := withTwo 1 l r
def splitValue (P g : M) := fn (withOne 12 P) g
def extendPair (l r g : M) := consN l (consN r g)
def presented (P g l r : M) := app (send (pairWord l r)) (splitValue P g)
def handed (P g l r : M) := app (splitValue P g) (pairWord l r)
def resumed (P g l r : M) := at2 fillPR P (extendPair l r g)

theorem ordered (l r g : M) :
    nth (extendPair l r g) 0 = l ∧
    nth (extendPair l r g) 1 = r ∧
    tail (tail (extendPair l r g)) = g := by
  simp [extendPair,StockWordFields.nth,StockWordFields.tailN,headCons,tailCons]

theorem swap_refused (l r g : M) (distinct : l ≠ r) :
    extendPair l r g ≠ extendPair r l g := by
  intro eq
  exact distinct ((ordered l r g).1.symm.trans ((congrArg (fun w => nth w 0) eq).trans (ordered r l g).1))

/-- Unit 1: old paired value invokes the same authored splitter. -/
theorem pass_pair (P g l r : M) :
    at1 nextPR (presented P g l r) = S (handed P g l r) := send_first _ _

/-- Unit 2: actual split opcode extends the old store left, right, tail. -/
theorem split_pair (P g l r : M) (hP : P ≠ Z) :
    at1 nextPR (handed P g l r) = S (resumed P g l r) := by
  unfold handed app splitValue fn pairWord resumed extendPair
  rw [StockNextRows.next_actual_apply,fill_split _ _ _ _ hP]

theorem two (P g l r : M) (hP : P ≠ Z) :
    withdrawM (lit 2) (presented P g l r) = S (resumed P g l r) := by
  rw [withdrawM_eq_strip]
  unfold StockPaidStrip.withdraw
  change run (StockPaidStrip.optional nextPR) (S (S Z)) (S (presented P g l r)) = _
  rw [runS,runS,runZ,StockPaidStrip.optional_some,pass_pair,
    StockPaidStrip.optional_some,split_pair _ _ _ _ hP]

#print axioms ordered
#print axioms swap_refused
#print axioms two
end Aperture.PRA.StockModelPairSplitPay

