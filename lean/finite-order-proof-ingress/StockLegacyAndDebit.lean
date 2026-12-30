import StockModelFillInspect
import StockNextRows

set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockLegacyAndDebit
open Bridge Code
open StockStackScore (withOne withTwo)
open StockModelFillUse (fill_use)
open StockModelFillInspect (withThree fill_slot fill_split fill_both)
open StockSponsor.Number (fillPR nextPR)
open StockIndexedUnifiedPRScaffold (tailPR)
open StockNumberExact (oneDiff)
variable {M : Type} [Ops M] [Model M]

def numSlot (i : Nat) : M := withOne 0 (lit i)
def useSlots (i j : Nat) : M := withTwo 9 (numSlot i) (numSlot j)
def packet (s : M) := withThree 8 s (useSlots 0 2) (useSlots 1 3)
def sinkPair (s vL vR : M) := withTwo 2 (withOne 12 (packet s)) (consN vL (consN vR Z))
def packPair (l r : M) := withTwo 1 l r
def outPair (l r : M) := withTwo 2 (useSlots 0 1) (consN (packPair l r) Z)

theorem slot_fill (i : Nat) (g : M) :
    at2 fillPR (numSlot i) g = StockWordFields.nth g i := by
  rw [numSlot,fill_slot,StockWordFields.drop_model]
  rfl

theorem use_slot_fill (i j : Nat) (g : M) :
    at2 fillPR (useSlots i j) g =
      withTwo 3 (StockWordFields.nth g i) (StockWordFields.nth g j) := by
  unfold useSlots
  have nz (k : Nat) : (numSlot k : M) ≠ Z := Equations.nz _
  rw [fill_use _ _ _ (nz i) (nz j),slot_fill,slot_fill]

theorem source_first (s l r vL vR : M) :
    at1 nextPR (withTwo 3 (outPair l r) (sinkPair s vL vR)) =
      S (withTwo 3 (sinkPair s vL vR) (packPair l r)) := by
  unfold outPair
  rw [StockNextRows.next_actual_apply,use_slot_fill]
  simp only [StockWordFields.nth,StockWordFields.tailN,headCons,tailCons]

theorem source_second (s l r vL vR : M) :
    at1 nextPR (withTwo 3 (sinkPair s vL vR) (packPair l r)) =
      S (withThree 2 s (withTwo 3 l vL) (withTwo 3 r vR)) := by
  unfold sinkPair packPair
  rw [StockNextRows.next_actual_apply,fill_split _ _ _ _ (show packet s ≠ Z from Equations.nz _)]
  unfold packet
  have nz (i j : Nat) : (useSlots i j : M) ≠ Z := Equations.nz _
  rw [fill_both _ _ _ _ (nz 0 2) (nz 1 3),use_slot_fill,use_slot_fill]
  simp only [StockWordFields.nth,StockWordFields.tailN,headCons,tailCons]

theorem source_third (s l r vL vR : M) :
    at1 nextPR (withThree 2 s (withTwo 3 l vL) (withTwo 3 r vR)) =
      S (cond s (withTwo 3 l vL) (withTwo 3 r vR)) := by
  exact StockNextRows.next_both _ _ _

/-- Exact historical three-permit arity for ambient AndF using the original
send and inspectPair recipes. Inputs are genuine current operand/value
words only where independently authenticated outside this arithmetic law. -/
theorem ambient_three (s l r vL vR : M) :
    StockPaidStrip.withdraw nextPR (lit 3) (withTwo 3 (outPair l r) (sinkPair s vL vR)) =
      S (cond s (withTwo 3 l vL) (withTwo 3 r vR)) := by
  unfold StockPaidStrip.withdraw
  change run (StockPaidStrip.optional nextPR) (S (S (S Z)))
      (S (withTwo 3 (outPair l r) (sinkPair s vL vR))) = _
  rw [runS,runS,runS,runZ,StockPaidStrip.optional_some,source_first,
    StockPaidStrip.optional_some,source_second,StockPaidStrip.optional_some,source_third]

#print axioms ambient_three
end Aperture.PRA.StockLegacyAndDebit
