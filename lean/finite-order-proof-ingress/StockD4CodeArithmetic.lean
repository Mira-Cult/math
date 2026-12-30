import StockD4CodeSigned
import StockSponsorPRAAnchoredLine

/-! Arithmetic heads for the common Code201 checker. Evaluates actual
prior-table calls but does not assume an arbitrary global Code checker.
Generated logical head tags are unchanged; scheduled lines alone carry
the anchored lexical hypothesis field. -/
set_option autoImplicit false
set_option warningAsError true

namespace Aperture.PRA.StockD4CodeArithmetic
open Bridge Code
open StockSponsor.PRA
open StockSponsor.PRA.Anchored (slotsPR slotsM checkPR)
open StockD4CodeHeader (frame plan instr and_eval eq_eval readCheck read_eval)
open StockD4CodeBasic (f p sel signed slot reserve use)
open StockD4CodeSigned (vals fields sel_eval)
open StockIndexedUnifiedPRRawRoles (lenPR)

variable {M : Type} [Ops M] [Model M]

def expected (line : PR 2) : PR 2 :=
  let ends := one lineEndsPR line
  signed 18 (pNode2 8 (one first ends) (one second ends))

def charge (line result : PR 2) : PR 2 :=
  reserve (use (two lineArgsPR (two slotsPR line f) result) (pNode0 1))

def clash : PR 2 :=
  let line := sel 2
  let neg := sel 1
  pAnd (two checkPR line f)
    (pAnd (readCheck neg f (expected line))
      (pEq p (charge line (pNode2 4 useLinePR (slot neg)))))

def impossible : PR 2 :=
  let line := sel 2
  let x := sel 1
  pAnd (two checkPR line f)
    (pAnd (pEq (one lineEndsPR line) (pair (pNode1 3 x) (pNode0 2)))
      (pEq p (charge line (pNode2 4 (pNode0 6) (pNode0 1)))))

theorem charge_eval (step line q : PR 2) (w : M) :
    eval (charge line q) (vals step w) =
      chargeLineM (slotsM (eval line (vals step w)) (frame w)) (eval q (vals step w)) := by
  simp only [charge,reserve,use,pNode1E,pNode2E,pNode0E,twoE,(fields step w).2.1]
  rfl

theorem clash_eval (step : PR 2) (w : M) :
    let j := fieldM (instr w) 1
    let d := fieldM (instr w) 2
    eval clash (vals step w) = O ↔
      at2 checkPR d (frame w) = O ∧
      (j <ₚ at1 lenPR (frame w) ∧
        valAtM j (frame w) = sNegM (eEqM (Aperture.PRA.F (lineEndsM d)) (G (lineEndsM d)))) ∧
      plan w = chargeLineM (slotsM d (frame w)) (argOneM useLineM (argSlotM j)) := by
  dsimp only
  rw [clash,and_eval,and_eval,read_eval,eq_eval,charge_eval]
  simp only [twoE,oneE,expected,signed,pNode1E,pNode2E,pNode0E,slot,useLinePR,sendPR,incE,Equations.zero,sel_eval,
    (fields step w).2.1,(fields step w).2.2.1,fE,gE]
  rfl

theorem impossible_eval (step : PR 2) (w : M) :
    let x := fieldM (instr w) 1
    let d := fieldM (instr w) 2
    eval impossible (vals step w) = O ↔
      at2 checkPR d (frame w) = O ∧
      lineEndsM d = pairN (eSuccM x) eZeroM ∧
      plan w = chargeLineM (slotsM d (frame w)) (argOneM planStopM argUnitM) := by
  dsimp only
  rw [impossible,and_eval,and_eval,eq_eval,eq_eval,charge_eval]
  simp only [twoE,oneE,pairE,pNode1E,pNode2E,pNode0E,sel_eval,
    (fields step w).2.1,(fields step w).2.2.1]
  rfl

end Aperture.PRA.StockD4CodeArithmetic
#print axioms Aperture.PRA.StockD4CodeArithmetic.clash_eval
#print axioms Aperture.PRA.StockD4CodeArithmetic.impossible_eval
