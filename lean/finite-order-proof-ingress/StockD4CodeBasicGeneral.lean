import StockD4CodeSigned
/-! The four basic opcode equations work on ANY shared earlier row table,
and do not assume prior acceptance by the old four-tag checker. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockD4CodeBasicGeneral
open Bridge Code StockSponsor.PRA
open StockD4CodeHeader (frame plan instr and_eval eq_eval read_eval)
open StockD4CodeBasic (cutCheck botCheck linkCheck reserveCheck signed sel pushF
  cutPrice botPrice linkPrice reserve fn use slot)
open StockD4CodeSigned (vals fields sel_eval childGood child_val)
variable {M : Type} [Ops M] [Model M]
theorem cut_eval (step : PR 2) (w : M) :
    let ins := instr w
    let a := fieldM ins 1
    let l := fieldM ins 2
    let r := fieldM ins 3
    eval cutCheck (vals step w) = O ↔
      childGood step w (consN (sNegM a) (frame w)) l ∧
      childGood step w (consN (sPosM a) (frame w)) r ∧
      plan w = cutM (plan l) (plan r) := by
  dsimp only
  rw [cutCheck,and_eval,and_eval,child_val,child_val,eq_eval]
  simp only [pushF,signed,StockSponsor.PRA.pushE,pNode1E,sel_eval,(fields step w).2.1,
    (fields step w).2.2.1,cutPrice,reserve,fn,pNode2E,fieldE]
  rfl

theorem bot_eval (step : PR 2) (w : M) :
    let j := fieldM (instr w) 1
    eval botCheck (vals step w) = O ↔
      (j <ₚ at1 StockIndexedUnifiedPRRawRoles.lenPR (frame w) ∧ valAtM j (frame w) = sPosM eBotM) ∧
      plan w = haltAtM j := by
  dsimp only
  rw [botCheck,and_eval,read_eval,eq_eval]
  simp only [signed,pNode1E,pNode0E,sel_eval,(fields step w).2.1,(fields step w).2.2.1,
    botPrice,reserve,use,slot,pNode2E]
  rfl

theorem link_eval (step : PR 2) (w : M) :
    let j := fieldM (instr w) 1
    let k := fieldM (instr w) 2
    let a := fieldM (instr w) 3
    eval linkCheck (vals step w) = O ↔
      (j <ₚ at1 StockIndexedUnifiedPRRawRoles.lenPR (frame w) ∧ valAtM j (frame w) = sPosM a) ∧
      (k <ₚ at1 StockIndexedUnifiedPRRawRoles.lenPR (frame w) ∧ valAtM k (frame w) = sNegM a) ∧
      plan w = linkM j k := by
  dsimp only
  rw [linkCheck,and_eval,and_eval,read_eval,read_eval,eq_eval]
  simp only [signed,pNode1E,sel_eval,(fields step w).2.1,(fields step w).2.2.1,
    linkPrice,reserve,use,slot,pNode2E]
  rfl

theorem reserve_eval (step : PR 2) (w : M) :
    let c := fieldM (instr w) 1
    eval reserveCheck (vals step w) = O ↔ childGood step w (frame w) c ∧ plan w = planReserveM (plan c) := by
  dsimp only
  rw [reserveCheck,and_eval,child_val,eq_eval]
  simp only [sel_eval,(fields step w).2.1,(fields step w).2.2.1,reserve,pNode1E,fieldE]
  rfl


#print axioms cut_eval
#print axioms bot_eval
#print axioms link_eval
#print axioms reserve_eval
end Aperture.PRA.StockD4CodeBasicGeneral
