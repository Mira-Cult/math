import StockSponsorPRARuntime
import StockSponsorPRAAnchoredLine

/-! Replace exactly one arithmetic equation: pending tag-0 hypotheses
read the anchored lexical slot. All eleven other instructions and the
ordinary return-line continuations retain the existing PR terms. -/
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace StockSponsor.PRA.Anchored
open Aperture.Bridge (PR)
open Aperture.Code (two pair)
open Aperture.PRA
open StockIndexedUnifiedPRArithmetic (field matchTag)
open StockIndexedUnifiedPRTableAt (three)
open StockIndexedUnifiedPRScaffold (valuePR)

attribute [local instance] Classical.propDecidable

variable {M : Type} [Ops M] [Model M]

def arithNext : PR 2 :=
  let C : PR 2 := .proj 0
  let cmd : PR 2 := .proj 1
  let d := field cmd 1
  let g := field cmd 3
  let j := field cmd 4
  matchTag d 0 (pair C (three playHypPR d g j)) (two arithNextPR C cmd)

theorem arithNext_eval (C cmd : M) :
    at2 arithNext C cmd =
      if fieldM (fieldM cmd 1) 0 = lit 0 then
        pairN C (cmdPlayM (valAtM (at1 pickPR (fieldM cmd 1)) (fieldM cmd 3))
          (cTakeLineM (fieldM cmd 4)) Z)
      else at2 arithNextPR C cmd := by
  unfold at2 arithNext
  simp only [pMatchIte,fieldE,Equations.proj,pairE,threeE,twoE]
  change (if fieldM (fieldM cmd 1) 0 = lit 0 then
      pairN C (at3 playHypPR (fieldM cmd 1) (fieldM cmd 3) (fieldM cmd 4))
    else at2 arithNextPR C cmd) = _
  rw [playHyp_exact] <;> rfl

theorem arithNext_hyp (C F g j x y i : M) :
    at2 arithNext C (cmdArithM (hypM x y i) F g j) =
      pairN C (cmdPlayM (valAtM i g) (cTakeLineM j) Z) := by
  rw [arithNext_eval,cmdArithM,fieldM_node4_1,fieldM_node4_3,fieldM_node4_4]
  have tag : fieldM (hypM x y i) 0 = lit 0 := fieldM_node3_0 0 x y (S i)
  rw [ite_eq_left tag,pick_exact]

theorem arithNext_add (C F g j u v : M) :
    at2 arithNext C (cmdArithM (node2M 5 u v) F g j) =
      pairN C (cmdArithM u F g (kAddLM v F g j)) := by
  rw [arithNext_eval,cmdArithM,fieldM_node4_1,fieldM_node2_0,
    ite_eq_right (lit_ne (by decide : 5 ≠ 0))]
  let cmd := node4M 2 (node2M 5 u v) F g j
  let a := push C (push cmd Fin.elim0)
  change eval arithNextPR a = _
  have a0 : a 0 = C := rfl
  have a1 : a 1 = cmd := rfl
  simp only [arithNextPR,pMatchIte,fieldE,Equations.proj,a0,a1,cmd,fieldM_node4_1,fieldM_node2_0,
    ite_eq_right (lit_ne (by decide : 5 ≠ 0)),ite_eq_right (lit_ne (by decide : 5 ≠ 2)),
    ite_eq_right (lit_ne (by decide : 5 ≠ 3)),ite_eq_right (lit_ne (by decide : 5 ≠ 4)),
    ite_true,pairE,pNode4E,fieldM_node2_1,fieldM_node2_2,fieldM_node4_2,
    fieldM_node4_3,fieldM_node4_4] <;> rfl

/-- When the actual left proof returns, existing arithmetic evaluation
proceeds to the separately parked right hand proof under the same old F,g. -/
theorem retLine_add (B : CodeBackend) (C F g j l v : M) :
    at2 (retLineNextPR B) C (cmdRetLineM l (kAddLM v F g j)) =
      pairN C (cmdArithM v F g (kAddRM l j)) := by
  let cmd := node2M 3 l (node4M 7 v F g j)
  let a := push C (push cmd Fin.elim0)
  change eval (retLineNextPR B) a = _
  have a0 : a 0 = C := rfl
  have a1 : a 1 = cmd := rfl
  simp only [retLineNextPR,pMatchIte,fieldE,Equations.proj,a0,a1,cmd,fieldM_node2_2,fieldM_node4_0,
    ite_eq_right (lit_ne (by decide : 7 ≠ 0)),ite_eq_right (lit_ne (by decide : 7 ≠ 2)),
    ite_eq_right (lit_ne (by decide : 7 ≠ 3)),ite_eq_right (lit_ne (by decide : 7 ≠ 4)),
    ite_eq_right (lit_ne (by decide : 7 ≠ 5)),ite_eq_right (lit_ne (by decide : 7 ≠ 6)),
    ite_true,pairE,pNode4E,pNode2E,fieldM_node4_1,fieldM_node4_2,fieldM_node4_3,
    fieldM_node4_4,fieldM_node2_1] <;> rfl

/-- Exactly the same anchored index selects the value and its quoted
pending cost. The cost is compared at the same old captured environment. -/
theorem arith_hyp_price (B : CodeBackend) (F g j x y i : M)
    (fit : i <ₚ at1 StockIndexedUnifiedPRRawRoles.lenPR g) :
    withdrawM O
      (billApplyM (pendingLinesM (envPriceM B g) (kontPriceM B j)
        (slotsM (hypM x y i) F)) valUnitM) =
    S (billApplyM (cellPriceM B (valAtM i g)) (cellPriceM B (cTakeLineM j))) := by
  have tag : fieldM (hypM x y i) 0 = lit 0 := fieldM_node3_0 0 x y (S i)
  rw [slots_rec,ite_eq_left tag,pick_exact,pendingLinesM_cons,pendingLinesM_Z,
    valAtM_envPriceM B fit,debit_arith_hyp,cellPriceM_takeLine]

end StockSponsor.PRA.Anchored
#print axioms StockSponsor.PRA.Anchored.arithNext_hyp
#print axioms StockSponsor.PRA.Anchored.arithNext_add
#print axioms StockSponsor.PRA.Anchored.retLine_add
#print axioms StockSponsor.PRA.Anchored.arith_hyp_price

