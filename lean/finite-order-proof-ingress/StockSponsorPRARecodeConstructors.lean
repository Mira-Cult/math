import StockSponsorPRARecodeSymbols

/-!
**Search terms** · source constructor equations | translation to canonical paired Walk terms and formulas
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

namespace StockSponsor.PRA.Recode
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pair constant eqIf)
open Aperture.PRA
open Aperture.PRA.Finite
open Aperture.PRA.Finite.Printer (nodeN)
open StockModelSourceGrammar (Parsed)
open StockIndexedUnifiedPRArithmetic (field)
variable {M : Type} [Ops M] [Model M]


macro "reduce_arms" : tactic => `(tactic|
  (simp (config := { decide := true }) only [numArms, termArms, formArms, branch, Nat.reduceAdd,
     ite_false, ite_true, ↓reduceIte, pairAt, incAt, zeroAt, constAt, oneAt, argE,
     fieldM_node1_1, fieldM_node2_1, fieldM_node2_2,
     fieldM_node3_1, fieldM_node3_2, fieldM_node3_3]
   <;> (repeat rw [subE] <;> try exact Equations.nz _)
   <;> (try simp only [fieldM_node1_1, fieldM_node2_1, fieldM_node2_2])
   <;> rfl))

theorem num_var (i : M) : num (node1M 0 i) = pairN Z i := by
  rw [num,numPR,atTag _ (fieldM_node1_0 ..)]
  reduce_arms

theorem num_zero : num (node0M 1 : M) = pairN O Z := by
  rw [num,numPR,atTag _ (fieldM_node0_0 ..)]
  reduce_arms

theorem num_succ (a : M) : num (node1M 2 a) = pairN (lit 2) (num a) := by
  rw [num,numPR,atTag _ (fieldM_node1_0 ..)]
  reduce_arms

theorem num_add (a b : M) :
    num (node2M 3 a b) = pairN (lit 3) (pairN (num a) (num b)) := by
  rw [num,numPR,atTag _ (fieldM_node2_0 ..)]
  reduce_arms

theorem num_mul (a b : M) :
    num (node2M 4 a b) = pairN (lit 4) (pairN (num a) (num b)) := by
  rw [num,numPR,atTag _ (fieldM_node2_0 ..)]
  reduce_arms

theorem tm_num (a : M) :
    tm (node1M 0 a) = pairN Z (num a) := by
  rw [tm,termPR,atTag _ (fieldM_node1_0 ..)]
  reduce_arms

theorem tm_set (s i : M) :
    tm (node2M 1 s i) = pairN (S s) i := by
  rw [tm,termPR,atTag _ (fieldM_node2_0 ..)]
  reduce_arms

theorem fm_bot :
    fm (node0M 0 : M) = Z := by
  rw [fm,formPR,atTag _ (fieldM_node0_0 ..)]
  reduce_arms

theorem fm_eq (s a b : M) :
    fm (node3M 1 s a b) = pairN (lit 1) (pairN s (pairN (tm a) (tm b))) := by
  rw [fm,formPR,atTag _ (fieldM_node3_0 ..)]
  reduce_arms

theorem fm_mem (s a b : M) :
    fm (node3M 2 s a b) = pairN (lit 2) (pairN s (pairN (tm a) (tm b))) := by
  rw [fm,formPR,atTag _ (fieldM_node3_0 ..)]
  reduce_arms

theorem fm_neg (a : M) :
    fm (node1M 3 a) = pairN (lit 3) (fm a) := by
  rw [fm,formPR,atTag _ (fieldM_node1_0 ..)]
  reduce_arms

theorem fm_imp (a b : M) :
    fm (node2M 4 a b) = pairN (lit 4) (pairN (fm a) (fm b)) := by
  rw [fm,formPR,atTag _ (fieldM_node2_0 ..)]
  reduce_arms

theorem fm_and (a b : M) :
    fm (node2M 5 a b) = pairN (lit 5) (pairN (fm a) (fm b)) := by
  rw [fm,formPR,atTag _ (fieldM_node2_0 ..)]
  reduce_arms

theorem fm_or (a b : M) :
    fm (node2M 6 a b) = pairN (lit 6) (pairN (fm a) (fm b)) := by
  rw [fm,formPR,atTag _ (fieldM_node2_0 ..)]
  reduce_arms

theorem fm_all (s a : M) :
    fm (node2M 7 s a) = pairN (lit 7) (pairN s (fm a)) := by
  rw [fm,formPR,atTag _ (fieldM_node2_0 ..)]
  reduce_arms

theorem fm_ex (s a : M) :
    fm (node2M 8 s a) = pairN (lit 8) (pairN s (fm a)) := by
  rw [fm,formPR,atTag _ (fieldM_node2_0 ..)]
  reduce_arms

#print axioms num_mul
#print axioms tm_set
#print axioms fm_mem
#print axioms fm_ex
end StockSponsor.PRA.Recode
