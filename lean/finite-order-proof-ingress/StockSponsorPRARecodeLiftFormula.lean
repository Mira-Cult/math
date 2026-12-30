import StockSponsorPRARecodeTermChange
import StockSponsorPRADelayedLiftLists

/-!
**Search terms** · eigenvariable lifting | unbounded binder path | native liftM and fullLiftPR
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

open StockIndexedSourcePRLift (fullLiftPR)
open Delayed.Numeric (liftAt lift_step liftFetch_old liftFetch_under amount amount_empty)
open Checker

theorem liftFormulaPath (s : M) :
    ∀ a p : M, Parsed .formula a →
      fm (liftAt s a (amount s p)) = liftM s (amount s p) (fm a) := by
  refine formulaRec _ (fun p t => consN t p) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · unfold fm liftAt Checker.liftM Printer.readN amount foldrM F G pairN tri; pra_matrix
  · unfold consN pairN tri fieldM F G; pra_matrix
  · intro p
    rw [lift_step,fieldM_node0_0,ite_eq_left rfl,fm_bot,liftBottomM]
  · intro t a b p ha hb
    rw [lift_step]
    simp (config := {decide := true}) only [fieldM_node3_0,StockStackGo.lit_eq,ite_true,ite_false]
    rw [fieldM_node3_1,fieldM_node3_2,fieldM_node3_3,fm_eq,fm_eq,
      liftAtomM (Exec.ltLit (by decide)) (lit_ne_zero 0),liftTerm ha,liftTerm hb]
  · intro t a b p ha hb
    rw [lift_step]
    simp (config := {decide := true}) only [fieldM_node3_0,StockStackGo.lit_eq,ite_true,ite_false]
    rw [fieldM_node3_1,fieldM_node3_2,fieldM_node3_3,fm_mem,fm_mem,
      liftAtomM (Exec.ltLit (by decide)) (lit_ne_zero 1),liftTerm ha,liftTerm hb]
  · intro a p _ ih
    have nz : node1M 3 a ≠ Z := Equations.nz _
    rw [lift_step]
    simp (config := {decide := true}) only [fieldM_node1_0,StockStackGo.lit_eq,ite_true,ite_false]
    rw [liftFetch_old _ _ _ _ nz,fieldM_node1_1,fm_neg,fm_neg,liftNegM,ih]
  · intro j a b p e _ _ l r
    have nz : node2M j a b ≠ Z := Equations.nz _
    have eq : liftAt s (node2M j a b) (amount s p) =
        node2M j (liftAt s a (amount s p)) (liftAt s b (amount s p)) := by
      rw [lift_step]
      rcases e with rfl|rfl|rfl <;>
        simp (config := {decide := true}) only [fieldM_node2_0,StockStackGo.lit_eq,ite_true,ite_false]
      all_goals rw [liftFetch_old _ _ _ 1 nz,liftFetch_old _ _ _ 2 nz,fieldM_node2_1,fieldM_node2_2]
    rw [eq,fmBin e,fmBin e,liftPairM (Exec.ltLit (by omega)) (Exec.ltLit (by omega)),l,r]
  · intro j t a p e _ h
    have eq : liftAt s (node2M j t a) (amount s p) =
        node2M j t (liftAt s a (amount s (consN t p))) := by
      rw [lift_step]
      rcases e with rfl|rfl <;>
        simp (config := {decide := true}) only [fieldM_node2_0,StockStackGo.lit_eq,ite_true,ite_false]
      all_goals rw [fieldM_node2_1,fieldM_node2_2,liftFetch_under _ _ _ _ _ (by decide)]
    rw [eq,fmBinder e,fmBinder e,liftQuantM (Delayed.Template.lit_le (by omega)),underAmount,h]

theorem liftFormula (s : M) {a : M} (ha : Parsed .formula a) :
    fm (at3 fullLiftPR a s Z) = liftM s Z (fm a) := by
  have h := liftFormulaPath s a Z ha
  rw [amount_empty] at h
  unfold at3 fullLiftPR
  rw [twoE,pairE,Equations.proj,Equations.proj,Equations.proj]
  exact h

#print axioms liftFormulaPath
#print axioms liftFormula
end StockSponsor.PRA.Recode
