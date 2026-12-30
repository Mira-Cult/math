import StockSponsorPRARecodeContext
import StockSponsorPRADelayedTermInputs
import StockSponsorPRADelayedMatrixInputs
import OriginalSeedRecoder.Transport.ReviewFormula

/-!
**Search terms** · typed terms | native sortedness | maximum free index | translation of source termHasPR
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

open Checker
open StockModelOrderedCat (size)
open StockIndexedSourcePRScope (natPR)
open StockIndexedSourcePRTermCheck (termHasPR)
open Delayed.Key (need limits)
open Delayed.Numeric (has_level level_eq)
open StockStackGo (lit_eq)
attribute [local instance] Classical.propDecidable

theorem fitsNum (c : M) (fit : Z <ₚ size c) :
    ∀ a : M, Parsed .numeral a → at1 natPR a ≤ₚ valAtM Z c → nWf (env c) (num a) ≠ Z := by
  apply numInd
  · unfold nWf numM num; pra_matrix
  all_goals
    intros
    rename_i depthBound
    rw [Delayed.Linked.depth_rec] at depthBound <;> try exact Equations.nz _
    simp (config := {decide := true}) only [fieldM_node0_0,fieldM_node1_0,fieldM_node2_0,
      fieldM_node1_1,fieldM_node2_1,fieldM_node2_2,lit_eq,ite_true,ite_false] at depthBound
  · rw [num_var,wfVar,envWidth,envDepth]
    exact ⟨fit,depthBound⟩
  · rw [num_zero,wfZero,envWidth]
    exact fit
  · rw [num_succ,wfSucc]
    apply_assumption
    exact depthBound
  all_goals
    rename_i ihl ihr
    first | rw [num_add] | rw [num_mul]
    rw [wfOp (Exec.ltLit (by decide))]
    exact ⟨ihl (leTrans (le_maxM_left ..) depthBound),ihr (leTrans (le_maxM_right ..) depthBound)⟩

theorem fitsTerm {a : M} (ok : Parsed .term a) (c s : M) (lev : Delayed.Numeric.level a = s)
    (fit : s <ₚ size c) (bound : need a ≤ₚ valAtM s c) : hasM (env c) s (tm a) ≠ Z := by
  subst s
  cases termCase ok with
  | nat n hn =>
    have h : Delayed.Numeric.level (node1M 0 n) = Z := by rw [level_eq,fieldM_node1_0,ite_eq_left rfl]
    rw [h] at fit bound ⊢
    rw [need,fieldM_node1_0,ite_eq_left rfl,fieldM_node1_1] at bound
    rw [tm_num,hasNum]
    exact ⟨fitsNum c fit n hn bound,rfl⟩
  | set t i =>
    have h : Delayed.Numeric.level (node2M 1 t i) = S t := by
      rw [level_eq,fieldM_node2_0,ite_eq_right (lit_ne (by decide)),fieldM_node2_1]
    rw [h] at fit bound ⊢
    rw [need,fieldM_node2_0,ite_eq_right (lit_ne (by decide)),fieldM_node2_2] at bound
    rw [tm_set,hasSet,envWidth,envDepth]
    exact ⟨⟨fit,bound⟩,rfl⟩

theorem typedTerm {a c s : M} (ok : Parsed .term a) (typed : at3 termHasPR a s c = O) :
    hasM (env c) s (tm a) ≠ Z :=
  fitsTerm ok c s (has_level _ _ _ typed) (limits _ _ _ typed).1 (limits _ _ _ typed).2

#print axioms fitsNum
#print axioms typedTerm
end StockSponsor.PRA.Recode
