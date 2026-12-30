import StockSponsorPRARecodeInduction
import OriginalSeedRecoder.Transport.ReviewCanonForm

/-!
**Search terms** · canonical source data | fixed points of the native syntax checker | normalized numerals terms formulas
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
open Delayed.Numeric (form_case)

theorem canonicalNum : ∀ a : M, Parsed .numeral a → normN (num a) = num a := by
  apply numInd
  · unfold normN num; pra_matrix
  · intro i
    rw [num_var,show (Z:M) = lit 0 from rfl,numShape (by decide)]
    rfl
  · rw [num_zero,show (O:M) = lit 1 from rfl,numShape (by decide)]
    rfl
  · intro a _ ha
    rw [num_succ,numShape (by decide),NumData,ha]
  · intro a b _ _ ha hb
    rw [num_add,numShape (by decide),NumData,fstPair,sndPair,ha,hb] <;> decide
  · intro a b _ _ ha hb
    rw [num_mul,numShape (by decide),NumData,fstPair,sndPair,ha,hb] <;> decide

theorem canonicalTerm {a : M} (h : Parsed .term a) : normT (tm a) = tm a := by
  cases termCase h with
  | nat x hx => rw [tm_num,normTermM,condZ,canonicalNum _ hx]
  | set s i => rw [tm_set,normTermM,condS]

theorem normBot : normF (Z:M) = Z := by
  have e := formShape (show 0 ≤ 8 by decide) (Z:M)
  rw [FormData,show (lit 0:M) = Z from rfl,zeroPair] at e
  exact e

theorem canonicalForm : ∀ a : M, Parsed .formula a → normF (fm a) = fm a := by
  apply Delayed.strongQF
  · unfold Parsed normF fm; pra_matrix
  intro w ih ok
  have nz : w ≠ Z := fun h => StockModelSourceGrammar.syntax_nonzero .formula (by decide) (h ▸ ok)
  have l := ih _ (fieldM_lt_any nz 1)
  have r := ih _ (fieldM_lt_any nz 2)
  cases form_case w ok with
  | bot => rw [fm_bot,normBot]
  | eq s a b ha hb =>
    rw [fm_eq,formShape (by decide),FormData,fstPair,sndPair,fstPair,sndPair,
      canonicalTerm ha,canonicalTerm hb]
  | mem s a b ha hb =>
    rw [fm_mem,formShape (by decide),FormData,fstPair,sndPair,fstPair,sndPair,
      canonicalTerm ha,canonicalTerm hb]
  | neg x hx =>
    rw [fieldM_node1_1] at l
    rw [fm_neg,formShape (by decide),FormData,l hx]
  | imp a b ha hb | conj a b ha hb | disj a b ha hb =>
    rw [fieldM_node2_1] at l
    rw [fieldM_node2_2] at r
    first | rw [fm_imp] | rw [fm_and] | rw [fm_or]
    rw [formShape (by decide),FormData,fstPair,sndPair,l ha,r hb]
  | all s a ha | ex s a ha =>
    rw [fieldM_node2_2] at r
    first | rw [fm_all] | rw [fm_ex]
    rw [formShape (by decide),FormData,fstPair,sndPair,r ha] <;> decide

#print axioms canonicalNum
#print axioms canonicalTerm
#print axioms canonicalForm
end StockSponsor.PRA.Recode
