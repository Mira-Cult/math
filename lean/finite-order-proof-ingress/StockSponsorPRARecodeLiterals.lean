import StockSponsorPRARecodeQuant
import StockSponsorPRADelayedPAInfer
import StockSponsorPRADelayedInstSuccessor
import OriginalSeedRecoder.Transport.ReviewSchemas

/-!
**Search terms** · fixed arithmetic literals | six PA selectors | native sequent stamps | numeral formula quotation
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
open Z3Source (NumTm Tm Fm PAAxiom)
open Aperture.Graded.PrimitiveDescent
open Aperture.Tier.RigidLazyCompiler.SourceCodes (ax)
open StockD4OldRootSigned (pair_lit)
open Delayed.Template (numWord tmWord fmWord pa_eval_const)
open StockIndexedSourcePRInferTheory (paPR)

theorem numberLit (a : NumTm) : num (numWord a : M) = lit (Walk.num a) := by
  induction a <;> simp_all only [numWord,Walk.num,num_var,num_zero,num_succ,num_add,num_mul,
    ← lit_zero,← lit_one,pair_lit]

theorem termLit (a : Tm) : tm (tmWord a : M) = lit (Walk.term a) := by
  cases a <;> simp only [tmWord,Walk.term,tm_num,tm_set,numberLit,← lit_zero,
    Exec.nextLit,pair_lit]

theorem formLit (a : Fm) : fm (fmWord a : M) = lit (Walk.form a) := by
  induction a <;> simp_all only [fmWord,Walk.form,fm_bot,fm_eq,fm_mem,fm_neg,fm_imp,fm_and,
    fm_or,fm_all,fm_ex,termLit,pair_lit]
  rfl

theorem choiceLit (i : Nat) (b : i ≤ 5) :
    choiceA (lit i : M) = lit (Walk.form (DescentReview.Read.getAx i).formula) := by
  unfold choiceA DescentReview.Q.paFm
  have e : at1 Walk.arg (lit i:M) = lit i := by rw [at1,Printer.argN]; rfl
  rw [Printer.menuAt _ _ _ e b]
  exact fLitE _ _

theorem paLit {k : Nat} (a : PR k) (v : Fin k → M) (bound : eval a v <ₚ lit 6) :
    fm (eval (paPR a) v) = choiceA (eval a v) := by
  obtain ⟨i,b,e⟩ := Delayed.below_lit _ _ bound
  have shape : ax (DescentReview.Read.getAx i) = i := by
    have alts : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases alts with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have h : eval a v = lit (ax (DescentReview.Read.getAx i)) := by rw [shape,e]
  rw [pa_eval_const _ _ _ h,formLit,e,choiceLit _ (by omega)]

#print axioms numberLit
#print axioms termLit
#print axioms formLit
#print axioms paLit
end StockSponsor.PRA.Recode
