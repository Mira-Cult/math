import StockSponsorPRARecodeTermChange
import StockSponsorPRADelayedSubCases

/-!
**Search terms** · substitution commutation | sorted matrix specialization | native equality substitution | source witness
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

open StockIndexedSourcePRNumTransform (shiftTmPR)
open StockIndexedSourcePRSubst (fullSubPR)
open StockModelCutInferRow (input4)
open Delayed.Numeric (subAt sub_root amount amount_empty key case0 case1 case2 case3 case4 case5
  case6 case7 case8)
open Checker

theorem subFormulaPath {s w : M} (hw : Parsed .term w) (lvl : Delayed.Numeric.level w = s) :
    ∀ a p : M, Parsed .formula a →
      fm (subAt s w a (amount s p)) =
        substM s (amount s p) (tm (at2 shiftTmPR w (amount s p))) (fm a) := by
  refine formulaRec _ (fun p t => consN t p) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · unfold fm subAt key substM Printer.readN tm amount foldrM F G pairN tri; pra_matrix
  · unfold consN pairN tri fieldM F G; pra_matrix
  · intro p; rw [case0 _ _ _ lvl,fm_bot,subBottomM]
  · intro t a b p ha hb
    rw [case1 _ _ _ _ _ _ lvl,fm_eq,fm_eq,subAtomM (Exec.ltLit (by decide)) (lit_ne_zero 0),
      subTerm ha (Delayed.Inst.shift hw _),subTerm hb (Delayed.Inst.shift hw _)]
  · intro t a b p ha hb
    rw [case2 _ _ _ _ _ _ lvl,fm_mem,fm_mem,subAtomM (Exec.ltLit (by decide)) (lit_ne_zero 1),
      subTerm ha (Delayed.Inst.shift hw _),subTerm hb (Delayed.Inst.shift hw _)]
  · intro a p _ h
    rw [case3 _ _ _ _ lvl,fm_neg,fm_neg,subNegM,h]
  · intro j a b p e _ _ l r
    rcases e with rfl|rfl|rfl
    · rw [case4 _ _ _ _ _ lvl,fm_imp,fm_imp,subPairM (Exec.ltLit (by decide))
        (Exec.ltLit (by decide)),l,r]
    · rw [case5 _ _ _ _ _ lvl,fm_and,fm_and,subPairM (Exec.ltLit (by decide))
        (Exec.ltLit (by decide)),l,r]
    · rw [case6 _ _ _ _ _ lvl,fm_or,fm_or,subPairM (Exec.ltLit (by decide))
        (Exec.ltLit (by decide)),l,r]
  · intro j t a p e ha h
    rcases e with rfl|rfl
    · rw [case7 _ _ _ _ _ lvl ha,fm_all,fm_all,subQuantM (leR _),underAmount,
        ← shiftTermUnder hw lvl,h]
    · rw [case8 _ _ _ _ _ lvl ha,fm_ex,fm_ex,subQuantM (t:=lit 8) (leStep _),underAmount,
        ← shiftTermUnder hw lvl,h]

theorem subFormula {s w a : M} (hw : Parsed .term w) (lvl : Delayed.Numeric.level w = s)
    (ha : Parsed .formula a) :
    fm (eval fullSubPR (input4 a s Z w)) = substM s Z (tm w) (fm a) := by
  have h := subFormulaPath hw lvl a Z ha
  rw [amount_empty,shiftTermZ hw] at h
  rw [input4,sub_root,h]

#print axioms subFormulaPath
#print axioms subFormula
end StockSponsor.PRA.Recode
