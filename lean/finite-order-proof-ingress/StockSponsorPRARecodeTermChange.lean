import StockSponsorPRARecodeNumChange

/-!
**Search terms** · change of bound variable | sorted witness substitution | accumulated shift equals successive lifting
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
open StockIndexedSourcePRLift (tmLiftPR)
open Delayed.Numeric (shift_tm lift_tm sub_tm subTm amount amount_cons level_eq)
open Checker
attribute [local instance] Classical.propDecidable

theorem liftTerm {a : M} (h : Parsed .term a) (s k : M) :
    tm (at3 tmLiftPR a s k) = termLift s k (tm a) := by
  cases termCase h with
  | nat n hn =>
    rw [lift_tm,fieldM_node1_0,ite_eq_left rfl,fieldM_node1_1,condMap tm,tm_num,tm_num,
      liftNum _ _ hn,termLift,fstPair,sndPair,condZ]
  | set t i =>
    rw [lift_tm,fieldM_node2_0,ite_eq_right (lit_ne (by decide)),fieldM_node2_1,
      fieldM_node2_2,termLift,tm_set,fstPair,sndPair,condS]
    split
    · rename_i e; rw [Exec.eqvHit _ _ e,Exec.less,condMap tm,tm_set,tm_set]
    · rename_i e; rw [Exec.eqvMiss _ _ e,tm_set]

theorem subTerm {a w : M} (h : Parsed .term a) (hw : Parsed .term w) (s k : M) :
    tm (subTm a s k w) = termSub s k (tm w) (tm a) := by
  cases termCase h with
  | nat n hn =>
    rw [sub_tm,fieldM_node1_0,ite_eq_left rfl,fieldM_node1_1,condMap tm,termSub,
      tm_num,fstPair,sndPair,condZ]
    cases termCase hw with
    | nat m _ =>
      rw [fieldM_node1_0,ite_eq_left rfl,fieldM_node1_1,tm_num,tm_num,
        fstPair,sndPair,condZ,subNum _ _ _ hn]
    | set t i =>
      rw [fieldM_node2_0,ite_eq_right (lit_ne (by decide)),tm_num,tm_set,fstPair,condS]
  | set t i =>
    rw [sub_tm,fieldM_node2_0,ite_eq_right (lit_ne (by decide)),fieldM_node2_1,
      fieldM_node2_2,termSub,tm_set,fstPair,sndPair,condS]
    split
    · rename_i e
      rw [Exec.eqvHit _ _ e.symm]
      split
      · rename_i same; rw [Exec.eqvHit _ _ same]
      · rename_i ne; rw [Exec.eqvMiss _ _ ne,Exec.less,condMap tm,tm_set,tm_set]
    · rename_i e; rw [Exec.eqvMiss _ _ (Ne.symm e),tm_set]

theorem shiftTermZ {w : M} (hw : Parsed .term w) : tm (at2 shiftTmPR w Z) = tm w := by
  cases termCase hw with
  | nat n h =>
    rw [shift_tm,fieldM_node1_0,ite_eq_left rfl,fieldM_node1_1,tm_num,tm_num,shiftNumZ _ h]
  | set t i =>
    rw [shift_tm,fieldM_node2_0,ite_eq_right (lit_ne (by decide)),fieldM_node2_1,
      fieldM_node2_2,addZ]

theorem shiftTermUnder {w s : M} (hw : Parsed .term w) (lvl : Delayed.Numeric.level w = s)
    (t p : M) :
    tm (at2 shiftTmPR w (amount s (consN t p))) =
      termLift t Z (tm (at2 shiftTmPR w (amount s p))) := by
  rw [amount_cons,shift_tm,shift_tm]
  cases termCase hw with
  | nat n h =>
    rw [level_eq,fieldM_node1_0,ite_eq_left rfl] at lvl
    subst s
    rw [fieldM_node1_0,ite_eq_left rfl,ite_eq_left rfl,fieldM_node1_1,tm_num,tm_num,
      termLift,fstPair,sndPair,condZ]
    split
    · rename_i e; rw [e,condZ,shiftNumS _ _ h]
    · rename_i e; rw [condNZ e]
  | set r i =>
    rw [level_eq,fieldM_node2_0,ite_eq_right (lit_ne (by decide)),fieldM_node2_1] at lvl
    subst s
    rw [fieldM_node2_0,ite_eq_right (lit_ne (by decide)),ite_eq_right (lit_ne (by decide)),
      fieldM_node2_1,fieldM_node2_2,tm_set,tm_set,termLift,fstPair,sndPair,condS]
    split
    · rename_i e; rw [Exec.eqvHit _ _ e,Exec.large (leZ _),addS]
    · rename_i e; rw [Exec.eqvMiss _ _ e]

theorem underAmount (s t p : M) :
    underM s (amount s p) t = amount s (consN t p) := by
  rw [amount_cons,underM]
  split
  · rename_i e; rw [Exec.eqvHit _ _ e.symm]
  · rename_i e; rw [Exec.eqvMiss _ _ (Ne.symm e)]

#print axioms liftTerm
#print axioms subTerm
#print axioms shiftTermUnder
end StockSponsor.PRA.Recode
