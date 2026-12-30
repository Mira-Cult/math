import StockSponsorPRADelayedHigher

/-!
**Search terms** · all finite orders | nonstandard equality recursion | exact successor equation
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pair)
open Aperture.PRA
open Aperture.PRA.StockWordFields (push_model tail_model)
open Aperture.PRA.StockPairRaw (cons_eta)
open StockD4CodeHeader (frame instr plan mk okPR and_eval eq_eval)
open StockD4CodeBasic (header sel f p)
open StockD4CodeSigned (vals fields sel_eval)
open StockD4CodeMux (mux chosen select)
open StockIndexedUnifiedPRArithmetic (field matchTag)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockIndexedUnifiedPRPaint (pushPR)
open StockIndexedUnifiedPRScaffold (tailPR)
open StockIndexedUnifiedPRRawPaint (paintPR)
open StockIndexedUnifiedPRRawRoles (big)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]


open StockD4CodeHeader (instr_mk frame_mk plan_mk)
open StockD4CompanionInvariant (wanted previous)
open StockD4LeafInfer (tagWord firstArg)
open StockSponsor.Static.Occurrence (target inferAt)

namespace Numeric
open Static (Rep)
open Static.NumFold (step)
open StockIndexedUnifiedPRTableAt (appendAt tableAt)
open StockIndexedSourcePRScope (srcTag srcField testTag)
open StockLegacyInitGate (equalEval)
open StockWordFields (const_model)
open StockModelEmptyGuardRoster (binary_m)


open RichGentzen (E)
open Static (Pack)
open StockIndexedUnifiedPRRawPaintRows (mapVec)
open StockIndexedUnifiedPRScaffold (lookupPR)
open StockRawAppend (app app_cons app_zero)
open Aperture.Code (eqIf left right constant)

variable {X : Type} {u : X → Nat} {l : X → Static.Scope} {s : X → Z3Source.SortTy}

open Static (Task Calc Clause Branch)
open Template (numWord tmWord shift)
open Z3Source (NumTm Tm)

open Static.EqProgram (equation Data zero higher)
open Static (code)
open StockD4BotRender (menu)
open StockD4OldRootSigned (FmPR)


open Aperture.Code (chooseZero pred)
open Static (join)
open Static.EqProgram (upper lower result)


def eqAt (s a b : M) := at1 equation.pr (pairN s (pairN a b))

theorem flag_eval (x : M) : at1 (left (.proj 0)) x = Aperture.PRA.F x := by
  unfold at1; rw [leftE,Equations.proj]; rfl

theorem eq_total (t : M) :
    Terminates eqTable.entry eqTable.turn eqTable.bound rankEq t := by
  let p : PR 2 := inc .zero
  let q : PR 3 := inc .zero
  have hp (x : M) : at2 p Z x = O := by unfold at2 p; rw [incE,Equations.zero]; rfl
  have hq (x y : M) : at3 q Z x y = O := by unfold at3 q; rw [incE,Equations.zero]; rfl
  have result := close_rec_local_M eqTable.entry eqTable.turn eqTable.bound rankEq p q Z
    (fun x _ => by
      change BranchAllM eqTable x _ _ _
      unfold eqTable
      by_cases e : Aperture.PRA.F x = Z
      · apply branch_lo ((flag_eval x).trans e)
        exact pure_all_M (hq _ _)
      apply branch_hi (by rw [flag_eval]; exact e)
      rw [upper_bytes]
      refine clause_bind_all_M (np:=1) (nq:=0) (Mid:=fun _ => True) ?_ (fun _ _ => pure_all_M (hq _ _))
      refine invoke_all_M ⟨?_,hp _⟩ (fun _ _ => trivial)
      rw [call_eq,rank_eq,rank_eq,fstPair]
      change S (Aperture.PRA.P (Aperture.PRA.F x)) ≤ₚ Aperture.PRA.F x
      conv => rhs; rw [← pos e]
      exact leR _) t (hp t)
  exact result.1

theorem eq_succ (s a b : M) :
    eqAt (S s) a b = stepEq s a b (eqAt s (slot 1) (slot 0)) := by
  let x := pairN (S s) (pairN a b)
  let y := pairN s (pairN (slot 1) (slot 0))
  let out := stepEq s a b (eqAt s (slot 1) (slot 0))
  have c : at1 callEq x = y := by rw [call_eq,fstPair,predS]
  have loc : BranchAllM eqTable x (fun w => at1 rankEq w <ₚ at1 rankEq x)
      (fun w r => r = at1 equation.pr w) (fun r => r = out) := by
    unfold eqTable
    apply branch_hi (by rw [flag_eval,fstPair]; exact Equations.nz _)
    rw [upper_bytes]
    refine clause_bind_all_M (np:=1) (nq:=0) (Mid:=fun r => r = at1 equation.pr y) ?_ ?_
    · refine invoke_all_M ?_ (fun r h => h.trans (congrArg _ c))
      rw [c,rank_eq,rank_eq,fstPair,fstPair]
      exact leR _
    · intro r hr
      refine pure_all_M ?_
      rw [hr]
      exact finish_eq ..
  obtain ⟨_,rfl,h⟩ := loc.toLocalM (at1 equation.pr) (fun _ _ => rfl)
  unfold eqAt
  rw [eq_value]
  exact (clause_unfold_M (Nat.le_refl _) (h.weaken
    (fun w _ hh => ⟨hh.1,eq_total w,(eq_value w).symm.trans hh.2.symm⟩) (Nat.le_refl _))).2

#print axioms eq_total
#print axioms eq_succ
end Numeric
end StockSponsor.PRA.Delayed
