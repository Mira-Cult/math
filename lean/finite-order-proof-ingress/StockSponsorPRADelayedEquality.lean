import StockSponsorPRADelayedIsNat

/-!
**Search terms** · source natural equality | exact EqProgram | bottom sort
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

def eqTable := Branch.either (left (.proj 0)) zero.box higher.box

theorem eq_value (x : M) : at1 equation.pr x =
    closeVal eqTable.entry eqTable.turn eqTable.bound
      (Rep.ofInput (id : Data → Data)).first.out.pr x := by
  unfold equation
  exact close_eval _ _ _

theorem eq_nat (a b : M) : at1 equation.pr (pairN Z (pairN a b)) = natEq a b := by
  rw [eq_value]
  apply no_calls
  let x := pairN Z (pairN a b)
  have entry : at1 eqTable.entry x = pairN Z (at1 zero.box.entry x) := by
    unfold eqTable Branch.either at1
    have e : push x Fin.elim0 0 = x := rfl
    rw [chooseE,leftE,Equations.proj,e,fstPair,condZ,pairE,constE,lit_zero]
  unfold BranchAllM
  rw [entry]
  have z : BranchAllM zero.box x (fun _ => False) (fun _ _ => True)
      (fun y => y = natEq a b) := by
    refine pure_all_M ?_
    dsimp only [Clause.box,Rep.into,Calc.pure,zero]
    simp only [Rep_E_conj_M,Rep_E_eq_M,isNat_eval,x]
    erw [Rep_first_M,Rep_second_M,Rep_second_M,Rep_second_M,Rep_ofInput_M,sndPair,fstPair,sndPair]
    rfl
  exact (branch_left_all_M (flag:=left (.proj 0)) (l:=zero.box) (q:=higher.box) z).weaken
    (fun _ h => h) (fun _ _ h => h) (fun _ h => h) (Nat.le_max_left _ _)

theorem equality_eval {a b : X → E} (g : Rep u s) (p : Rep u a) (q : Rep u b)
    (x : M) (e : at1 g.out.pr x = Z) :
    at1 (g.E_equality p q).out.pr x = natEq (at1 p.out.pr x) (at1 q.out.pr x) := by
  rw [Rep.E_equality,Calc_before_M,Rep_pair_M,Rep_pair_M,e,eq_nat]

theorem render_eq (a d b : M) :
    render (node3M 1 Z a d) b = natEq (term a b) (term d b) := by
  let w := node3M 1 Z a d
  have tag := (fm_tag w b).trans (fieldM_node3_0 ..)
  apply fm_finish
  unfold StockD4BotRender.table menu
  refine dispatch_hit_all_M (i:=1) tag rfl ?_
  refine pure_all_M ?_
  dsimp only [Task.box,Clause.box,Rep.finish,Rep.into,Calc.pure,id_eq,StockD4BotRender.rules,
    Static.Scope.formulas,Static.FmRec.eqCase]
  rw [equality_eval]
  · simp only [term_eval,Rep_extract_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,
      fstPair,sndPair,fieldM_node3_2,fieldM_node3_3]
  · rw [Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair,fieldM_node3_1]

#print axioms eq_nat
#print axioms render_eq
end Numeric
end StockSponsor.PRA.Delayed
