import StockSponsorPRADelayedMatrixMember
/-!
**Search terms** · EqSubst | matrix atomic dispatch | numeral sort | set index
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
namespace StockSponsor.PRA.Delayed.Covariance
open Aperture.PRA
open Static (Task Clause Calc Rep)
open Static.Matrix (View tyRules indexRules)
open Numeric
open StockIndexedSourcePRScope (natPR)
open StockModelSourceGrammar (Parsed)
open Z3Source (SortTy Tm NumTm)
open RichGentzen (Br E Tree)
open Linked (bit_eval digit)
variable {M : Type} [Ops M] [Model M]
variable {X : Type} {u : X → Nat} {s t : X → SortTy} {tm tm' : X → Tm} {v : X → View}
variable {r : X → Br} {a b : X → E}
attribute [local instance] Classical.propDecidable

def tyTable := Static.dispatch StockD4BotRender.entryTag
  [(Static.TmRec.numCase tyRules).box,(Static.TmRec.setVarCase tyRules).box]

def ixTable := Static.dispatch StockD4BotRender.entryTag
  [(Static.TmRec.numCase indexRules).box,(Static.TmRec.setVarCase indexRules).box]

theorem numeric_type (d : Rep u tm) (x : M) (tag : fieldM (at1 d.out.pr x) 0 = lit 0) :
    at1 d.Tm_ty.out.pr x = Z := by
  let a := at1 d.out.pr x
  have val : at1 (Static.TmRec.run tyRules).out.pr (pairN a Z) =
      closeVal tyTable.entry tyTable.turn tyTable.bound
        (Rep.ofInput (id : Tm × Nat → Tm × Nat)).first.out.pr (pairN a Z) := by
    unfold Static.TmRec.run Static.combine
    exact close_eval _ _ _
  rw [Rep.Tm_ty,Static.TmRec.applyAt,Rep_ofCode_M,Rep_pair_M,Rep_K_M,lit_zero,val]
  apply no_calls
  unfold tyTable
  refine dispatch_hit_all_M (i:=0) ((fm_tag a Z).trans tag) rfl ?_
  refine pure_all_M ?_
  dsimp only [Task.box,Clause.box,Rep.finish,Rep.into,Calc.pure,id_eq,tyRules,Static.Matrix.tyRules,
    Static.TmRec.numCase]
  rw [Rep.sortNat,Calc_K_M,lit_zero]

theorem set_type (d : Rep u tm) (x : M) (tag : fieldM (at1 d.out.pr x) 0 = lit 1) :
    at1 d.Tm_ty.out.pr x = S (fieldM (at1 d.out.pr x) 1) := by
  let a := at1 d.out.pr x
  have val : at1 (Static.TmRec.run tyRules).out.pr (pairN a Z) =
      closeVal tyTable.entry tyTable.turn tyTable.bound
        (Rep.ofInput (id : Tm × Nat → Tm × Nat)).first.out.pr (pairN a Z) := by
    unfold Static.TmRec.run Static.combine
    exact close_eval _ _ _
  rw [Rep.Tm_ty,Static.TmRec.applyAt,Rep_ofCode_M,Rep_pair_M,Rep_K_M,lit_zero,val]
  apply no_calls
  unfold tyTable
  refine dispatch_hit_all_M (i:=1) ((fm_tag a Z).trans tag) rfl ?_
  refine pure_all_M ?_
  dsimp only [Task.box,Clause.box,Rep.finish,Rep.into,Calc.pure,id_eq,tyRules,Static.Matrix.tyRules,
    Static.TmRec.setVarCase]
  rw [Rep.sortSet,Calc_succ_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair]

theorem set_index (d : Rep u tm) (x : M) (tag : fieldM (at1 d.out.pr x) 0 = lit 1) :
    at1 d.Matrix_index.out.pr x = fieldM (at1 d.out.pr x) 2 := by
  let a := at1 d.out.pr x
  have val : at1 (Static.TmRec.run indexRules).out.pr (pairN a Z) =
      closeVal ixTable.entry ixTable.turn ixTable.bound
        (Rep.ofInput (id : Tm × Nat → Tm × Nat)).first.out.pr (pairN a Z) := by
    unfold Static.TmRec.run Static.combine
    exact close_eval _ _ _
  rw [Rep.Matrix_index,Static.TmRec.applyAt,Rep_ofCode_M,Rep_pair_M,Rep_K_M,lit_zero,val]
  apply no_calls
  unfold ixTable
  refine dispatch_hit_all_M (i:=1) ((fm_tag a Z).trans tag) rfl ?_
  refine pure_all_M ?_
  dsimp only [Task.box,Clause.box,Rep.finish,Rep.into,Calc.pure,id_eq,indexRules,Static.Matrix.indexRules,
    Static.TmRec.setVarCase]
  rw [Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair]

theorem fits_val (g : Rep u s) (h : Rep u tm) (j : Rep u tm') (r : Rep u t) (z : M) :
    at1 (g.Matrix_fits h j r).out.pr z =
      if at1 g.out.pr z = Z then if at1 h.Tm_ty.out.pr z = Z then
        if at1 j.Tm_ty.out.pr z = at1 r.out.pr z then O else Z else Z else Z := by
  unfold Rep.Matrix_fits Rep.ifSort Rep.pick
  dsimp only [id]
  rw [Calc_change_M,Calc_pick_M,Calc_change_M,Calc_pick_M,Calc_change_M,Calc_pick_M]
  simp only [Rep.sortNat,Rep.Bool_true,Rep.Bool_false,Calc_K_M,lit_zero,lit_one]

theorem fm_eq (g : Rep u s) (h : Rep u tm) (j : Rep u tm') (z : M) :
    at1 (g.Fm_eq h j).out.pr z = node3M 1 (at1 g.out.pr z) (at1 h.out.pr z) (at1 j.out.pr z) := by
  rw [Rep.Fm_eq,Calc_change_M,args3_M]

theorem fm_mem (g : Rep u s) (h : Rep u tm) (j : Rep u tm') (z : M) :
    at1 (g.Fm_mem h j).out.pr z = node3M 2 (at1 g.out.pr z) (at1 h.out.pr z) (at1 j.out.pr z) := by
  rw [Rep.Fm_mem,Calc_change_M,args3_M]

theorem low_eq (p : Rep u v) (g : Rep u s) (h : Rep u tm) (j : Rep u tm') (q : Rep u r) (z : M)
    (mode : F (at1 p.out.pr z) = Z) :
    at1 (p.Matrix_eq g h j q).out.pr z =
      if at1 (g.Matrix_fits h j Rep.sortNat).out.pr z = Z then
        Closing.proof (render (node3M 1 (at1 g.out.pr z) (at1 h.out.pr z) (at1 j.out.pr z))
          (lscope (at1 p.out.pr z))) Z (at1 q.out.pr z)
      else at1 (p.Matrix_arithmetic h.Port_digit j.Port_digit q).out.pr z := by
  unfold Rep.Matrix_eq
  dsimp only [id]
  rw [bit_eval,Rep.View_high,Rep.fieldsView,Rep_first_M,ite_eq_left mode]
  unfold Rep.Matrix_lowEq
  dsimp only [id]
  rw [bit_eval,Pin.identity_val,expression,fm_eq,left]

theorem low_mem (p : Rep u v) (g : Rep u s) (h : Rep u tm) (j : Rep u tm') (q : Rep u r) (z : M)
    (mode : F (at1 p.out.pr z) = Z) :
    at1 (p.Matrix_mem g h j q).out.pr z =
      if at1 (g.Matrix_fits h j Rep.SortTy_real).out.pr z = Z then
        Closing.proof (render (node3M 2 (at1 g.out.pr z) (at1 h.out.pr z) (at1 j.out.pr z))
          (lscope (at1 p.out.pr z))) Z (at1 q.out.pr z)
      else at1 (p.Matrix_member h.Port_digit j.Matrix_index q).out.pr z := by
  unfold Rep.Matrix_mem
  dsimp only [id]
  rw [bit_eval,Rep.View_high,Rep.fieldsView,Rep_first_M,ite_eq_left mode]
  unfold Rep.Matrix_lowMem
  dsimp only [id]
  rw [bit_eval,Pin.identity_val,expression,fm_mem,left]

#print axioms set_index
#print axioms fits_val
#print axioms low_eq
#print axioms low_mem
end StockSponsor.PRA.Delayed.Covariance
