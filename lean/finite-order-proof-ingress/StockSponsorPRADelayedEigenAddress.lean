import StockSponsorPRADelayedRoofCongr

/-!
**Search terms** · eigenvariable addresses | exact extra negative guard | scoped bound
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

namespace Eigen
open StockD4EigenSource
open Static (Rep)
open StockWordFields (nth)
open Numeric (guard slot bindScope held)
open Roster (bumped)
set_option maxRecDepth 400
set_option maxHeartbeats 60000

def extra (s a b : M) :=
  sNegM (eAllM s (eNegM (eConjM (guard s (slot 0)) (render a (bindScope s b)))))

theorem ex_extra (p c b : M) :
    at1 exExtra.out.pr (pairN p (pairN c b)) = extra (nth p 1) (nth p 2) b := by
  let w := pairN p (pairN c b)
  have sort : at1 exSort.out.pr w = nth p 1 := by rw [sort_words.2,decoded_sort]
  have level : at1 exSort.level.out.pr w = nth p 1 := by
    change at1 exSort.out.pr w = _
    exact sort
  have rho : at1 exRho.out.pr w = b := by rw [scene_words.2.2.2,old_scope]
  have fm : at1 exForm.out.pr w = nth p 2 := by
    change at1 (field (one (one Aperture.Code.first (.proj 0)) (.proj 0)) 2) w = _
    unfold at1
    rw [StockWordFields.field_model,oneE,Equations.proj]
    change nth (at1 (one Aperture.Code.first (.proj 0)) w) 2 = _
    rw [StockModelEmptyGuardRoster.one_m,StockModelEmptyGuardRoster.src_m,
      StockModelEmptyGuardRoster.first_m,fstPair]
  erw [exExtra,Rep_Signed_neg_M,Rep_E_all_M,level,Rep_E_neg_M,Rep_E_conj_M,exGuard,
    Numeric.guard_rep,exMatrix,Rep.Scope_expression,Static.FmRec.applyAt,Rep_ofCode_M,
    Rep_pair_M,Numeric.bind_eval,sort,rho,fm,Rep.E_slot,args1_M,Rep_K_M,lit_zero]
  rfl

theorem addressAll (p c b : M) :
    let w := pairN p (pairN c b)
    let s := nth p 1
    let n := brRoofM (at1 target.out.pr w)
    at1 (key false) w = pairN (nth p 4) (pairN (bumped c s) (held s (ePM s n) b)) := by
  intro w s n
  change at1 (StockModelCompilerArm.arg 4 allCtx allScope) w = _
  rw [StockModelCompilerArm.arg_value,all_ctx,all_scope,allName,rep_bound,sameScene]
  rfl

theorem addressEx (p c b : M) :
    let w := pairN p (pairN c b)
    let s := nth p 1
    let n := brRoofM (consN (extra s (nth p 2) b) (at1 target.out.pr w))
    at1 (key true) w = pairN (nth p 4) (pairN (bumped c s) (held s (ePM s n) b)) := by
  intro w s n
  change at1 (StockModelCompilerArm.arg 4 exCtx exScope) w = _
  rw [StockModelCompilerArm.arg_value,ex_ctx,ex_scope,exName,rep_bound,exRoof,Rep_cons_M,ex_extra]
  have e : at1 (exRho.Scope_roof exScene.first exScene.second.second).out.pr w = at1 target.out.pr w := sameScene w
  rw [e]
  rfl

#print axioms addressAll
#print axioms addressEx
end Eigen
end StockSponsor.PRA.Delayed
