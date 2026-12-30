import StockSponsorPRADelayedEigenRight

/-!
**Search terms** · existential elimination | eigenvariable | exL | row 22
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
set_option maxRecDepth 950
set_option maxHeartbeats 400000

open StockD4SourceRoofFactor (posList negList pos_cons neg_cons)
open StockD4OldRootSigned (FmPR)
open StockModelOrderedCat (size size_cons)
open StockModelCutRootRoutes (guards)
open StockModelCutFirstCall (src)
open Aperture.Code (left right)
open StockModelCutInference (seqM)
open Numeric (render_forall render_exists lift_lists seq_lift)

theorem row22 : ScopedRow (M:=M) 22 (build true existential) := by
  intro p c b l r h w hl _
  obtain ⟨ok,inf,price⟩ := stored baseOk true p c b l h.1 h.2.1 h.2.2.1 hl
  rw [ex_price] at price
  apply build_ok _ _ _ _ _ _ _ price
  rw [addressEx] at ok inf ⊢
  obtain ⟨out,sub,pa,pb,opened⟩ := ready true p c b h
  rw [inf] at sub
  simp only [eigTop,eigBelow,ite_true] at out sub
  let q := nth p 4
  let s := nth p 1
  let a := nth p 2
  let Q := nth p 3
  let n := brRoofM (consN (extra s a b) (at1 target.out.pr w))
  let u := ePM s n
  let x := pairN q (pairN (bumped c s) (held s u b))
  let L := at1 inferAt.out.pr x
  obtain ⟨gj,_,H,P,N⟩ := surface p c b (plan l) L _ _ out
  rw [pos_cons,← show render (node2M 8 s a) b = at1 FmPR (pairN (node2M 8 s a) b) from rfl,
    render_exists] at P
  rw [size_cons,addS] at N
  unfold existential
  refine Shell.deny_ok (a:=eAllM s (eNegM (eConjM (guard s (slot 0)) (render a (bindScope s b)))))
    (by rw [gj]; exact P.here) ?_
  refine Shell.fam_ok (by rw [const_at,lit_zero]; exact zero_hit _ _) ?_
  rw [Numeric.plug_neg,Numeric.plug_conj,Numeric.open_guard _ _ (Numeric.lift_p ..),opened]
  refine Shell.affirm_ok (by rw [const_at,lit_zero]; exact zero_hit _ _) ?_
  refine Shell.split_ok (by rw [const_at,lit_zero]; exact zero_hit _ _) ?_
  apply tip_ok ok
  refine ids_ok _ _ p q c b _ u _ _ _ out (((((H.push _).push _).push _).push _).push _)
    (zero_hit _ _) ?_ ?_
  · rw [sub,(StockModelCutInference.fields ..).1,pos_cons,(seq_lift ..).1,
      (lift_lists p c q (bumped c s) b u s _ pa).1]
    dsimp only [Fits]
    refine ⟨_,_,rfl,one_hit _ _ _,?_⟩
    simp only [five_steps,lit_one,O,addS,addSucc,addZero,addZ]
    exact ((((P.rest.push _).push _).push _).push _).push _
  · rw [sub,(StockModelCutInference.fields ..).2,(seq_lift ..).2,
      (lift_lists p c q (bumped c s) b u s _ pb).2.1]
    simp only [Fits,five_steps,lit_zero,size_cons,addS,addSucc,addZero,addZ]
    exact ((((N.push _).push _).push _).push _).push _

#print axioms row22
end Eigen
end StockSponsor.PRA.Delayed
