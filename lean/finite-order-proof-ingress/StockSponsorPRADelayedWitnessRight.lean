import StockSponsorPRADelayedWitnessLeft

/-!
**Search terms** · existential right | guard offer and exact child slots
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

open StockD4CodeHeader (mkPR packed)
open StockIndexedUnifiedPRScaffold (valuePR)
open Aperture.Code (constant)
open StockSponsor.Static (Rep)




namespace Witness
open StockD4SourceRoofFactor (posList negList pos_cons neg_cons)
open StockD4OldRootSigned (FmPR)
open StockModelOrderedCat (size size_cons)
open StockModelCutRootRoutes (guards)
open StockWordFields (nth)
open Numeric (guard slot bindScope term render_forall render_exists)
open StockModelCompilerArm (unarySlot)
open StockD4InferChildEquation (childTable)

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

theorem row21 (code : PR 2) (g : GuardSound (M:=M) true code) :
    ScopedRow (M:=M) 21 (unaryEmit 21 (exShell (guardProgram code))) := by
  intro p c b l r h w hl _
  obtain ⟨ok,inf,price⟩ := unary 21 _ (bytes21 (guardProgram code)) (by decide) p c b l h.1 h.2.1 hl
  have z := ready true p c b h
  rw [inf] at z
  apply unary_emit _ _ _ _ _ _ _ price
  let q := nth p (unarySlot 21)
  let L := at1 inferAt.out.pr (pairN q (pairN c b))
  let s := nth p 1
  let a := nth p 2
  let t := nth p 3
  have out := z.output
  have sel : nth L 1 = consN (body s a t) (Aperture.PRA.tail (nth L 1)) := z.selected
  simp only [top,ite_true] at out
  obtain ⟨_,gj,H,P,N⟩ := surface p c b (plan l) L _ _ out
  rw [neg_cons,← show render (node2M 8 s a) b = at1 FmPR (pairN (node2M 8 s a) b) from rfl,
      render_exists] at N
  unfold exShell
  let B := eNegM (eConjM (guard s (slot 0)) (render a (bindScope s b)))
  refine Shell.affirm_ok (a:=eAllM s B) (by rw [gj]; exact N.here) ?_
  refine Shell.inst_ok (u:=s) (a:=B) (by rw [const_at,lit_zero]; exact zero_hit _ _)
    (by rw [term_value]; exact z.checked) ?_
  unfold B
  rw [term_value,Numeric.plug_neg,Numeric.plug_conj,z.test,z.opened]
  refine Shell.deny_ok (by rw [const_at,lit_zero]; exact zero_hit _ _) ?_
  refine Shell.offer_ok (by rw [const_at,lit_zero]; exact zero_hit _ _) (guard_ok g h L l r) ?_
  apply tip_ok ok
  refine ids_ok _ p q c b _ _ _ _ out ((((H.push _).push _).push _).push _) ?_ ?_
  · dsimp only [Fits]
    simp only [four_steps,lit_zero,addSucc,addZero,addZ]
    exact (((P.push _).push _).push _).push _
  · rw [sel,neg_cons]
    dsimp only [Fits]
    refine ⟨_,_,rfl,zero_hit _ _,?_⟩
    simp only [four_steps,lit_one,O,addS,addSucc,addZero,addZ]
    exact (((N.rest.push _).push _).push _).push _

#print axioms row21
end Witness
end StockSponsor.PRA.Delayed
