import StockSponsorPRADelayedWitnessBytes

/-!
**Search terms** · guarded witness rules | allL exR | literal source price and signed route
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

def frameAt (ex : Bool) (p c b : M) :=
  let s := nth p 1
  let a := nth p 2
  let w := nth p 3
  let D := at1 target.out.pr (pairN p (pairN c b))
  let g := guard s (term w b)
  let t := render (body s a w) b
  let h := eAllM s (eNegM (eConjM (guard s (slot 0)) (render a (bindScope s b))))
  let u := if ex then eConjM g t else eConjM g (eNegM t)
  consN (sNegM g) (consN (sNegM u) (consN (sPosM (eNegM u))
    (if ex then consN (sPosM h) D else D)))

def guardProgram (code : PR 2) : PR 4 := two code (one Aperture.Code.second (.proj 0)) (.proj 3)

def GuardSound (ex : Bool) (code : PR 2) : Prop :=
  ∀ p c b L v : M, Source (tagOf ex) p c b →
    let w := pairN p (pairN c b)
    let D := frameAt ex p c b
    at2 baseOk (at2 code w D) D = O ∧ plan (at2 code w D) = at1 (cost ex) (packet w L v)

theorem guard_ok {ex : Bool} {code : PR 2} (g : GuardSound (M:=M) ex code)
    {p c b : M} (h : Source (tagOf ex) p c b) (L l r : M) :
    Shell.Good (.custom (cost ex) (guardProgram code))
      (packet (pairN p (pairN c b)) L (plan l)) l r (frameAt ex p c b) := by
  apply Shell.custom_ok
  let w := pairN p (pairN c b)
  let D := frameAt ex p c b
  have val : eval (guardProgram code) (push (packet w L (plan l)) (push l (push r (push D Fin.elim0)))) =
      at2 code w D := by
    rw [guardProgram,twoE,oneE,Equations.proj,Equations.proj,gE]
    exact congrArg (fun y => at2 code y D) (sndPair _ _)
  dsimp only
  rw [val]
  exact g p c b L (plan l) h

theorem row19 (code : PR 2) (g : GuardSound (M:=M) false code) :
    ScopedRow (M:=M) 19 (unaryEmit 19 (allShell (guardProgram code))) := by
  intro p c b l r h w hl _
  obtain ⟨ok,inf,price⟩ := unary 19 _ (bytes19 (guardProgram code)) (by decide) p c b l h.1 h.2.1 hl
  have z := ready false p c b h
  rw [inf] at z
  apply unary_emit _ _ _ _ _ _ _ price
  let q := nth p (unarySlot 19)
  let L := at1 inferAt.out.pr (pairN q (pairN c b))
  let s := nth p 1
  let a := nth p 2
  let t := nth p 3
  have out := z.output
  have sel : nth L 0 = consN (body s a t) (Aperture.PRA.tail (nth L 0)) := z.selected
  simp only [top,ite_false,Bool.false_eq_true] at out
  obtain ⟨gj,_,H,P,N⟩ := surface p c b (plan l) L _ _ out
  rw [pos_cons,← show render (node2M 7 s a) b = at1 FmPR (pairN (node2M 7 s a) b) from rfl,
      render_forall] at P
  rw [size_cons,addS] at N
  unfold allShell
  refine Shell.inst_ok (u:=s) (a:=arrM (guard s (slot 0)) (render a (bindScope s b)))
    (by rw [gj]; exact P.here) (by rw [term_value]; exact z.checked) ?_
  rw [term_value,Numeric.plug_arr,z.test,z.opened,arrM]
  refine Shell.deny_ok (by rw [const_at,lit_zero]; exact zero_hit _ _) ?_
  refine Shell.offer_ok (by rw [const_at,lit_zero]; exact zero_hit _ _) (guard_ok g h L l r) ?_
  refine Shell.affirm_ok (by rw [const_at,lit_zero]; exact zero_hit _ _) ?_
  apply tip_ok ok
  refine ids_ok _ p q c b _ _ _ _ out ((((H.push _).push _).push _).push _) ?_ ?_
  · rw [sel,pos_cons]
    dsimp only [Fits]
    refine ⟨_,_,rfl,zero_hit _ _,?_⟩
    simp only [four_steps,lit_one,O,addS,addSucc,addZero,addZ]
    exact (((P.rest.push _).push _).push _).push _
  · dsimp only [Fits]
    simp only [four_steps,lit_zero,size_cons,addS,addSucc,addZero,addZ]
    exact (((N.push _).push _).push _).push _

#print axioms row19
end Witness
end StockSponsor.PRA.Delayed
