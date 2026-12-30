import StockSponsorPRADelayedExchangeInfer

/-!
**Search terms** · unfocus source assembly | positional exchange | guarded ordered targets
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

open StockModelOrderedCat (size size_cons len_app app_assoc)
open StockRawAppend (app app_cons)
open StockD4SourceRoofFactor (posList negList pos_cons neg_cons pos_list neg_list parts sizes)
open StockD4OldRootSigned (rootG FmPR)
open StockWordFields (nth field_model)
open StockModelCutInference (seqM)
open StockModelSourceGrammar (Parsed cannot_zero)
open StockModelCompilerArm (unarySlot)
open StockD4InferChildEquation (childTable)
open StockModelCutRootRoutes (guards ant)
open StockModelCutFirstCall (src)
open Aperture.Code (left right)
open StockD4CodeHeader (mkPR)


theorem pos_app (X Y w : M) : posList (app X Y) w = app (posList X w) (posList Y w) :=
  map_app ..
theorem neg_app (X Y w : M) : negList (app X Y) w = app (negList X w) (negList Y w) :=
  map_app ..

theorem slot_value (p c b L v : M) :
    at1 slotPR (pairN (pairN L v) (pairN p (pairN c b))) = nth p 1 := by
  let x := pairN (pairN L v) (pairN p (pairN c b))
  let a := push x Fin.elim0
  have a0 : a 0 = x := rfl
  change eval slotPR a = _
  unfold slotPR Aperture.Code.right src
  rw [oneE,oneE,Equations.proj,a0,gE,sndPair]
  unfold at1 Aperture.Code.left
  rw [field_model,oneE,Equations.proj]
  change nth (at1 (Aperture.Code.left (.proj 0)) (pairN p (pairN c b))) 1 = _
  unfold Aperture.Code.left at1
  rw [oneE,Equations.proj,fE,show push (pairN p (pairN c b)) Fin.elim0 0 = pairN p (pairN c b) from rfl,fstPair]

theorem exchange_routes (p q c b v : M) (s : Bool)
    (shape : Exchange s p (at1 inferAt.out.pr (pairN q (pairN c b)))
      (at1 inferAt.out.pr (pairN p (pairN c b)))) :
    let w := pairN p (pairN c b)
    let x := pairN q (pairN c b)
    let r := pairN (pairN (at1 inferAt.out.pr x) v) w
    Routes (at1 (routePR 2 s) r) (at1 target.out.pr w) (at1 target.out.pr x) := by
  intro w x r
  obtain ⟨a,X,Y,B,sz,top,hx,hy⟩ := shape
  have sl : at1 slotPR r = size X := (slot_value ..).trans sz.symm
  cases s
  all_goals
    simp [Bool.false_eq_true] at top hx hy
    have len := width_child p q c b v ⟨_,_,top⟩
    have dims := StockD4CutDimensions.exact (at1 inferAt.out.pr x) v p c b _ _ top
    unfold w x
    dsimp only at dims len
    rw [parts _ _ _ top,projected _ _ _ hx hy]
    rw [projected _ _ _ hx hy] at len
  · simp only [pos_app,pos_cons,guard_congr q p c b,pos_list X q p c c b,pos_list Y q p c c b,
      neg_list B q p c c b,app_assoc,app_cons] at len ⊢
    apply focus_route false _ _ _ _ _ len dims.1
    exact sl.trans (sizes X Y w).1.symm
  · simp only [neg_app,neg_cons,guard_congr q p c b,pos_list B q p c c b,neg_list X q p c c b,
      neg_list Y q p c c b] at len ⊢
    apply focus_route true _ _ _ _ _ len
    · change eval (Aperture.Code.add guards ant) (push r Fin.elim0) = _
      rw [addE,len_app,(sizes B Y _).1]
      exact congr (congrArg (fun i => (i ⊕ₚ ·)) dims.1) dims.2.1
    · exact sl.trans (sizes Y X w).2.symm

theorem exchangeRow (s : Bool) (p c b l r : M)
    (parse : Parsed .proof p) (tag : Aperture.PRA.head p = lit (6 + s.toNat))
    (live : at1 inferAt.out.pr (pairN p (pairN c b)) ≠ Z)
    (prev : previous baseOk (pairN p (pairN c b)) Z l) :
    let w := pairN p (pairN c b)
    wanted baseOk w (at3 thinBuild w l r) := by
  intro w
  let k := 6 + s.toNat
  have bound : k < 19 := by unfold k; cases s <;> decide
  have nz : p ≠ Z := fun e => cannot_zero (e ▸ parse)
  obtain ⟨child,inf,price⟩ := unary k (structBill 2 s) (struct_bytes 2 s (by decide))
    (by omega) p c b l parse tag prev
  rw [bill_value] at price
  have tr := StockD4InferChildEquation.source p c b parse
  rw [StockD4InferStrict.plainShape p c _ _ k tag nz bound,inf] at tr
  rw [tr] at live
  have shape := exchange_infer p c _ _ s tag nz live
  rw [← tr] at shape
  exact thin_build _ _ _ _ _ price
    (exchange_routes p (nth p (unarySlot k)) c b (plan l) s shape) child.1

#print axioms exchange_routes
#print axioms exchangeRow
end StockSponsor.PRA.Delayed
