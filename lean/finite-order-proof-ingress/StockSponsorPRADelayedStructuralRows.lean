import StockSponsorPRADelayedStructuralInfer

/-!
**Search terms** · structural assembly | ordered child frame | exact weakening and contraction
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

theorem width_child (p q c b v : M) (top : ∃ X Y,
    at1 inferAt.out.pr (pairN p (pairN c b)) = seqM X Y) :
    let w := pairN p (pairN c b)
    let x := pairN q (pairN c b)
    let r := pairN (pairN (at1 inferAt.out.pr x) v) w
    at1 widthPR r = size (at1 target.out.pr x) := by
  intro w x r
  let L := at1 inferAt.out.pr x
  obtain ⟨X,Y,h⟩ := top
  have g := (StockD4CutDimensions.exact L v p c b X Y h).1
  have seq : at1 childSeq r = L := by
    unfold childSeq left src at1
    have e : push r Fin.elim0 0 = pairN (pairN L v) w := rfl
    rw [oneE,oneE,Equations.proj,e,fE,StockModelEmptyGuardRoster.first_m,fstPair,fstPair]
  have formula : at1 widthPR r = (at1 guards r ⊕ₚ size (nth L 0)) ⊕ₚ size (nth L 1) := by
    change eval widthPR (push r Fin.elim0) = _
    unfold widthPR
    rw [addE,addE,oneE,oneE,field_model,field_model]
    change _ ⊕ₚ size (nth (at1 childSeq r) 0) ⊕ₚ size (nth (at1 childSeq r) 1) = _
    rw [seq]; rfl
  have sz := sizes (nth L 0) (nth L 1) x
  rw [formula,projected x (nth L 0) (nth L 1) rfl rfl,len_app,len_app,sz.1,sz.2]
  have eg : at1 guards r = size (at1 rootG x) :=
    g.trans (congrArg size (guard_congr p q c b))
  rw [eg]

set_option linter.unusedSimpArgs false in
theorem structural_routes (p q c b v : M) (s : Bool) (j : Nat) (h : j < 2)
    (shape : ∃ a X Y, at1 inferAt.out.pr (pairN p (pairN c b)) = inserted s a X Y ∧
      PreFrame s j (at1 inferAt.out.pr (pairN q (pairN c b))) a X Y) :
    let w := pairN p (pairN c b)
    let x := pairN q (pairN c b)
    let r := pairN (pairN (at1 inferAt.out.pr x) v) w
    Routes (at1 (routePR j s) r) (at1 target.out.pr w) (at1 target.out.pr x) := by
  intro w x r
  obtain ⟨a,X,Y,top,hx,hy⟩ := shape
  have tags : j = 0 ∨ j = 1 := by omega
  rcases tags with rfl|rfl <;> cases s
  all_goals
    simp only [inserted,ite_true,ite_false,Bool.false_eq_true,Bool.not_true,Bool.not_false,
      Bool.false_or,Bool.true_or,beq_self_eq_true,show (1 == (0 : Nat)) = false by decide] at top hx hy
    have len := width_child p q c b v ⟨_,_,top⟩
    have dims := StockD4CutDimensions.exact (at1 inferAt.out.pr x) v p c b _ _ top
    unfold w x
    dsimp only at dims len
    rw [parts _ _ _ top,projected _ _ _ hx hy]
    rw [projected _ _ _ hx hy] at len
    simp only [pos_cons,neg_cons,guard_congr q p c b,pos_list X q p c c b,neg_list Y q p c c b] at len ⊢
  · rw [app_assoc,app_assoc,app_cons]
    rw [app_assoc] at len
    exact weak_route false _ _ _ _ len dims.1
  · apply weak_route true _ _ _ _ len
    change eval (Aperture.Code.add guards ant) (push r Fin.elim0) = _
    rw [addE,len_app,(sizes X Y _).1]
    exact congr (congrArg (fun i => (i ⊕ₚ ·)) dims.1) dims.2.1
  · rw [app_assoc,app_assoc,app_cons,app_cons,app_cons]
    rw [app_assoc,app_cons,app_cons] at len
    exact ctr_route false _ _ _ _ len dims.1
  · apply ctr_route true _ _ _ _ len
    change eval (Aperture.Code.add guards ant) (push r Fin.elim0) = _
    rw [addE,len_app,(sizes X Y _).1]
    exact congr (congrArg (fun i => (i ⊕ₚ ·)) dims.1) dims.2.1

#print axioms structural_routes
end StockSponsor.PRA.Delayed
