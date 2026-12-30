import StockSponsorPRADelayedFreshRoutes
import StockSponsorPRADelayedLayout
import StockD4DelayedEigenReturn

/-!
**Search terms** · eigenvariable child thinning | fresh guards and ordered context slots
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

open StockSponsor.Static (Rep Pack binary)
open StockModelOrderedCat (size size_cons)
open StockRawAppend (app)
open StockSponsor.Graph.Numeric (cat)
open Aperture.Code (add)
open StockModelEmptyGuardRoster (one_m two_m)

open StockSponsor.Static.Rules (At Return)
open StockModelCutRootRoutes (guards ant)
open StockD4OldRootSigned (rootG c_eval)
open StockD4SourceRoofFactor (posList negList sizes pos_list neg_list)
open StockSponsor.Static.Occurrence (inputWord)
open StockWordFields (nth)
open StockModelCutInference (seqM)
open StockModelCutFirstCall (src)

namespace Eigen
open StockD4EigenSource (allScene allSort exScene exSort decoded_sort sort_words)
open Numeric (held guard)
open Roster (bumped)

abbrev ctx := (allScene.param Return).first
abbrev existentialCtx := (exScene.param Return).first
-- Keep the source representation on each side to avoid normalizing the
-- whole tabulated name program when checking the two literal prices.
def opensPR (n i : Nat) :=
  if i = 0 then
    (existentialCtx.Paths_freshAt (Rep.K n) (exSort.param Return) (Rep.K i)).out.pr
  else (ctx.Paths_freshAt (Rep.K n) (allSort.param Return) (Rep.K i)).out.pr
def idsPR (i : Nat) (d : Layout) : PR 1 :=
  two cat (two cat (opensPR d.added i)
    (piece d.left (leftBase d.added) reply.first.Seq_ant.length))
    (piece d.right (rightBase d.added) reply.first.Seq_suc.length)

theorem ids_ok (i : Nat) (d : Layout) (p q c b v a D X Y : M)
    (top : at1 inferAt.out.pr (pairN p (pairN c b)) = seqM X Y) :
    let w := pairN p (pairN c b)
    let s := nth p 1
    let x := pairN q (pairN (bumped c s) (held s a b))
    let H := at1 rootG w
    let L := at1 inferAt.out.pr x
    let k := lit d.added ⊕ₚ size H
    Segment D (lit d.added) H →
    (lit i <ₚ size D ∧ valAtM (lit i) D = sPosM (guard s a)) →
    Fits D d.left k (posList (nth L 0) x) →
    Fits D d.right (k ⊕ₚ size X) (negList (nth L 1) x) →
    Routes (at1 (idsPR i d) (packet w L v)) D (at1 target.out.pr x) := by
  intro w s x H L k gh fresh left right
  let r := packet w L v
  have dims := StockD4CutDimensions.exact L v p c b X Y top
  have slots := seq_length w L v
  have sz := sizes (nth L 0) (nth L 1) x
  have g : Routes (at1 (opensPR d.added i) r) D (at1 rootG x) := by
    unfold opensPR
    split
    · have z : at1 existentialCtx.out.pr r = c := StockD4CutDimensions.context L v p c b
      have sort : at1 (exSort.param Return).out.pr r = s := by
        unfold r packet
        rw [param_rep,sort_words.2,decoded_sort]
      have h := Roster.freshRoutes existentialCtx (Rep.K d.added) (exSort.param Return) (Rep.K i)
        r p q b D a
      rw [Rep_K_M,z,Rep_K_M,sort] at h
      exact h gh fresh
    have z : at1 ctx.out.pr r = c := StockD4CutDimensions.context L v p c b
    have sort : at1 (allSort.param Return).out.pr r = s :=
      (param_rep allSort _ _).trans (decoded_sort p c b)
    have h := Roster.freshRoutes ctx (Rep.K d.added) (allSort.param Return) (Rep.K i)
      r p q b D a
    rw [Rep_K_M,z,Rep_K_M,sort] at h
    exact h gh fresh
  have offset : at1 (leftBase d.added).out.pr r = k := by
    rw [leftBase,plus_rep,Rep_K_M]
    exact congrArg (fun z => lit d.added ⊕ₚ z) dims.1
  have offR : at1 (rightBase d.added).out.pr r = k ⊕ₚ size X := by
    rw [rightBase,plus_rep,offset]
    exact congrArg (fun z => k ⊕ₚ z) dims.2.1
  rw [projected x (nth L 0) (nth L 1) rfl rfl]
  unfold idsPR
  rw [two_m,two_m,StockModelOrderedCat.cat_is_app,StockModelOrderedCat.cat_is_app]
  refine (g.join (piece_ok _ _ _ _ _ _ (slots.1.trans sz.1.symm) ?_)).join
    (piece_ok _ _ _ _ _ _ (slots.2.trans sz.2.symm) ?_)
  · rw [offset]; exact left
  · rw [offR]; exact right

#print axioms ids_ok
end Eigen
end StockSponsor.PRA.Delayed
