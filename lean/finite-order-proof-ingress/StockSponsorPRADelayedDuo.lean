import StockSponsorPRADelayedBinary

/-!
**Search terms** · binary return selection | branch-specific incidence lists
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

abbrev duoScene := (At.scenePR (shape:=Z3Source.Pf.negL)).param (Return × Return)
abbrev bothReplies := Rep.item (A:=Return × Return) (At.word (shape:=Z3Source.Pf.negL))
abbrev pickReply (side : Bool) :
    Rep (fun z : (Return × Return) × StockSponsor.Static.Rules.At Z3Source.Pf.negL =>
      Aperture.Batch.encode (StockSponsor.Static.code z.1) (At.word (shape:=Z3Source.Pf.negL) z.2))
      (fun z => if side then z.1.2 else z.1.1) := by
  cases side
  · exact bothReplies.first
  · exact bothReplies.second
def duoGuard (n : Nat) := (duoScene.first.Paths_guardsAt (Rep.K n)).out.pr
def baseL (n : Nat) := (Rep.K n).sum duoScene.first.Paths_left0
def baseR (n : Nat) := (baseL n).sum duoScene.second.second.Seq_ant.length
def duoIds (d : Layout) (side : Bool) : PR 1 :=
  two cat (two cat (duoGuard d.added)
    (piece d.left (baseL d.added) (pickReply side).first.Seq_ant.length))
    (piece d.right (baseR d.added) (pickReply side).first.Seq_suc.length)

theorem duo_length (w U V L t : M) (side : Bool) (e : (if side then V else U) = pairN L t) :
    at1 (pickReply side).first.Seq_ant.length.out.pr (packet w U V) = size (nth L 0) ∧
    at1 (pickReply side).first.Seq_suc.length.out.pr (packet w U V) = size (nth L 1) := by
  have e (i : Nat) :
      at1 (one lenPR (field (pickReply side).first.out.pr i)) (packet w U V) = size (nth L i) := by
    rw [one_m]
    have h : at1 (field (pickReply side).first.out.pr i) (packet w U V) = nth L i := by
      change eval (field _ _) _ = _
      rw [StockWordFields.field_model]
      change nth (at1 (pickReply side).first.out.pr (pairN (pairN U V) w)) i = _
      rw [Rep_first_M]
      have k : at1 (pickReply side).out.pr (pairN (pairN U V) w) = pairN L t := by
        cases side
        · change at1 bothReplies.first.out.pr (pairN (pairN U V) w) = pairN L t
          rw [Rep_first_M,item_rep,fstPair]; exact e
        · change at1 bothReplies.second.out.pr (pairN (pairN U V) w) = pairN L t
          rw [Rep_second_M,item_rep,sndPair]; exact e
      rw [k,fstPair]
    rw [h]; rfl
  exact ⟨e 0,e 1⟩

theorem duo_ok (d : Layout) (side : Bool) (p q c b U V t D X Y : M)
    (top : at1 inferAt.out.pr (pairN p (pairN c b)) = seqM X Y) :
    let w := pairN p (pairN c b)
    let x := pairN q (pairN c b)
    let H := at1 rootG w
    let L := at1 inferAt.out.pr x
    let k := lit d.added ⊕ₚ size H
    (if side then V else U) = pairN L t →
    Segment D (lit d.added) H →
    Fits D d.left k (posList (nth L 0) w) →
    Fits D d.right (k ⊕ₚ size X) (negList (nth L 1) w) →
    Routes (at1 (duoIds d side) (packet w U V)) D (at1 target.out.pr x) := by
  intro w x H L k e gh left right
  let r := packet w U V
  have dims := StockD4CutDimensions.exact U V p c b X Y top
  have slots := duo_length w U V L t side e
  have sz := sizes (nth L 0) (nth L 1) w
  have g : Routes (at1 (duoGuard d.added) r) D H := by
    apply guarded duoScene.first (Rep.K d.added)
    · exact (StockD4CutDimensions.context U V p c b).trans (c_eval p c b).symm
    · rw [Rep_K_M]; exact gh
  have offset : at1 (baseL d.added).out.pr r = k := by
    rw [baseL,plus_rep,Rep_K_M]
    exact congrArg (fun z => lit d.added ⊕ₚ z) dims.1
  have offR : at1 (baseR d.added).out.pr r = k ⊕ₚ size X := by
    rw [baseR,plus_rep,offset]
    exact congrArg (fun z => k ⊕ₚ z) dims.2.1
  rw [projected x (nth L 0) (nth L 1) rfl rfl]
  have eq : at1 rootG x = H := guard_congr q p c b
  rw [eq,pos_list _ q p c c b,neg_list _ q p c c b]
  unfold duoIds
  rw [two_m,two_m,StockModelOrderedCat.cat_is_app,StockModelOrderedCat.cat_is_app]
  refine (g.join (piece_ok _ _ _ _ _ _ (slots.1.trans sz.1.symm) ?_)).join
    (piece_ok _ _ _ _ _ _ (slots.2.trans sz.2.symm) ?_)
  · rw [offset]; exact left
  · rw [offR]; exact right

#print axioms duo_ok
end StockSponsor.PRA.Delayed
