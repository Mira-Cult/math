import StockSponsorPRADelayedBlocks

/-!
**Search terms** · logical incidence | inherited formulas | optional leading slot | contiguous stretch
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

structure Leg where
  start : Nat
  useSlot : Option Nat

def piece {U : Type} {u n t : U → Nat} (k : Leg) (base : Rep u n) (cnt : Rep u t) : PR 1 :=
  match k.useSlot with
  | none => (base.Paths_stretch (Rep.K k.start) cnt).out.pr
  | some i => ((Rep.K i).cons (base.Paths_stretch (Rep.K k.start) (cnt.diff (Rep.K 1)))).out.pr

def Fits (D : M) (k : Leg) (n T : M) : Prop :=
  match k.useSlot with
  | none => Segment D (n ⊕ₚ lit k.start) T
  | some i => ∃ a X, T = consN a X ∧ (lit i <ₚ size D ∧ valAtM (lit i) D = a) ∧
      Segment D (n ⊕ₚ lit k.start) X

theorem piece_ok {U : Type} {u n t : U → Nat} (k : Leg) (base : Rep u n)
    (cnt : Rep u t) (w D T : M) (len : at1 cnt.out.pr w = size T)
    (fit : Fits D k (at1 base.out.pr w) T) : Routes (at1 (piece k base cnt) w) D T := by
  unfold Fits at fit
  unfold piece
  cases e : k.useSlot with
  | none =>
    rw [e] at fit
    apply stretch _ _ _ _ _ _ len
    rw [Rep_K_M]; exact fit
  | some i =>
    rw [e] at fit
    obtain ⟨a,X,rfl,slot,rest⟩ := fit
    dsimp only
    rw [Rep_cons_M,Rep_K_M]
    refine Routes.prepend ?_ slot
    apply stretch
    · rw [diff_rep,Rep_K_M,len,size_cons,lit_one,O,subSS,subZ]
    · rw [Rep_K_M]; exact rest

structure Layout where
  added : Nat
  left : Leg
  right : Leg

open StockSponsor.Static.Rules (At Return)
open StockModelCutRootRoutes (guards ant)
open StockD4OldRootSigned (rootG c_eval)
open StockD4SourceRoofFactor (posList negList sizes pos_list neg_list)
open StockSponsor.Static.Occurrence (inputWord)
open StockWordFields (nth)
open StockModelCutInference (seqM)
open StockModelCutFirstCall (src)

abbrev scene := (At.scenePR (shape:=Z3Source.Pf.negL)).param Return
abbrev reply := Rep.item (A:=Return) (At.word (shape:=Z3Source.Pf.negL))
def guardPR (n : Nat) := (scene.first.Paths_guardsAt (Rep.K n)).out.pr
def leftBase (n : Nat) := (Rep.K n).sum scene.first.Paths_left0
def rightBase (n : Nat) := (leftBase n).sum scene.second.second.Seq_ant.length
def idsPR (d : Layout) : PR 1 :=
  two cat (two cat (guardPR d.added)
    (piece d.left (leftBase d.added) reply.first.Seq_ant.length))
    (piece d.right (rightBase d.added) reply.first.Seq_suc.length)

def packet (w L v : M) := pairN (pairN L v) w

theorem seq_length (w L v : M) :
    at1 reply.first.Seq_ant.length.out.pr (packet w L v) = size (nth L 0) ∧
    at1 reply.first.Seq_suc.length.out.pr (packet w L v) = size (nth L 1) := by
  have e (i : Nat) :
      at1 (one lenPR (field reply.first.out.pr i)) (packet w L v) = size (nth L i) := by
    rw [one_m]
    have h : at1 (field reply.first.out.pr i) (packet w L v) = nth L i := by
      change eval (field _ _) _ = _
      rw [StockWordFields.field_model]
      change nth (at1 reply.first.out.pr (pairN (pairN L v) w)) i = _
      rw [Rep_first_M,item_rep,fstPair]
    rw [h]; rfl
  exact ⟨e 0,e 1⟩

theorem ids_ok (d : Layout) (p q c b v D X Y : M)
    (top : at1 inferAt.out.pr (pairN p (pairN c b)) = seqM X Y) :
    let w := pairN p (pairN c b)
    let x := pairN q (pairN c b)
    let H := at1 rootG w
    let L := at1 inferAt.out.pr x
    let k := lit d.added ⊕ₚ size H
    Segment D (lit d.added) H →
    Fits D d.left k (posList (nth L 0) w) →
    Fits D d.right (k ⊕ₚ size X) (negList (nth L 1) w) →
    Routes (at1 (idsPR d) (packet w L v)) D (at1 target.out.pr x) := by
  intro w x H L k gh left right
  let r := packet w L v
  have dims := StockD4CutDimensions.exact L v p c b X Y top
  have slots := seq_length w L v
  have sz := sizes (nth L 0) (nth L 1) w
  have g : Routes (at1 (guardPR d.added) r) D H := by
    apply guarded scene.first (Rep.K d.added)
    · exact (StockD4CutDimensions.context L v p c b).trans (c_eval p c b).symm
    · rw [Rep_K_M]; exact gh
  have offset : at1 (leftBase d.added).out.pr r = k := by
    rw [leftBase,plus_rep,Rep_K_M]
    exact congrArg (fun z => lit d.added ⊕ₚ z) dims.1
  have offR : at1 (rightBase d.added).out.pr r = k ⊕ₚ size X := by
    rw [rightBase,plus_rep,offset]
    exact congrArg (fun z => k ⊕ₚ z) dims.2.1
  rw [projected x (nth L 0) (nth L 1) rfl rfl]
  have eq : at1 rootG x = H := guard_congr q p c b
  rw [eq,pos_list _ q p c c b,neg_list _ q p c c b]
  unfold idsPR
  rw [two_m,two_m,StockModelOrderedCat.cat_is_app,StockModelOrderedCat.cat_is_app]
  refine (g.join (piece_ok _ _ _ _ _ _ (slots.1.trans sz.1.symm) ?_)).join
    (piece_ok _ _ _ _ _ _ (slots.2.trans sz.2.symm) ?_)
  · rw [offset]; exact left
  · rw [offR]; exact right

#print axioms ids_ok
end StockSponsor.PRA.Delayed
