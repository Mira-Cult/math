import StockSponsorPRADelayedLogicalInfer

/-!
**Search terms** · signed source geometry | logical block offsets | negation-left acceptance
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

open StockD4SourceRoofFactor (parts posList negList pos_cons neg_cons sizes)
open StockD4OldRootSigned (rootG FmPR)
open StockModelOrderedCat (size size_cons len_app)
open StockModelCutInference (seqM)
open StockModelCutRootRoutes (guards)
open StockWordFields (nth)
open StockRawAppend (app)
open Aperture.Code (constant left right)
open StockModelCutFirstCall (src)

theorem surface (p c b v L X Y : M) (top : at1 inferAt.out.pr (pairN p (pairN c b)) = seqM X Y) :
    let w := pairN p (pairN c b)
    let D := at1 target.out.pr w
    let H := at1 rootG w
    let r := packet w L v
    at1 guards r = size H ∧ at1 atR r = size H ⊕ₚ size X ∧
      Segment D Z H ∧ Segment D (size H) (posList X w) ∧
      Segment D (size H ⊕ₚ size X) (negList Y w) := by
  intro w D H r
  have h := StockD4CutDimensions.exact L v p c b X Y top
  refine ⟨h.1,?_,?_⟩
  · change eval atR (push r Fin.elim0) = _
    rw [atR,addE]
    exact congr (congrArg (fun i => (i ⊕ₚ ·)) h.1) h.2.1
  · unfold D
    rw [parts w X Y top]
    have e := full (app H (posList X w) |> fun g => app g (negList Y w))
    have l := e.left.right
    have u := e.right
    rw [addZero] at l
    rw [addZero,len_app,(sizes X Y w).1] at u
    exact ⟨e.left.left,l,u⟩

theorem tip_ok {d : Layout} {w q c b l r D : M}
    (h : wanted baseOk (pairN q (pairN c b)) l)
    (route : Routes (at1 (idsPR d)
      (packet w (at1 inferAt.out.pr (pairN q (pairN c b))) (plan l))) D
      (at1 target.out.pr (pairN q (pairN c b)))) :
    (tipOne d).Good (packet w (at1 inferAt.out.pr (pairN q (pairN c b))) (plan l)) l r D := by
  refine Shell.leaf (side:=false) (l:=l) (r:=r) h.1 ?_ route
  unfold at1 packet src
  rw [rightE,leftE,Equations.proj]
  exact (congrArg G (fstPair _ _)).trans (sndPair _ _)

theorem zero_hit (a D : M) : Z <ₚ at1 lenPR (consN a D) ∧ valAtM Z (consN a D) = a :=
  (full (consN a D)).here

theorem one_hit (a b D : M) : O <ₚ at1 lenPR (consN a (consN b D)) ∧
    valAtM O (consN a (consN b D)) = b := ((full (consN b D)).push a).here

theorem negLeft : Row (M:=M) 9 (unaryEmit 9 negLS) := by
  apply unary_row 9 negLS (by decide) bytes9
  intro p c b q l r R nz tag w x L tr live ok
  rw [tr] at live
  obtain ⟨a,X,Y,out,hx,hy⟩ := invert9 p c L R tag nz live
  have top := tr.trans out
  obtain ⟨gj,_,H,P,N⟩ := surface p c b (plan l) L _ _ top
  rw [pos_cons,← show render (node1M 3 a) b = at1 FmPR (pairN (node1M 3 a) b) from rfl,render_neg] at P
  rw [size_cons,addS] at N
  unfold negLS
  refine Shell.deny_ok (a:=render a b) (by rw [gj]; exact P.here) ?_
  apply tip_ok ok
  refine ids_ok _ p q c b _ _ _ _ top (H.push _) ?_ ?_
  · rw [hx]; dsimp only [Fits]; rw [lit_one,O,addSucc,addZero,addS,addZ]
    exact P.rest.push _
  · rw [hy,neg_cons]
    refine ⟨_,_,rfl,zero_hit _ _,?_⟩
    rw [lit_zero,addZ,lit_one,O,addSucc,addZero,size_cons,addS,addSucc]
    exact N.push _

#print axioms negLeft
end StockSponsor.PRA.Delayed
