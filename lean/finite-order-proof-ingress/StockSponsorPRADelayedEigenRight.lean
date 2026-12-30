import StockSponsorPRADelayedEigenAddress
import StockSponsorPRADelayedEigenPrice

/-!
**Search terms** · universal introduction | eigenvariable | allR | row 20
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

theorem tip_ok {i : Nat} {d : Layout} {w x l r D : M}
    (h : wanted baseOk x l)
    (route : Routes (at1 (idsPR i d)
      (packet w (at1 inferAt.out.pr x) (plan l))) D (at1 target.out.pr x)) :
    (tip i d).Good (packet w (at1 inferAt.out.pr x) (plan l)) l r D := by
  refine Shell.leaf (side:=false) (l:=l) (r:=r) h.1 ?_ route
  unfold at1 packet src
  rw [rightE,leftE,Equations.proj]
  exact (congrArg G (fstPair _ _)).trans (sndPair _ _)

omit [Model M] in
theorem five_steps : (lit 5 : M) = S (S (S (S (S Z)))) := rfl

theorem row20 : ScopedRow (M:=M) 20 (build false universal) := by
  intro p c b l r h w hl _
  obtain ⟨ok,inf,price⟩ := stored baseOk false p c b l h.1 h.2.1 h.2.2.1 hl
  rw [all_price] at price
  apply build_ok _ _ _ _ _ _ _ price
  rw [addressAll] at ok inf ⊢
  obtain ⟨out,sub,pa,pb,opened⟩ := ready false p c b h
  rw [inf] at sub
  simp only [eigTop,eigBelow,ite_false,Bool.false_eq_true] at out sub
  let q := nth p 4
  let s := nth p 1
  let a := nth p 2
  let Q := nth p 3
  let n := brRoofM (at1 target.out.pr w)
  let u := ePM s n
  let x := pairN q (pairN (bumped c s) (held s u b))
  let L := at1 inferAt.out.pr x
  obtain ⟨_,gj,H,P,N⟩ := surface p c b (plan l) L _ _ out
  rw [neg_cons,← show render (node2M 7 s a) b = at1 FmPR (pairN (node2M 7 s a) b) from rfl,
    render_forall] at N
  unfold universal
  refine Shell.fam_ok (u:=s) (a:=arrM (guard s (slot 0)) (render a (bindScope s b)))
    (by rw [gj]; exact N.here) ?_
  rw [Numeric.plug_arr,Numeric.open_guard _ _ (Numeric.lift_p ..),opened,arrM]
  refine Shell.affirm_ok (by rw [const_at,lit_zero]; exact zero_hit _ _) ?_
  refine Shell.split_ok (by rw [const_at,lit_zero]; exact zero_hit _ _) ?_
  refine Shell.deny_ok (by rw [const_at,lit_one]; exact one_hit _ _ _) ?_
  apply tip_ok ok
  refine ids_ok _ _ p q c b _ u _ _ _ out (((((H.push _).push _).push _).push _).push _)
    (one_hit _ _ _) ?_ ?_
  · rw [sub,(StockModelCutInference.fields ..).1,(seq_lift ..).1,
      (lift_lists p c q (bumped c s) b u s _ pa).1]
    simp only [Fits,five_steps,lit_zero,addSucc,addZero,addZ]
    exact ((((P.push _).push _).push _).push _).push _
  · rw [sub,(StockModelCutInference.fields ..).2,neg_cons,(seq_lift ..).2,
      (lift_lists p c q (bumped c s) b u s _ pb).2.1]
    dsimp only [Fits]
    refine ⟨_,_,rfl,zero_hit _ _,?_⟩
    simp only [five_steps,lit_one,O,addS,addSucc,addZero,addZ]
    exact ((((N.rest.push _).push _).push _).push _).push _

#print axioms row20
end Eigen
end StockSponsor.PRA.Delayed
