import StockSponsorPRADelayedReplace

/-!
**Search terms** · binary propositional assembly | signed branch routes | conjunction right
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




open StockD4SourceRoofFactor (pos_list neg_list)
open StockModelCutRootRoutes (suc)
open Aperture.Code (sub)
omit [Model M] in
theorem three_steps : (lit 3 : M) = S (S (S Z)) := rfl

theorem row11 : Row (M:=M) 11 (binaryEmit impLS) := by
  apply binary_row _ _ (by decide) bytes11
  intro p c b q t l r nz tag w x y R L tr live hl hr
  rw [tr] at live
  obtain ⟨a,d,X,Y,out,hx,hy,rx,ry⟩ := invert11 p c L R tag nz live
  have top := tr.trans out
  obtain ⟨gj,_,H,P,N⟩ := surface p c b (pairN R (plan r)) (pairN L (plan l)) _ _ top
  rw [pos_cons,← show render (node2M 4 a d) b = at1 FmPR (pairN (node2M 4 a d) b) from rfl,
    render_imp] at P
  rw [size_cons,addS] at N
  unfold impLS
  refine Shell.deny_ok (a:=eConjM (render a b) (eNegM (render d b))) (by unfold duo; rw [gj]; exact P.here) ?_
  refine Shell.offer_ok (a:=(render a b)) (b:=eNegM (render d b))
    (by rw [const_at]; exact zero_hit _ _) ?_ ?_
  · refine Shell.leaf (side:=false) hl.1 (pick_price _ _ _ _ _ _) ?_
    refine duo_ok _ false p q c b _ _ (plan l) _ _ _ top rfl ((H.push _).push _) ?_ ?_
    · rw [hx]
      dsimp only [Fits]
      simp only [two_steps,lit_one,O,addS,addSucc,addZero,addZ]
      exact (P.rest.push _).push _
    · rw [hy,neg_cons]
      dsimp only [Fits]
      refine ⟨_,_,rfl,zero_hit _ _,?_⟩
      simp only [two_steps,lit_zero,addZ,addSucc,addZero,size_cons,addS]
      exact (N.push _).push _
  · refine Shell.affirm_ok (a:=(render d b)) (by rw [const_at]; exact zero_hit _ _) ?_
    refine Shell.leaf (side:=true) hr.1 (pick_price _ _ _ _ _ _) ?_
    refine duo_ok _ true p t c b _ _ (plan r) _ _ _ top rfl (((H.push _).push _).push _) ?_ ?_
    · rw [rx,pos_cons]
      dsimp only [Fits]
      refine ⟨_,_,rfl,zero_hit _ _,?_⟩
      simp only [three_steps,lit_one,O,addS,addSucc,addZero,addZ]
      exact ((P.rest.push _).push _).push _
    · rw [ry]
      dsimp only [Fits]
      simp only [three_steps,lit_zero,addZ,addSucc,addZero,size_cons,addS]
      exact ((N.push _).push _).push _

theorem row16 : Row (M:=M) 16 (binaryEmit orLS) := by
  apply binary_row _ _ (by decide) bytes16
  intro p c b q t l r nz tag w x y R L tr live hl hr
  rw [tr] at live
  obtain ⟨a,d,X,Y,out,hx,hy,rx,ry⟩ := invert16 p c L R tag nz live
  have top := tr.trans out
  obtain ⟨gj,_,H,P,N⟩ := surface p c b (pairN R (plan r)) (pairN L (plan l)) _ _ top
  rw [pos_cons,← show render (node2M 6 a d) b = at1 FmPR (pairN (node2M 6 a d) b) from rfl,
    render_or] at P
  rw [size_cons,addS] at N
  unfold orLS
  refine Shell.deny_ok (a:=eConjM (eNegM (render a b)) (eNegM (render d b))) (by unfold duo; rw [gj]; exact P.here) ?_
  refine Shell.offer_ok (a:=(eNegM (render a b))) (b:=eNegM (render d b))
    (by rw [const_at]; exact zero_hit _ _) ?_ ?_
  · refine Shell.affirm_ok (a:=(render a b)) (by rw [const_at]; exact zero_hit _ _) ?_
    refine Shell.leaf (side:=false) hl.1 (pick_price _ _ _ _ _ _) ?_
    refine duo_ok _ false p q c b _ _ (plan l) _ _ _ top rfl (((H.push _).push _).push _) ?_ ?_
    · rw [hx,pos_cons]
      dsimp only [Fits]
      refine ⟨_,_,rfl,zero_hit _ _,?_⟩
      simp only [three_steps,lit_one,O,addS,addSucc,addZero,addZ]
      exact ((P.rest.push _).push _).push _
    · rw [hy]
      dsimp only [Fits]
      simp only [three_steps,lit_zero,addZ,addSucc,addZero,size_cons,addS]
      exact ((N.push _).push _).push _
  · refine Shell.affirm_ok (a:=(render d b)) (by rw [const_at]; exact zero_hit _ _) ?_
    refine Shell.leaf (side:=true) hr.1 (pick_price _ _ _ _ _ _) ?_
    refine duo_ok _ true p t c b _ _ (plan r) _ _ _ top rfl (((H.push _).push _).push _) ?_ ?_
    · rw [rx,pos_cons]
      dsimp only [Fits]
      refine ⟨_,_,rfl,zero_hit _ _,?_⟩
      simp only [three_steps,lit_one,O,addS,addSucc,addZero,addZ]
      exact ((P.rest.push _).push _).push _
    · rw [ry]
      dsimp only [Fits]
      simp only [three_steps,lit_zero,addZ,addSucc,addZero,size_cons,addS]
      exact ((N.push _).push _).push _

theorem row15 : Row (M:=M) 15 (binaryEmit andRS) := by
  apply binary_row _ _ (by decide) bytes15
  intro p c b q t l r nz tag w x y R L tr live hl hr
  rw [tr] at live
  obtain ⟨a,d,X,Y,out,hx,hy,rx,ry⟩ := invert15 p c L R tag nz live
  have top := tr.trans out
  obtain ⟨_,gj,H,P,N⟩ := surface p c b (pairN R (plan r)) (pairN L (plan l)) _ _ top
  rw [neg_cons,← show render (node2M 5 a d) b = at1 FmPR (pairN (node2M 5 a d) b) from rfl,
    render_and] at N
  unfold andRS
  refine Shell.offer_ok (a:=(render a b)) (b:=(render d b)) (by unfold duo; rw [gj]; exact N.here) ?_ ?_
  all_goals
    have off : at1 atR (duo w L R l r) = size (app (at1 rootG w) (posList X w)) := by
      rw [len_app,(sizes X Y w).1]; exact gj
    have delta : at1 (sub suc (constant 1)) (duo w L R l r) = size (negList Y w) := by
      have len : at1 suc (duo w L R l r) = size (consN (node2M 5 a d) Y) :=
        (StockD4CutDimensions.exact _ _ p c b _ _ top).2.2
      rw [(sizes X Y w).2]
      change eval _ _ = _
      rw [subE,constE]
      change at1 suc (duo w L R l r) ⊖ₚ lit 1 = _
      rw [len,size_cons,lit_one,O,subSS,subZ]
  · refine Shell.leaf (side:=false) hl.1 (pick_price _ _ _ _ _ _) ?_
    rw [projected x (nth L 0) (nth L 1) rfl rfl,hx,hy,parts w _ _ top]
    unfold x w
    rw [guard_congr q p c b,pos_list _ q p c c b,neg_list _ q p c c b,neg_cons,neg_cons]
    exact replacement _ _ _ _ _ _ _ off delta
  · refine Shell.leaf (side:=true) hr.1 (pick_price _ _ _ _ _ _) ?_
    rw [projected y (nth R 0) (nth R 1) rfl rfl,rx,ry,parts w _ _ top]
    unfold y w
    rw [guard_congr t p c b,pos_list _ t p c c b,neg_list _ t p c c b,neg_cons,neg_cons]
    exact replacement _ _ _ _ _ _ _ off delta

#print axioms row11
#print axioms row15
#print axioms row16
end StockSponsor.PRA.Delayed
