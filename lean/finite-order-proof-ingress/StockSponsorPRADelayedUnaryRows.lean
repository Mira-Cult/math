import StockSponsorPRADelayedSurface

/-!
**Search terms** · unary logical assembly | conjunction-left | implication-right | disjunction-right | exact ordered selectors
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


theorem const_at (i : Nat) (w : M) : at1 (constant i) w = lit i := by
  unfold at1; rw [constE]

omit [Model M] in
theorem two_steps : (lit 2 : M) = S (S Z) := rfl
omit [Model M] in
theorem four_steps : (lit 4 : M) = S (S (S (S Z))) := rfl

theorem row10 : Row (M:=M) 10 (unaryEmit 10 (negRS)) := by
  apply unary_row _ _ (by decide) bytes10
  intro p c b q l r R nz tag w x L tr live ok
  rw [tr] at live
  obtain ⟨a,X,Y,out,hx,hy⟩ := invert10 p c L R tag nz live
  have top := tr.trans out
  obtain ⟨_,gj,H,P,N⟩ := surface p c b (plan l) L _ _ top
  rw [neg_cons,← show render (node1M 3 a) b = at1 FmPR (pairN (node1M 3 a) b) from rfl,
    render_neg] at N
  unfold negRS
  refine Shell.affirm_ok (a:=(render a b)) (by rw [gj]; exact N.here) ?_
  apply tip_ok ok
  refine ids_ok _ p q c b _ _ _ _ top (H.push _) ?_ ?_
  · rw [hx,pos_cons]
    dsimp only [Fits]
    refine ⟨_,_,rfl,zero_hit _ _,?_⟩
    simp only [lit_one,O,lit_zero,addSucc,addZero,addZ]
    exact P.push _
  · rw [hy]
    dsimp only [Fits]
    simp only [lit_one,O,addS,addSucc,addZero,addZ]
    exact N.rest.push _

theorem row12 : Row (M:=M) 12 (unaryEmit 12 (impRS)) := by
  apply unary_row _ _ (by decide) bytes12
  intro p c b q l r R nz tag w x L tr live ok
  rw [tr] at live
  obtain ⟨a,d,X,Y,out,hx,hy⟩ := invert12 p c L R tag nz live
  have top := tr.trans out
  obtain ⟨_,gj,H,P,N⟩ := surface p c b (plan l) L _ _ top
  rw [neg_cons,← show render (node2M 4 a d) b = at1 FmPR (pairN (node2M 4 a d) b) from rfl,
    render_imp] at N
  unfold impRS
  refine Shell.affirm_ok (a:=eConjM (render a b) (eNegM (render d b)))
    (by rw [gj]; exact N.here) ?_
  refine Shell.split_ok (a:=(render a b)) (b:=eNegM (render d b))
    (by rw [const_at]; exact zero_hit _ _) ?_
  refine Shell.deny_ok (a:=(render d b)) (by rw [const_at]; exact one_hit _ _ _) ?_
  apply tip_ok ok
  refine ids_ok _ p q c b _ _ _ _ top ((((H.push _).push _).push _).push _) ?_ ?_
  · rw [hx,pos_cons]
    dsimp only [Fits]
    refine ⟨_,_,rfl,one_hit _ _ _,?_⟩
    simp only [four_steps,lit_zero,addSucc,addZero,addZ]
    exact (((P.push _).push _).push _).push _
  · rw [hy,neg_cons]
    dsimp only [Fits]
    refine ⟨_,_,rfl,zero_hit _ _,?_⟩
    simp only [four_steps,lit_one,O,addS,addSucc,addZero,addZ]
    exact (((N.rest.push _).push _).push _).push _

theorem row13 : Row (M:=M) 13 (unaryEmit 13 (andLS 0)) := by
  apply unary_row _ _ (by decide) bytes13
  intro p c b q l r R nz tag w x L tr live ok
  rw [tr] at live
  obtain ⟨a,d,X,Y,out,hx,hy⟩ := invert13 p c L R tag nz live
  have top := tr.trans out
  obtain ⟨gj,_,H,P,N⟩ := surface p c b (plan l) L _ _ top
  rw [pos_cons,← show render (node2M 5 a d) b = at1 FmPR (pairN (node2M 5 a d) b) from rfl,
    render_and] at P
  rw [size_cons,addS] at N
  unfold andLS
  refine Shell.split_ok (a:=(render a b)) (b:=(render d b)) (by rw [gj]; exact P.here) ?_
  apply tip_ok ok
  refine ids_ok _ p q c b _ _ _ _ top ((H.push _).push _) ?_ ?_
  · rw [hx,pos_cons]
    dsimp only [Fits]
    refine ⟨_,_,rfl,zero_hit _ _,?_⟩
    simp only [two_steps,lit_one,O,addS,addSucc,addZero,addZ]
    exact (P.rest.push _).push _
  · rw [hy]
    dsimp only [Fits]
    simp only [two_steps,lit_zero,size_cons,addS,addSucc,addZero,addZ]
    exact (N.push _).push _

theorem row14 : Row (M:=M) 14 (unaryEmit 14 (andLS 1)) := by
  apply unary_row _ _ (by decide) bytes14
  intro p c b q l r R nz tag w x L tr live ok
  rw [tr] at live
  obtain ⟨a,d,X,Y,out,hx,hy⟩ := invert14 p c L R tag nz live
  have top := tr.trans out
  obtain ⟨gj,_,H,P,N⟩ := surface p c b (plan l) L _ _ top
  rw [pos_cons,← show render (node2M 5 a d) b = at1 FmPR (pairN (node2M 5 a d) b) from rfl,
    render_and] at P
  rw [size_cons,addS] at N
  unfold andLS
  refine Shell.split_ok (a:=(render a b)) (b:=(render d b)) (by rw [gj]; exact P.here) ?_
  apply tip_ok ok
  refine ids_ok _ p q c b _ _ _ _ top ((H.push _).push _) ?_ ?_
  · rw [hx,pos_cons]
    dsimp only [Fits]
    refine ⟨_,_,rfl,one_hit _ _ _,?_⟩
    simp only [two_steps,lit_one,O,addS,addSucc,addZero,addZ]
    exact (P.rest.push _).push _
  · rw [hy]
    dsimp only [Fits]
    simp only [two_steps,lit_zero,size_cons,addS,addSucc,addZero,addZ]
    exact (N.push _).push _

theorem row17 : Row (M:=M) 17 (unaryEmit 17 (orRS 0)) := by
  apply unary_row _ _ (by decide) bytes17
  intro p c b q l r R nz tag w x L tr live ok
  rw [tr] at live
  obtain ⟨a,d,X,Y,out,hx,hy⟩ := invert17 p c L R tag nz live
  have top := tr.trans out
  obtain ⟨_,gj,H,P,N⟩ := surface p c b (plan l) L _ _ top
  rw [neg_cons,← show render (node2M 6 a d) b = at1 FmPR (pairN (node2M 6 a d) b) from rfl,
    render_or] at N
  unfold orRS
  refine Shell.affirm_ok (a:=eConjM (eNegM (render a b)) (eNegM (render d b)))
    (by rw [gj]; exact N.here) ?_
  refine Shell.split_ok (a:=(eNegM (render a b))) (b:=eNegM (render d b))
    (by rw [const_at]; exact zero_hit _ _) ?_
  refine Shell.deny_ok (a:=(render a b)) (by rw [const_at]; exact zero_hit _ _) ?_
  apply tip_ok ok
  refine ids_ok _ p q c b _ _ _ _ top ((((H.push _).push _).push _).push _) ?_ ?_
  · rw [hx]
    dsimp only [Fits]
    simp only [four_steps,lit_zero,addSucc,addZero,addZ]
    exact (((P.push _).push _).push _).push _
  · rw [hy,neg_cons]
    dsimp only [Fits]
    refine ⟨_,_,rfl,zero_hit _ _,?_⟩
    simp only [four_steps,lit_one,O,addS,addSucc,addZero,addZ]
    exact (((N.rest.push _).push _).push _).push _

theorem row18 : Row (M:=M) 18 (unaryEmit 18 (orRS 1)) := by
  apply unary_row _ _ (by decide) bytes18
  intro p c b q l r R nz tag w x L tr live ok
  rw [tr] at live
  obtain ⟨a,d,X,Y,out,hx,hy⟩ := invert18 p c L R tag nz live
  have top := tr.trans out
  obtain ⟨_,gj,H,P,N⟩ := surface p c b (plan l) L _ _ top
  rw [neg_cons,← show render (node2M 6 a d) b = at1 FmPR (pairN (node2M 6 a d) b) from rfl,
    render_or] at N
  unfold orRS
  refine Shell.affirm_ok (a:=eConjM (eNegM (render a b)) (eNegM (render d b)))
    (by rw [gj]; exact N.here) ?_
  refine Shell.split_ok (a:=(eNegM (render a b))) (b:=eNegM (render d b))
    (by rw [const_at]; exact zero_hit _ _) ?_
  refine Shell.deny_ok (a:=(render d b)) (by rw [const_at]; exact one_hit _ _ _) ?_
  apply tip_ok ok
  refine ids_ok _ p q c b _ _ _ _ top ((((H.push _).push _).push _).push _) ?_ ?_
  · rw [hx]
    dsimp only [Fits]
    simp only [four_steps,lit_zero,addSucc,addZero,addZ]
    exact (((P.push _).push _).push _).push _
  · rw [hy,neg_cons]
    dsimp only [Fits]
    refine ⟨_,_,rfl,zero_hit _ _,?_⟩
    simp only [four_steps,lit_one,O,addS,addSucc,addZero,addZ]
    exact (((N.rest.push _).push _).push _).push _

#print axioms row10
#print axioms row12
#print axioms row13
#print axioms row14
#print axioms row17
#print axioms row18
end StockSponsor.PRA.Delayed
