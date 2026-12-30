import StockSponsorPRADelayedGuards
import StockD4CutAssemble

/-!
**Search terms** · inference inversion | nonstandard source cut | guarded signed premise geometry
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

open StockModelCutSource (cutWord cut_fields)
open StockModelSourceGrammar (Parsed)
open StockModelCutInference (row seqM)
open StockD4SourceHeight (readiness_original)
open StockWordFields (nth)
open StockD4SourceRoofFactor (posList negList pos_cons neg_cons pos_list neg_list parts sizes)
open StockD4OldRootSigned (aPR sPR roof_bytes rootG FmPR)
open StockModelOrderedCat (size len_app cat_is_app app_assoc)
open StockRawAppend (app app_cons)
open StockModelCutBillShape (lroute rroute)
open StockModelCutRootRoutes (guards ant suc left_bytes right_bytes)
open StockD4CutAssemble (pivotPR pivot)

theorem cut_fields_live (t A l r : M) (live : row t A l r ≠ Z) :
    ∃ X Y, row t A l r = seqM X Y ∧ nth l 0 = X ∧ nth l 1 = consN A Y ∧
      nth r 0 = consN A X ∧ nth r 1 = Y := by
  have e := StockModelCutInference.model t A l r
  dsimp only at e
  rw [e] at live
  split at live <;> try contradiction
  rename_i bit
  have nz (x y : M) (h : Aperture.PRA.cond x Z y ≠ Z) : x ≠ Z := by
    intro h0; rw [h0,condZ] at h; exact h rfl
  have ll := nz _ _ live
  rw [condNZ ll] at live
  have rr := nz _ _ live
  rw [condNZ rr] at live
  have dl := nz _ _ live
  rw [condNZ dl] at live
  have hr := nz _ _ live
  rw [condNZ hr] at live
  split at live <;> try contradiction
  split at live <;> try contradiction
  split at live <;> try contradiction
  split at live <;> try contradiction
  rename_i da ha gx dy
  refine ⟨tail (nth r 0),tail (nth l 1),?_,gx,?_,?_,dy.symm⟩
  · rw [e,ite_eq_left bit,condNZ ll,condNZ rr,condNZ dl,condNZ hr,ite_eq_left da,ite_eq_left ha,
      ite_eq_left gx,ite_eq_left dy]
  · rw [← da]; exact (cons_eta _ dl).symm
  · rw [← ha]; exact (cons_eta _ hr).symm

theorem cut_infer (A L R c b : M) (parse : Parsed .proof (cutWord A L R))
    (live : at1 inferAt.out.pr (pairN (cutWord A L R) (pairN c b)) ≠ Z) :
    let w := pairN (cutWord A L R) (pairN c b)
    let l := at1 inferAt.out.pr (pairN L (pairN c b))
    let r := at1 inferAt.out.pr (pairN R (pairN c b))
    ∃ X Y, at1 inferAt.out.pr w = seqM X Y ∧ nth l 0 = X ∧ nth l 1 = consN A Y ∧
      nth r 0 = consN A X ∧ nth r 1 = Y := by
  intro w l r
  have fields := cut_fields _ _ _ parse
  have reroot := StockD4CutReroot.value A L R c parse (readiness_original _ _ parse)
    (readiness_original _ _ fields.2.1) (readiness_original _ _ fields.2.2.1)
  have eq := StockD4RootCutGeometry.inferred_row A L R c parse
  dsimp only at eq reroot
  rw [← reroot.1,← reroot.2] at eq
  unfold StockD4LeafInfer.roh at eq
  unfold w l r
  simp only [StockModelCutRootSequent.infer_model] at live ⊢
  rw [eq] at live ⊢
  exact cut_fields_live _ _ _ _ live

theorem projected (w X Y : M) (hx : nth (at1 inferAt.out.pr w) 0 = X)
    (hy : nth (at1 inferAt.out.pr w) 1 = Y) :
    at1 target.out.pr w = app (app (at1 rootG w) (posList X w)) (negList Y w) := by
  have a : at1 aPR w = X := by
    change eval (field inferAt.out.pr 0) (push w Fin.elim0) = _
    rw [StockWordFields.field_model]; exact hx
  have s : at1 sPR w = Y := by
    change eval (field inferAt.out.pr 1) (push w Fin.elim0) = _
    rw [StockWordFields.field_model]; exact hy
  rw [roof_bytes,a,s,cat_is_app,cat_is_app]
  rfl


theorem cut_routes (A L R c b u v : M) (parse : Parsed .proof (cutWord A L R))
    (live : at1 inferAt.out.pr (pairN (cutWord A L R) (pairN c b)) ≠ Z) :
    let w := pairN (cutWord A L R) (pairN c b)
    let rr := pairN (pairN u v) w
    let D := at1 target.out.pr w
    let a := at1 pivotPR w
    Routes (at1 lroute rr) (consN (sNegM a) D) (at1 target.out.pr (pairN L (pairN c b))) ∧
    Routes (at1 rroute rr) (consN (sPosM a) D) (at1 target.out.pr (pairN R (pairN c b))) := by
  intro w rr D a
  let p := cutWord A L R
  obtain ⟨X,Y,h,lx,ly,rx,ry⟩ := cut_infer A L R c b parse live
  obtain ⟨g,s,t⟩ := StockD4CutDimensions.exact u v p c b X Y h
  have top : D = app (app (at1 rootG w) (posList X w)) (negList Y w) := parts w X Y h
  have pa : a = at1 FmPR (pairN A b) := by
    unfold a w
    rw [pivot]
    have e : nth (cutWord A L R) 1 = A := by
      simp [cutWord,StockModelSourceGrammar.vec,nth,StockWordFields.tailN,tailCons,headCons]
    rw [e]
  have sx : size (posList X w) = size X := (sizes X Y w).1
  have sy : size (negList Y w) = size Y := (sizes X Y w).2
  have plus (m n : PR 1) : at1 (Aperture.Code.add m n) rr = at1 m rr ⊕ₚ at1 n rr := by
    unfold at1; rw [addE]
  rw [top,pa,projected _ _ _ lx ly,projected _ _ _ rx ry,neg_cons,pos_cons,
    guard_congr L p c b,guard_congr R p c b,pos_list X L p c c b,pos_list X R p c c b,
    neg_list Y L p c c b,neg_list Y R p c c b,left_bytes,right_bytes]
  constructor
  · apply rotation
    · rw [plus,len_app,sx]; exact congr (congrArg (fun i => (i ⊕ₚ ·)) g) s
    · exact t.trans sy.symm
  · rw [app_assoc,app_assoc,app_cons]
    apply rotation
    · exact g
    · rw [plus,len_app,sx,sy]; exact congr (congrArg (fun i => (i ⊕ₚ ·)) s) t

#print axioms cut_routes
#print axioms cut_infer
end StockSponsor.PRA.Delayed
