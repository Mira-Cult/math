import StockSponsorPRADelayedCoord

/-!
**Search terms** · contiguous signed blocks | concatenated selector lists | prefix push | positional access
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

open StockModelOrderedCat (size size_cons size_zero len_app lookupAfter)
open StockRawAppend (app app_zero app_cons appPR app_exact)
open StockSponsor.Number (selectRows)

def Segment (F k X : M) : Prop :=
  ∀ i : M, i <ₚ size X → k ⊕ₚ i <ₚ size F ∧ valAtM (k ⊕ₚ i) F = valAtM i X

variable {F k X Y a : M}

theorem full (X : M) : Segment X Z X := by
  intro i h; rw [addZero]; exact ⟨h,rfl⟩

theorem Segment.push (h : Segment F k X) (a : M) : Segment (consN a F) (S k) X := by
  intro i hi
  rw [size_cons,addSucc,valAtM_cons_S]
  exact ⟨leSucc (h i hi).1,(h i hi).2⟩

theorem Segment.left (h : Segment F k (app X Y)) : Segment F k X := by
  intro i hi
  have e := h i (by rw [len_app]; exact leTrans hi (leParts _ _))
  rwa [before X Y i hi] at e

theorem Segment.right (h : Segment F k (app X Y)) : Segment F (k ⊕ₚ size X) Y := by
  intro i hi
  have e := h (size X ⊕ₚ i) (by
    rw [len_app]; unfold LTh; rw [← addS]; exact leAddLeft _ hi)
  rw [addAssoc,← lookupAfter X Y i]
  exact e

theorem Segment.here (h : Segment F k (consN a X)) : k <ₚ size F ∧ valAtM k F = a := by
  have e := h Z (by rw [size_cons]; exact leSucc (leZ _))
  rwa [addZ,valAtM_cons_Z] at e

theorem Segment.rest (h : Segment F k (consN a X)) : Segment F (S k) X := by
  intro i hi
  have e := h (S i) (by rw [size_cons]; exact leSucc hi)
  rw [addS,valAtM_cons_S] at e
  rw [addSucc]
  exact e

theorem select_app (r s F : M) : selectRowsM (app r s) F = app (selectRowsM r F) (selectRowsM s F) := by
  let sel : PR 2 := selectRows (.proj 0) (.proj 1)
  let y : PR 2 := one Aperture.Code.first (.proj 1)
  let a : PR 2 := one Aperture.Code.second (.proj 1)
  let l := two sel (two appPR (.proj 0) y) a
  let q := two appPR (two sel (.proj 0) a) (two sel y a)
  have eq (x : M) : at2 l x (pairN s F) = selectRowsM (app x s) F ∧
      at2 q x (pairN s F) = app (selectRowsM x F) (selectRowsM s F) := by
    let v := push x (push (pairN s F) Fin.elim0)
    have v0 : v 0 = x := rfl
    have v1 : v 1 = pairN s F := rfl
    change eval l v = _ ∧ eval q v = _
    simp only [l,q,a,y,oneE,twoE,Equations.proj,v0,v1,fE,gE,fstPair,sndPair,app_exact]
    exact ⟨rfl,rfl⟩
  rw [← (eq r).1,← (eq r).2]
  apply list_induction_eq
  · rw [(eq _).1,(eq _).2,app_zero,selectRowsM_Z,app_zero]
  · intro a x ih
    rw [(eq _).1,(eq _).2] at ih ⊢
    rw [app_cons,selectRowsM_cons,selectRowsM_cons,app_cons,ih]

theorem Routes.join {r s : M} (l : Routes r F X) (q : Routes s F Y) :
    Routes (app r s) F (app X Y) := by
  refine ⟨?_,by rw [select_app,l.2,q.2]⟩
  intro i fit
  rcases leOrLt (size r) i with h|h
  · have e := invSub _ _ h
    rw [← e,lookupAfter]
    apply q.1
    rw [len_app,← e] at fit
    unfold LTh at fit
    rw [← addS,addComm,addComm (size r) (size s)] at fit
    exact add_le_right_cancel fit
  · rw [before _ _ _ h]; exact l.1 i h

theorem Routes.prepend {r i : M} (h : Routes r F X) (fit : i <ₚ size F ∧ valAtM i F = a) :
    Routes (consN i r) F (consN a X) := by
  refine ⟨?_,by rw [selectRowsM_cons,h.2,fit.2]⟩
  intro j hj
  by_cases z : j = Z
  · rw [z,valAtM_cons_Z]; exact fit.1
  · rw [size_cons,← pos z] at hj
    rw [← pos z,valAtM_cons_S]
    exact h.1 _ (lePred hj)

theorem empty_routes (F : M) : Routes Z F Z :=
  ⟨fun i h => False.elim (noSuccZ _ (by rw [size_zero] at h; exact h)),selectRowsM_Z _⟩

#print axioms Routes.join
#print axioms Segment.right
end StockSponsor.PRA.Delayed
