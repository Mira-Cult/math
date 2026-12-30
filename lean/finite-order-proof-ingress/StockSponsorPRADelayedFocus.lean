import StockSponsorPRADelayedInsert

/-!
**Search terms** · exchange route | unfocus position | rotate after common prefix | repeated formulas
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

open StockModelOrderedCat (size size_cons len_app lookupAfter)
open StockRawAppend (app)
open StockSponsor.Static (binary)
open StockModelCutFirstCall (src)
open StockLegacyInitGate (equalEval)
open Aperture.Code (left right)
open StockWordFields (nth)

noncomputable def focus (p i : M) : M :=
  if i = Z then p else if S (Aperture.PRA.P i) ⊖ₚ p = Z then Aperture.PRA.P i else S (Aperture.PRA.P i)

theorem focus_index (s : Bool) (x i : M) :
    let t := at1 (offsetPR s) x
    at2 (binary (indexPR 2 s)) i x =
      if S i ⊖ₚ t = Z then i else t ⊕ₚ focus (at1 slotPR x) (i ⊖ₚ t) := by
  intro t
  let v := push (pairN i x) Fin.elim0
  have a : eval (left src) v = i := by
    unfold left src
    rw [oneE,Equations.proj,fE]; exact fstPair _ _
  have b (p : PR 1) : eval (one p (right src)) v = at1 p x := by
    unfold right src
    rw [oneE,oneE,Equations.proj,gE,show v 0 = pairN i x from rfl,sndPair]
  rw [StockModelEmptyGuardRoster.binary_m]
  change eval (reorder (one (offsetPR s) (right src)) (one slotPR (right src)) (left src)) v = _
  simp only [reorder,skip,equalEval,addE,subE,a,b,constE,
    show (lit 1 : M) = S Z from rfl,subS,subZ,addS,addZ]
  rfl

theorem focus_at (a X Y i : M) (fit : i <ₚ size (consN a (app X Y))) :
    focus (size X) i <ₚ size (app X (consN a Y)) ∧
    valAtM (focus (size X) i) (app X (consN a Y)) = valAtM i (consN a (app X Y)) := by
  rw [size_cons,len_app] at fit
  rw [len_app,size_cons,addS]
  unfold focus
  split
  · rename_i z
    refine ⟨leSucc (leParts _ _),?_⟩
    rw [z,valAtM_cons_Z]
    conv => lhs; arg 1; rw [← addZ (size X)]
    rw [lookupAfter,valAtM_cons_Z]
  · rename_i nz
    rw [pos nz]
    conv => rhs; rhs; arg 1; rw [← pos nz]
    rw [valAtM_cons_S]
    rcases leOrLt (size X) (Aperture.PRA.P i) with h|h
    · rw [ite_eq_right (show i ⊖ₚ size X ≠ Z by
        intro q; exact notLT _ (leTrans (show S (Aperture.PRA.P i) ≤ₚ size X by rw [pos nz]; exact q) h))]
      refine ⟨fit,?_⟩
      conv => lhs; arg 1; rw [← pos nz]
      rw [← invSub _ _ h,← addS,lookupAfter,lookupAfter,valAtM_cons_S]
    · rw [ite_eq_left (show i ⊖ₚ size X = Z by rw [← pos nz]; exact h),before _ _ _ h,before _ _ _ h]
      exact ⟨leTrans h (leTrans (leParts _ _) (leStep _)),rfl⟩

theorem focus_route (s : Bool) (x a T X Y : M)
    (len : at1 widthPR x = size (app T (consN a (app X Y))))
    (off : at1 (offsetPR s) x = size T)
    (atX : at1 slotPR x = size X) :
    Routes (at1 (routePR 2 s) x) (app T (app X (consN a Y))) (app T (consN a (app X Y))) := by
  apply remap_ok _ _ _ _ _ len
  intro i fit
  rw [focus_index,off,atX,len_app]
  rcases leOrLt (size T) i with h|h
  · rw [ite_eq_right (show S i ⊖ₚ size T ≠ Z from fun q => notLT _ (leTrans q h))]
    let j := i ⊖ₚ size T
    have eq : size T ⊕ₚ j = i := invSub _ _ h
    have low : j <ₚ size (consN a (app X Y)) := by
      rcases leOrLt (size (consN a (app X Y))) j with high|ok
      · rw [len_app] at fit
        exact False.elim (notLT i (leTrans fit (by conv => rhs; rw [← eq]
                                                   exact leAddLeft _ high)))
      · exact ok
    have q := focus_at a X Y j low
    constructor
    · unfold LTh; rw [← addS]; exact leAddLeft _ q.1
    · conv => rhs; arg 1; rw [← eq]
      rw [lookupAfter,lookupAfter]
      exact q.2
  · rw [ite_eq_left (show S i ⊖ₚ size T = Z from h),before _ _ _ h,before _ _ _ h]
    exact ⟨leTrans h (leParts _ _),rfl⟩

#print axioms focus_route
end StockSponsor.PRA.Delayed
