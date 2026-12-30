import StockSponsorPRADelayedStructural

/-!
**Search terms** · weakening | contraction | ordered deletion and duplication | numerical remap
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

open StockModelOrderedCat (size size_zero size_cons len_app lookupAfter len_map)
open StockRawAppend (app)
open StockSponsor.Static (binary)
open StockModelCutFirstCall (src)
open StockIndexedUnifiedPRRawPaintRows (mapVec)
open StockLegacyInitGate (equalEval)
open Aperture.Code (add sub eqIf constant left right)

theorem remap_ok (f n : PR 1) (x F D : M) (h : at1 n x = size D)
    (action : ∀ i : M, i <ₚ size D →
      at2 (binary f) i x <ₚ size F ∧ valAtM (at2 (binary f) i x) F = valAtM i D) :
    Routes (at1 (remap f n) x) F D := by
  have eq : at1 (remap f n) x = at2 (mapVec (binary f)) (indices (size D)) x := by
    unfold remap src at1
    rw [twoE,twoE,oneE,constE,Equations.proj]
    change at2 (mapVec (binary f)) (indices (at1 n x)) x = _
    rw [h]
  rw [eq]
  let is := at2 (mapVec (binary f)) (indices (size D)) x
  have len : size is = size D := (len_map ..).trans (indices_size _)
  have both (i : M) (fit : i <ₚ size is) :
      valAtM i is <ₚ size F ∧ valAtM (valAtM i is) F = valAtM i D := by
    rw [len] at fit
    have low : i <ₚ size (indices (size D)) := by rw [indices_size]; exact fit
    have e : valAtM i is = at2 (binary f) i x :=
      (Anchored.mapAt_lookup _ _ low).trans (by rw [indices_at i _ fit])
    rw [e]; exact action i fit
  exact ⟨fun i h => (both i h).1,select_eq _ _ _ len (fun i h => (both i h).2)⟩

theorem index_eq (side : Bool) (x i : M) :
    let n := at1 (offsetPR side) x
    at2 (binary (indexPR 0 side)) i x = (if S i ⊖ₚ n = Z then i else S i) ∧
    at2 (binary (indexPR 1 side)) i x = (if i ⊖ₚ n = Z then i else Aperture.PRA.P i) := by
  intro n
  let v := push (pairN i x) Fin.elim0
  have t : v 0 = pairN i x := rfl
  have a : eval (left src) v = i := by
    unfold left src
    rw [oneE,Equations.proj,t,fE,fstPair]
  have b : eval (one (offsetPR side) (right src)) v = n := by
    unfold right src
    rw [oneE,oneE,Equations.proj,t,gE,sndPair]
  rw [StockModelEmptyGuardRoster.binary_m,StockModelEmptyGuardRoster.binary_m]
  change eval (skip (one (offsetPR side) (right src)) (left src)) v = _ ∧ eval (double (one (offsetPR side) (right src)) (left src)) v = _
  unfold skip double
  rw [equalEval,equalEval,subE,subE,subE,addE,a,b,constE,constE,show i ⊕ₚ lit 1 = S i by
    change i ⊕ₚ S Z = _; rw [addS,addZ],show i ⊖ₚ lit 1 = Aperture.PRA.P i by
    change i ⊖ₚ S Z = _; rw [subS,subZ]]
  exact ⟨rfl,rfl⟩

theorem weak_route (s : Bool) (x a X Y : M)
    (len : at1 widthPR x = size (app X Y)) (off : at1 (offsetPR s) x = size X) :
    Routes (at1 (routePR 0 s) x) (app X (consN a Y)) (app X Y) := by
  apply remap_ok _ _ _ _ _ len
  intro i fit
  rw [(index_eq s x i).1,off,len_app,size_cons,addS]
  rw [len_app] at fit
  rcases leOrLt (size X) i with h|h
  · rw [ite_eq_right (show S i ⊖ₚ size X ≠ Z from fun q => notLT _ (leTrans q h))]
    refine ⟨leSucc fit,?_⟩
    have e := invSub _ _ h
    rw [← e,← addS,lookupAfter,lookupAfter,valAtM_cons_S]
  · rw [ite_eq_left (show S i ⊖ₚ size X = Z from h),before _ _ _ h,before _ _ _ h]
    exact ⟨leTrans fit (leStep _),rfl⟩

theorem ctr_route (s : Bool) (x a X Y : M)
    (len : at1 widthPR x = size (app X (consN a (consN a Y))))
    (off : at1 (offsetPR s) x = size X) :
    Routes (at1 (routePR 1 s) x) (app X (consN a Y)) (app X (consN a (consN a Y))) := by
  apply remap_ok _ _ _ _ _ len
  intro i fit
  rw [(index_eq s x i).2,off,len_app,size_cons,addS]
  rw [len_app,size_cons,size_cons,addS,addS] at fit
  rcases leOrLt i (size X) with h|h
  · rw [ite_eq_left (show i ⊖ₚ size X = Z from h)]
    refine ⟨leSucc (leTrans h (leParts _ _)),?_⟩
    rcases leOrLt (size X) i with q|q
    · have e := invSub _ _ h
      rw [show size X ⊖ₚ i = Z from q,addZ] at e
      rw [e]
      conv => lhs; arg 1; rw [← addZ (size X)]
      conv => rhs; arg 1; rw [← addZ (size X)]
      rw [lookupAfter,lookupAfter,valAtM_cons_Z,valAtM_cons_Z]
    · rw [before _ _ _ q,before _ _ _ q]
  · rw [ite_eq_right (show i ⊖ₚ size X ≠ Z from fun q => notLT _ (leTrans h q))]
    have e := invSub _ _ h
    rw [addSucc,← addS] at e
    conv at fit => lhs; rw [← e,addS]
    rw [← e,addS,predS]
    refine ⟨lePred fit,?_⟩
    rw [← addS,lookupAfter,lookupAfter,valAtM_cons_S]

#print axioms weak_route
#print axioms ctr_route
end StockSponsor.PRA.Delayed
