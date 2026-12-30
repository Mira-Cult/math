import StockSponsorPRADelayedBinaryInfer

/-!
**Search terms** · right conjunction | replace principal position | preserve siblings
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
open StockModelCutRootRoutes (args)
open StockModelCutFirstCall (src)
open StockIndexedUnifiedPRRawPaintRows (mapVec)
open Aperture.Code (add sub eqIf constant)

private theorem branch {k : Nat} (x y u v : PR k) (a : Fin k → M) :
    eval (eqIf x y u v) a =
      if eval x a = eval y a then eval u a else eval v a := by
  by_cases h : eval x a = eval y a
  · rw [eqIfSame _ _ _ _ _ h,ite_eq_left h]
  · rw [eqIfDiff _ _ _ _ _ h,ite_eq_right h]

theorem replace_at (p : PR 1) (i x : M) :
    at2 (StockSponsor.Static.binary (replaceAt p)) i x =
      if i = at1 p x then Z else S i := by
  rw [show at2 (StockSponsor.Static.binary (replaceAt p)) i x = at1 (replaceAt p) (pairN i x) by
    unfold at2 StockSponsor.Static.binary
    rw [oneE,pairE,Equations.proj,Equations.proj]
    rfl]
  let v := push (pairN i x) Fin.elim0
  have t : v 0 = pairN i x := rfl
  have a : eval (Aperture.Code.left src) v = i := by
    unfold Aperture.Code.left src
    rw [oneE,Equations.proj,t,fE,fstPair]
  have b : eval (one p (Aperture.Code.right src)) v = at1 p x := by
    unfold Aperture.Code.right src
    rw [oneE,oneE,Equations.proj,t,gE,sndPair]
  change eval (replaceAt p) v = _
  unfold replaceAt
  rw [branch,addE,a,b,constE,constE,show i ⊕ₚ lit 1 = S i by
    change i ⊕ₚ S Z = _; rw [addS,addZ]]
  rfl

theorem replacement (p d : PR 1) (x a b X Y : M) (hp : at1 p x = size X)
    (hd : at1 d x = size Y) :
    Routes (at1 (replaceRoute p d) x) (consN a (app X (consN b Y))) (app X (consN a Y)) := by
  let n := S (size X) ⊕ₚ size Y
  have eq : at1 (replaceRoute p d) x = at2 (mapVec (StockSponsor.Static.binary (replaceAt p))) (indices n) x := by
    let v := push x Fin.elim0
    have v0 : v 0 = x := rfl
    have pe : eval p v = size X := hp
    have de : eval d v = size Y := hd
    change eval (replaceRoute p d) v = _
    unfold replaceRoute src
    simp only [twoE,oneE,addE,constE,Equations.proj,v0,pe,de]
    rw [show size X ⊕ₚ lit 1 = S (size X) by
      change _ ⊕ₚ S Z = _; rw [addS,addZ]]
    rfl
  rw [eq]
  let is := at2 (mapVec (StockSponsor.Static.binary (replaceAt p))) (indices n) x
  have len : size is = n := (len_map ..).trans (indices_size _)
  have both (i : M) (fit : i <ₚ size is) :
      valAtM i is <ₚ size (consN a (app X (consN b Y))) ∧
      valAtM (valAtM i is) (consN a (app X (consN b Y))) = valAtM i (app X (consN a Y)) := by
    rw [len] at fit
    have low : i <ₚ size (indices n) := by rw [indices_size]; exact fit
    have at_i : valAtM i is = at2 (StockSponsor.Static.binary (replaceAt p)) i x :=
      (Anchored.mapAt_lookup _ _ low).trans (by rw [indices_at i n fit])
    rw [at_i,replace_at,hp,size_cons,len_app,size_cons,addS]
    by_cases e : i = size X
    · rw [ite_eq_left e,e,valAtM_cons_Z]
      conv => rhs; rhs; arg 1; rw [← addZ (size X)]
      rw [lookupAfter,valAtM_cons_Z]
      exact ⟨leSucc (leZ _),rfl⟩
    rw [ite_eq_right e,valAtM_cons_S]
    constructor
    · unfold n at fit; rw [addSucc] at fit; exact leSucc fit
    rcases leOrLt (size X) i with h|h
    · have diff : i ⊖ₚ size X ≠ Z := by
        intro z
        have q := invSub _ _ h
        rw [z,addZ] at q
        exact e q.symm
      have repr := invSub _ _ h
      rw [← pos diff] at repr
      rw [← repr,lookupAfter,lookupAfter,valAtM_cons_S,valAtM_cons_S]
    · rw [before X _ i h,before X _ i h]
  exact ⟨fun i h => (both i h).1,select_eq _ _ _ (by
    rw [len,len_app,size_cons,addS]; exact addSucc _ _) (fun i h => (both i h).2)⟩

#print axioms replacement
end StockSponsor.PRA.Delayed
