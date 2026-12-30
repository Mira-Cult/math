import StockSponsorPRADelayedOpenIndex

/-!
**Search terms** · freshAt | openIndex | positional guard transport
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

namespace Roster
open Static (Rep)

open StockIndexedUnifiedPRRawPaintRows (mapVec)
open StockModelOrderedCat (size len_map)
open StockRawAppend (app app_cons app_zero)
open Numeric (mergeList merge_eval)
open Static (binary)
variable {X : Type} {u : X → Nat} {c : X → Z3Source.Ctx}

open Static.Occurrence (inputWord)
open StockLogicalInput23 (GuardKey)
open StockD4OldRootSigned (rootG c_eval s_eval)
open Numeric (guard readName held)

variable {v w : X → Nat} {s : X → Z3Source.SortTy}

theorem routed (p c b D n s i a t j : M)
    (old : Segment D n (at1 rootG (pairN p (pairN c b))))
    (fresh : i <ₚ size D ∧ valAtM i D = sPosM (guard s a))
    (fit : Visible (bumped c s) t j) :
    let k := route (roster (pairN p (pairN c b))) n s i (pairN t j)
    k <ₚ size D ∧ valAtM k D = sPosM (guard t (readName (held s a b) t j)) := by
  intro k
  unfold k route held
  rw [fstPair,sndPair]
  by_cases e : t = s
  · subst t
    rw [ite_eq_left rfl]
    by_cases h : j = Z
    · subst j
      rw [ite_eq_left rfl,Numeric.read_head]
      exact fresh
    obtain ⟨l,rfl⟩ : ∃ l, j = S l := ⟨_,(pos h).symm⟩
    rw [ite_eq_right h,predS,Numeric.read_tail]
    obtain ⟨f,val⟩ := guard_hit p c b s l (older c s l fit)
    have r := old _ f
    exact ⟨r.1,r.2.trans val⟩
  rw [ite_eq_right e,Numeric.read_skip _ _ _ _ _ (Ne.symm e)]
  obtain ⟨f,val⟩ := guard_hit p c b t j (inherited c s t j fit (Ne.symm e))
  have r := old _ f
  exact ⟨r.1,r.2.trans val⟩

theorem freshRoutes (z : Rep u c) (n : Rep u v) (t : Rep u s) (i : Rep u w)
    (x p q b D a : M)
    (old : Segment D (at1 n.out.pr x) (at1 rootG (pairN p (pairN (at1 z.out.pr x) b))))
    (fresh : at1 i.out.pr x <ₚ size D ∧
      valAtM (at1 i.out.pr x) D = sPosM (guard (at1 t.out.pr x) a)) :
    Routes (at1 (z.Paths_freshAt n t i).out.pr x) D
      (at1 rootG (pairN q (pairN (bumped (at1 z.out.pr x) (at1 t.out.pr x))
        (held (at1 t.out.pr x) a b)))) := by
  let C := at1 z.out.pr x
  let T := at1 t.out.pr x
  let y := pairN q (pairN (bumped C T) (held T a b))
  let K := roster y
  have key : at1 (z.Ctx_push t).StockLogicalInput23_guardKeys.out.pr x = K :=
    StockD4GuardWidth.keys_congr _ inputWord.second.first x y (by rw [bump_eval,c_eval])
  let f := Static.binary ((z.param GuardKey).Paths_openIndex (n.param _) (t.param _)
    (i.param _) (Rep.item u)).out.pr
  rw [Rep.Paths_freshAt,tabulate_eval,key]
  let r := at2 (mapVec f) K x
  have len : size r = size K := len_map ..
  obtain ⟨height,atKey⟩ := guardAt q (bumped C T) (held T a b)
  have both (j : M) (hj : j <ₚ size r) :
      valAtM j r <ₚ size D ∧ valAtM (valAtM j r) D = valAtM j (at1 rootG y) := by
    rw [len] at hj
    have e : valAtM j r = at2 f (valAtM j K) x := Anchored.mapAt_lookup _ _ hj
    have base : at1 (z.param GuardKey).StockLogicalInput23_guardKeys.out.pr
        (pairN (valAtM j K) x) = roster (pairN p (pairN C b)) :=
      StockD4GuardWidth.keys_congr (z.param GuardKey) inputWord.second.first _ _ (by rw [param_rep,c_eval])
    rw [e,binary_M,open_index,base,param_rep,param_rep,param_rep,item_rep,atKey j hj]
    have h := routed p C b D _ T _ a _ _ old fresh (guard_old q _ _ j hj)
    dsimp only at h
    rw [StockPairRaw.pair_eta] at h
    exact h
  exact ⟨fun j h => (both j h).1,select_eq _ _ _ (len.trans height.symm) (fun j h => (both j h).2)⟩

#print axioms routed
#print axioms freshRoutes
end Roster
end StockSponsor.PRA.Delayed
