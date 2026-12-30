import StockSponsorPRADelayedSegments

/-!
**Search terms** · guard prefix route | key lookup | contiguous stretch | formula slots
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

open StockSponsor.Static (Rep Pack binary)
open StockSponsor.Static.Occurrence (inputWord)
open StockLogicalInput23 (GuardKey)
open StockModelOrderedCat (size len_map)
open StockIndexedUnifiedPRRawPaintRows (mapVec)
open StockD4OldRootSigned (rootG c_eval)
open StockD4CutDimensions (gCtx)
open StockModelCutRootRoutes (guards ant suc)

variable {U A : Type} {u : U → Nat} {i n t : U → Nat}

theorem plus_rep (p : Rep u i) (q : Rep u n) (x : M) :
    at1 (p.sum q).out.pr x = at1 p.out.pr x ⊕ₚ at1 q.out.pr x := Calc_plus_M p.out q.out x

theorem diff_rep (p : Rep u i) (q : Rep u n) (x : M) :
    at1 (p.diff q).out.pr x = at1 p.out.pr x ⊖ₚ at1 q.out.pr x := Calc_minus_M p.out q.out x

theorem param_rep [Pack A] {B : Type} [Pack B] {f : U → B} (p : Rep u f) (a x : M) :
    at1 (p.param A).out.pr (pairN a x) = at1 p.out.pr x := by
  unfold Rep.param; rw [Rep_via_M,Calc_snd_M,Calc_input_M,sndPair]

theorem item_rep [Pack A] (u : U → Nat) (a x : M) :
    at1 (Rep.item (A:=A) u).out.pr (pairN a x) = a := by
  unfold Rep.item; rw [Calc_fst_M,Calc_input_M,fstPair]

theorem range_rep (p : Rep u i) (x : M) :
    at1 p.List_range.out.pr x = indices (at1 p.out.pr x) := by
  unfold Rep.List_range
  rw [Rep_change_M,Rep_List_reverse_M,Calc_map_M]
  rfl

theorem stretch (p : Rep u n) (q : Rep u i) (l : Rep u t) (w F D : M)
    (len : at1 l.out.pr w = size D)
    (slice : Segment F (at1 p.out.pr w ⊕ₚ at1 q.out.pr w) D) :
    Routes (at1 (p.Paths_stretch q l).out.pr w) F D := by
  rw [Rep.Paths_stretch,tabulate_eval,range_rep,len]
  let f := binary ((p.param Nat).sum ((q.param Nat).sum (Rep.item u))).out.pr
  have both (j : M) (fit : j <ₚ size D) :
      let r := at2 (mapVec f) (indices (size D)) w
      valAtM j r <ₚ size F ∧ valAtM (valAtM j r) F = valAtM j D := by
    intro r
    have low : j <ₚ size (indices (size D)) := by rw [indices_size]; exact fit
    have e : valAtM j r = at2 f j w :=
      (Anchored.mapAt_lookup _ _ low).trans (by rw [indices_at _ _ fit])
    rw [e,binary_M,plus_rep,param_rep,plus_rep,param_rep,item_rep,← addAssoc]
    exact slice j fit
  have width : size (at2 (mapVec f) (indices (size D)) w) = size D :=
    (len_map ..).trans (indices_size _)
  exact ⟨fun j hj => (both j (by rw [width] at hj; exact hj)).1,
    select_eq _ _ _ width (fun j hj => (both j (by rw [width] at hj; exact hj)).2)⟩

theorem guarded {c : U → Z3Source.Ctx} (z : Rep u c) (p : Rep u n) (w x F : M)
    (ctx : at1 z.out.pr w = at1 inputWord.second.first.out.pr x)
    (slice : Segment F (at1 p.out.pr w) (at1 rootG x)) :
    Routes (at1 (z.Paths_guardsAt p).out.pr w) F (at1 rootG x) := by
  let K := at1 inputWord.second.first.Scope_keys.out.pr x
  let h := Rep.item (A:=Z3Source.SortTy × Nat) Static.Occurrence.key
  let g := binary (h.first.E_guard ((inputWord.second.second.param _).Scope_names
    h.first h.second)).Signed_pos.out.pr
  have H : at1 rootG x = at2 (mapVec g) K x :=
    (StockModelEmptyGuardRoster.two_m _ _ _ _).trans (by rw [Calc_input_M])
  have key : at1 z.StockLogicalInput23_guardKeys.out.pr w = K :=
    StockD4GuardWidth.keys_congr z inputWord.second.first w x ctx
  let f := binary ((p.param GuardKey).sum
    ((Rep.item u).Port_coord (z.StockLogicalInput23_guardKeys.param GuardKey))).out.pr
  rw [Rep.Paths_guardsAt,tabulate_eval,key]
  let r := at2 (mapVec f) K w
  have height : size (at1 rootG x) = size K := by rw [H,len_map]
  have len : size r = size K := len_map ..
  have both (i : M) (hi : i <ₚ size r) :
      valAtM i r <ₚ size F ∧ valAtM (valAtM i r) F = valAtM i (at1 rootG x) := by
    rw [len] at hi
    have e : valAtM i r = at2 f (valAtM i K) w := Anchored.mapAt_lookup _ _ hi
    rw [e,binary_M,plus_rep,param_rep,coordinate,item_rep,param_rep,key]
    have a := guard_recover g x K i hi
    dsimp only at a
    rw [← H] at a
    have b := slice _ a.1
    exact ⟨b.1,b.2.trans a.2⟩
  exact ⟨fun i h => (both i h).1, select_eq _ _ _ (len.trans height.symm) (fun i h => (both i h).2)⟩

#print axioms guarded
#print axioms stretch
end StockSponsor.PRA.Delayed
