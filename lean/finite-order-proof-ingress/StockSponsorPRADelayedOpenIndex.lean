import StockSponsorPRADelayedGuardAt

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

noncomputable def route (K n s i q : M) :=
  if F q = s then
    if G q = Z then i else n ⊕ₚ firstSlotM (pairN (F q) (Aperture.PRA.P (G q))) K
  else n ⊕ₚ firstSlotM q K

theorem open_index {e : X → GuardKey} (z : Rep u c) (n : Rep u v)
    (t : Rep u s) (i : Rep u w) (q : Rep u e) (x : M) :
    at1 (z.Paths_openIndex n t i q).out.pr x =
      route (at1 z.StockLogicalInput23_guardKeys.out.pr x) (at1 n.out.pr x)
        (at1 t.out.pr x) (at1 i.out.pr x) (at1 q.out.pr x) := by
  have sort : at1 q.GuardKey_sort.out.pr x = F (at1 q.out.pr x) := by
    unfold Rep.GuardKey_sort
    dsimp only
    rw [Rep_first_M]
  have idx : at1 q.GuardKey_index.out.pr x = G (at1 q.out.pr x) := by
    unfold Rep.GuardKey_index
    dsimp only
    rw [Rep_second_M]
  have key {a : X → Nat} (j : Rep u a) :
      at1 (q.GuardKey_sort.GuardKey_mk j).out.pr x =
        pairN (at1 q.GuardKey_sort.out.pr x) (at1 j.out.pr x) := Rep_pair_M _ _ _
  unfold Rep.Paths_openIndex Rep.ifSort Rep.ifNat Rep.pick
  dsimp only [id]
  rw [Calc_change_M,Calc_pick_M,Calc_change_M,Calc_pick_M,plus_rep,plus_rep,coordinate,
    coordinate,key,diff_rep,sort,idx,Rep_K_M,Rep_K_M,lit_zero,lit_one,O,subS,subZ]
  rfl

#print axioms open_index
end Roster
end StockSponsor.PRA.Delayed
