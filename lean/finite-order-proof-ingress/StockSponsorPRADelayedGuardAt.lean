import StockSponsorPRADelayedBinaryQF
import StockSponsorPRADelayedStrong
import StockD4QuantNominalAtoms
import StockSponsorPRADelayedBumpAt
import StockSponsorPRADelayedEigenFormula
import StockSponsorPRADelayedBlocks

/-!
**Search terms** · guard position | rendered keys | signed scope entries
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

def roster (x : M) := at1 inputWord.second.first.Scope_keys.out.pr x

theorem guardAt (p c b : M) :
    let x := pairN p (pairN c b)
    size (at1 rootG x) = size (roster x) ∧
    ∀ i, i <ₚ size (roster x) →
      let q := valAtM i (roster x)
      valAtM i (at1 rootG x) = sPosM (guard (F q) (readName b (F q) (G q))) := by
  intro x
  let h := Rep.item (A:=Z3Source.SortTy × Nat) Static.Occurrence.key
  let g := Static.binary (h.first.E_guard ((inputWord.second.second.param _).Scope_names
    h.first h.second)).Signed_pos.out.pr
  have H : at1 rootG x = at2 (mapVec g) (roster x) x :=
    (StockModelEmptyGuardRoster.two_m _ _ _ _).trans (by rw [Calc_input_M]; rfl)
  rw [H]
  refine ⟨len_map ..,?_⟩
  intro i fit q
  refine (Anchored.mapAt_lookup g x fit).trans ?_
  rw [binary_M,Rep_Signed_pos_M,Numeric.guard_rep,
    Numeric.read_eval,param_rep,s_eval,Rep_first_M,Rep_second_M,item_rep]

theorem guard_hit (p c b t i : M) (fit : Visible c t i) :
    let x := pairN p (pairN c b)
    let j := firstSlotM (pairN t i) (roster x)
    j <ₚ size (at1 rootG x) ∧
      valAtM j (at1 rootG x) = sPosM (guard t (readName b t i)) := by
  intro x j
  have eq : memM (pairN t i) (roster x) = O := by
    rw [roster,member_keys,c_eval]
    exact fit
  obtain ⟨a,b'⟩ := firstSlot_hit eq
  obtain ⟨l,h⟩ := guardAt p c b
  have e := h j a
  dsimp only at e
  rw [b',fstPair,sndPair] at e
  exact ⟨by rw [l]; exact a,e⟩

theorem guard_old (p c b i : M) (fit : i <ₚ size (roster (pairN p (pairN c b)))) :
    let q := valAtM i (roster (pairN p (pairN c b)))
    Visible c (F q) (G q) := by
  intro q
  have eq : memM (pairN (F q) (G q)) (roster (pairN p (pairN c b))) = O := by
    rw [StockPairRaw.pair_eta]
    exact Anchored.original_membership fit
  rw [roster,member_keys,c_eval] at eq
  exact eq

#print axioms guardAt
#print axioms guard_hit
#print axioms guard_old
end Roster
end StockSponsor.PRA.Delayed
