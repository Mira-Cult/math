import StockSponsorPRADelayedMatrixBinary

/-!
**Search terms** · EqSubst | matrix binder extension | selfCell | sort-indexed shift | guard position
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
namespace StockSponsor.PRA.Delayed.Covariance
open Aperture.Bridge (PR)
open Aperture.PRA
open Aperture.Code (inc)
open Static (Rep Branch)
open Static.Matrix (rules View)
open StockD4BotRender (entryTag)
open Z3Source (Fm SortTy Tm)
open RichGentzen (E Br Tree)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]
variable {X : Type} {u : X → Nat} {v : X → View} {f : X → Fm} {c : X → Br}

open Static (Task Clause Calc)
open StockNatMatrixCov (Cell)
open Static.Matrix (Slot)
open StockIndexedUnifiedPRRawPaintRows (mapVec)

open Numeric (held)
open StockModelOrderedCat (size)
open StockModelEmptyGuardRoster (binary_m)
variable {s : X → SortTy} {a : X → E} {i : X → Nat}

def self (x t : M) :=
  let d := lnReflM x
  let b := pairN x (pairN x (pairN t d))
  pairN b (pairN b d)

theorem self_eval (h : Rep u a) (n : Rep u i) (z : M) :
    at1 (h.StockNatMatrixCov_selfCell n).out.pr z = self (at1 h.out.pr z) (at1 n.out.pr z) := by
  let b := h.pair (h.pair (n.pair h.Line_refl))
  change at1 (b.pair (b.pair h.Line_refl)).out.pr z = _
  unfold b
  simp only [Rep_pair_M]
  rw [Rep.Line_refl,args1_M]
  rfl

theorem length_eval (p : Rep u c) (z : M) :
    at1 p.length.out.pr z = size (at1 p.out.pr z) := by
  change at1 (Aperture.Code.one StockIndexedUnifiedPRRawRoles.lenPR p.out.pr) z = _
  unfold at1
  rw [oneE]
  rfl

def shiftPR := Static.binary ((Rep.item (A:=Slot) (Static.code : SortTy → Nat)).Slot_shift
    ((Rep.ofInput (id : SortTy → SortTy)).param Slot)).out.pr

theorem shift_eval {r : X → Slot} (p : Rep u r) (q : Rep u s) (z : M) :
    let v := at1 p.out.pr z
    at1 (p.Slot_shift q).out.pr z =
      if F v = at1 q.out.pr z then pairN (F v) (pairN (S (F (G v))) (G (G v))) else v := by
  have sum {i : X → Nat} (p : Rep u i) : at1 (p.sum (Rep.K 1)).out.pr z = S (at1 p.out.pr z) := by
    change at1 (Aperture.Code.add p.out.pr (Aperture.Code.constant 1)) z = _
    unfold at1
    rw [addE,constant_eval,lit_one,O,addS,addZ]
  intro v
  change at1 (p.Slot_sort.ifSort q (p.Slot_sort.pair ((p.Slot_idx.sum (Rep.K 1)).pair p.Slot_d)) p.fieldsSlot).out.pr z = _
  unfold Rep.ifSort Rep.pick
  rw [Calc_change_M,Calc_pick_M]
  simp only [Rep_pair_M,sum]
  simp only [Rep.Slot_sort,Rep.Slot_idx,Rep.Slot_d,Rep.fieldsSlot,
    Rep_first_M,Rep_second_M]
  rfl


theorem shift_map (q : Rep u s) (L z : M) :
    at2 (mapVec (Static.binary ((Rep.item (A:=Slot) u).Slot_shift (q.param Slot)).out.pr)) L z =
      at2 (mapVec shiftPR) L (at1 q.out.pr z) := by
  apply StockD4GuardWidth.map_congr
  intro j
  unfold shiftPR
  rw [binary_m,binary_m,shift_eval,shift_eval,item_rep,item_rep,param_rep,param_rep,Rep_ofInput_M]

#print axioms self_eval
#print axioms shift_eval
#print axioms shift_map
end StockSponsor.PRA.Delayed.Covariance
