import StockSponsorPRADelayedMatrixSlot

/-!
**Search terms** · EqSubst | Matrix.View.push | signed binder extension | natural supports | set slot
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

noncomputable def extend (v s a C i : M) :=
  let after := at2 (mapVec shiftPR) (slots v) s
  let l := held s a (lscope v)
  let r := held s a (rscope v)
  view (F v) l r
    (if s = Z then consN (self a (size C ⊖ₚ i)) (cells v) else cells v)
    (if s = Z then consN a (nums v) else nums v)
    (if s = Z then after else consN (pairN s (pairN Z (node2M 0 a a))) after)

theorem sort_if {A : Type} [Static.Pack A] {l r : X → A} (t : Rep u s)
    (p : Rep u l) (q : Rep u r) (z : M) :
    at1 (t.ifSort Rep.sortNat p q).out.pr z =
      if at1 t.out.pr z = Z then at1 p.out.pr z else at1 q.out.pr z := by
  unfold Rep.ifSort Rep.pick
  rw [Calc_change_M,Calc_pick_M,Rep.sortNat,Calc_K_M,lit_zero]

theorem slot_word (t : Rep u s) (h : Rep u a) (z : M) :
    at1 (t.Slot_mk (Rep.K 0) (h.D_read h)).out.pr z =
      pairN (at1 t.out.pr z) (pairN Z (node2M 0 (at1 h.out.pr z) (at1 h.out.pr z))) := by
  unfold Rep.Slot_mk
  rw [Rep_pair_M,Rep_pair_M,Rep_K_M,lit_zero,Rep.D_read,args2_M]

theorem extend_eval (p : Rep u v) (t : Rep u s) (h : Rep u a) (k : Rep u c)
    (n : Rep u i) (z : M) :
    at1 (p.View_push t h k n).out.pr z =
      extend (at1 p.out.pr z) (at1 t.out.pr z) (at1 h.out.pr z) (at1 k.out.pr z) (at1 n.out.pr z) := by
  unfold Rep.View_push Rep.View_mk
  erw [Rep_pair_M,Rep_pair_M,Rep_pair_M,Rep_pair_M,Rep_pair_M,sort_if,sort_if,sort_if]
  simp only [Rep_pair_M,Rep_cons_M,self_eval,diff_rep,length_eval,slot_word,
    tabulate_eval,shift_map,Rep.Scope_hold,left,right,Rep.View_high,Rep.View_cells,
    Rep.View_nums,Rep.View_slots,Rep.fieldsView,Rep_first_M,Rep_second_M]
  rfl

theorem extend_scopes (v s a C i : M) :
    lscope (extend v s a C i) = held s a (lscope v) ∧
    rscope (extend v s a C i) = held s a (rscope v) := by
  simp only [extend,view,lscope,rscope,fstPair,sndPair,and_self]

theorem rev_scopes (v w : M) :
    lscope (rev v w) = rscope v ∧ rscope (rev v w) = lscope v := by
  simp only [rev,view,lscope,rscope,fstPair,sndPair,and_self]

#print axioms extend_eval
#print axioms extend_scopes
#print axioms rev_scopes
end StockSponsor.PRA.Delayed.Covariance
