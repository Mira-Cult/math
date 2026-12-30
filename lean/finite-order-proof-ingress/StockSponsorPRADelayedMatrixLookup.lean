import StockSponsorPRADelayedMatrixHighBranch
/-!
**Search terms** · EqSubst | matrix atomic dispatch | numeral sort | set index
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
namespace StockSponsor.PRA.Delayed.Covariance
open Aperture.PRA
open Static (Task Clause Calc Rep)
open Static.Matrix (View tyRules indexRules)
open Numeric
open StockIndexedSourcePRScope (natPR)
open StockModelSourceGrammar (Parsed)
open Z3Source (SortTy Tm NumTm)
open RichGentzen (Br E Tree)
open Linked (bit_eval digit)
variable {M : Type} [Ops M] [Model M]
variable {X : Type} {u : X → Nat} {s t : X → SortTy} {tm tm' : X → Tm} {v : X → View}
variable {r : X → Br} {a b : X → E}
attribute [local instance] Classical.propDecidable

open Static.Matrix (Slot)
theorem lookup_slot {n : X → Nat} (p : Rep u v) (g : Rep u s) (i : Rep u n) (z : M)
    (live : found (slots (at1 p.out.pr z)) (at1 g.out.pr z) (at1 i.out.pr z) ≠ Z) :
    at1 (p.Matrix_lookup g i).out.pr z =
      desc (slots (at1 p.out.pr z)) (at1 g.out.pr z) (at1 i.out.pr z) := by
  let a := Rep.item (A:=Slot) u
  let f := a.Slot_sort.testKey (g.param Slot) a.Slot_idx (i.param Slot)
  let l := Rep.seek (fun x (a : Slot) => decide (a.sort = s x ∧ a.idx = n x)) p.View_slots f
  let b := g.Slot_mk i Rep.E_zero.D_self
  have read : at1 l.out.pr z =
      S (Aperture.PRA.P (found (slots (at1 p.out.pr z)) (at1 g.out.pr z) (at1 i.out.pr z))) := by
    unfold l
    rw [pos live,seek_eq _ _ _ z (pairN (at1 g.out.pr z) (at1 i.out.pr z)) _]
    · simp only [Rep.View_slots,Rep.fieldsView,Rep_second_M,slots,found]
    intro j
    simp only [f,test_key,Rep.Slot_sort,Rep.Slot_idx,Rep.fieldsSlot,
      Rep_first_M,Rep_second_M,a,item_rep,param_rep,key]
    split <;> simp_all only [ite_true,ite_false]
  change at1 (l.getD b).Slot_d.out.pr z = _
  rw [Rep.Slot_d,Rep_second_M,Rep_second_M]
  exact congrArg (fun x => G (G x)) (getD_val l b z _ read)

theorem read_direction (p : Rep u v) (g : Rep u s) (h : Rep u tm) (z C : M)
    (mode : F (at1 p.out.pr z) ≠ Z) (nz : at1 g.out.pr z ≠ Z)
    (px : Parsed .term (at1 h.out.pr z))
    (hx : Input High (at1 p.out.pr z) C (at1 g.out.pr z) (at1 h.out.pr z)) :
    Directed C (at1 g.out.pr z) (term (at1 h.out.pr z) (lscope (at1 p.out.pr z)))
      (term (at1 h.out.pr z) (rscope (at1 p.out.pr z))) (at1 (p.Matrix_read g h).out.pr z) := by
  unfold Rep.Matrix_read
  dsimp only [id]
  rw [sort_if,ite_eq_right nz]
  rw [← pos nz] at hx
  obtain ⟨i,e,r⟩ := hx.index px
  obtain ⟨live,d⟩ := (r mode).2 (Equations.nz _)
  have ix := set_index h z (by rw [e,fieldM_node2_0])
  rw [e,fieldM_node2_2] at ix
  rw [lookup_slot,ix,e,set_form,set_form,← pos nz]
  · rw [predS]; exact d
  rw [ix,← pos nz]; exact live

#print axioms lookup_slot
#print axioms read_direction
end StockSponsor.PRA.Delayed.Covariance
