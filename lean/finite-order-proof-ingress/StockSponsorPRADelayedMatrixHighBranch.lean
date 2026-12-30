import StockSponsorPRADelayedMatrixHighStart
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

theorem high_eq (p : Rep u v) (g : Rep u s) (h : Rep u tm) (j : Rep u tm') (q : Rep u r) (z : M)
    (mode : F (at1 p.out.pr z) ≠ Z) :
    let a := node3M 1 (at1 g.out.pr z) (at1 h.out.pr z) (at1 j.out.pr z)
    let v := at1 p.out.pr z
    at1 (p.Matrix_eq g h j q).out.pr z =
      if render a (lscope v) = render a (rscope v) then
        Closing.proof (render a (lscope v)) Z (at1 q.out.pr z)
      else at1 (p.Matrix_equality g h j q).out.pr z := by
  unfold Rep.Matrix_eq
  dsimp only [id]
  rw [bit_eval,Rep.View_high,Rep.fieldsView,Rep_first_M,ite_eq_right mode]
  unfold Rep.Matrix_highEq Rep.ifE Rep.pick
  dsimp only [id]
  rw [Calc_change_M,Calc_pick_M,Pin.identity_val,expression,expression,fm_eq,left,right]

theorem high_mem (p : Rep u v) (g : Rep u s) (h : Rep u tm) (j : Rep u tm') (q : Rep u r) (z : M)
    (mode : F (at1 p.out.pr z) ≠ Z) :
    let a := node3M 2 (at1 g.out.pr z) (at1 h.out.pr z) (at1 j.out.pr z)
    let v := at1 p.out.pr z
    at1 (p.Matrix_mem g h j q).out.pr z =
      if render a (lscope v) = render a (rscope v) then
        Closing.proof (render a (lscope v)) Z (at1 q.out.pr z)
      else at1 (p.Matrix_moving g h j q).out.pr z := by
  unfold Rep.Matrix_mem
  dsimp only [id]
  rw [bit_eval,Rep.View_high,Rep.fieldsView,Rep_first_M,ite_eq_right mode]
  unfold Rep.Matrix_highMem Rep.ifE Rep.pick
  dsimp only [id]
  rw [Calc_change_M,Calc_pick_M,Pin.identity_val,expression,expression,fm_mem,left,right]

theorem same_digits (v C m : M) (mode : F v ≠ Z)
    (supply : ∀ i, i <ₚ m → High v C Z i) :
    ∀ w, at1 natPR w ≤ₚ m → numeral (lscope v) w = numeral (rscope v) w := by
  refine digit_induct ?_ m ?_ ?_ ?_ ?_
  · unfold numeral number pairN tri; pra_matrix
  · intro w e lt
    have h := ((supply _ lt mode).1 rfl).1
    by_cases z : w = Z
    · rw [z,fieldM_Z] at h
      rw [z,num_empty,num_empty]; exact h
    rw [num_step _ _ z,num_step _ _ z,ite_eq_left e,ite_eq_left e]
    exact h
  · intro w e
    rw [num_step _ _ (live_num (ne_zero e)),num_step _ _ (live_num (ne_zero e)),e]
    simp only [ite_true,ite_false,lit_ne (a:=1) (b:=0) (by decide)]
  · intro w e ih
    rw [num_step _ _ (live_num (ne_zero e)),num_step _ _ (live_num (ne_zero e)),e,ih]
    simp only [ite_true,ite_false,lit_ne (a:=2) (b:=0) (by decide),lit_ne (a:=2) (b:=1) (by decide)]
  · intro w e _ _ l r
    rw [num_step _ _ (live_num e),num_step _ _ (live_num e),ite_eq_right e,ite_eq_right e,l,r]

theorem supplied_stable {v C s x : M} (clean : Clean v) (px : Parsed .term x)
    (hx : Input High v C s x) :
    Stable (term x (lscope v)) ∧ Stable (term x (rscope v)) := by
  by_cases z : s = Z
  · subst s
    obtain ⟨i,rfl,_⟩ := hx.digit px
    rw [digit_form,digit_form]
    exact ⟨stable_digits _ (fun s i => stored_read _ s i clean.1) _,
      stable_digits _ (fun s i => stored_read _ s i clean.2) _⟩
  rw [← pos z] at hx
  obtain ⟨i,rfl,_⟩ := hx.index px
  rw [set_form,set_form]
  exact ⟨stored_read _ _ _ clean.1,stored_read _ _ _ clean.2⟩

#print axioms high_eq
#print axioms high_mem
#print axioms same_digits
#print axioms supplied_stable
end StockSponsor.PRA.Delayed.Covariance
