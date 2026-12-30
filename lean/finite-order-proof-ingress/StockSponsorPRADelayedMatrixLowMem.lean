import StockSponsorPRADelayedMatrixLowEq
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

open Linked.ReadNat (identity_ok number_safe)
open Closing (form_equal form_9)
theorem low_membership (p : Rep u v) (g : Rep u s) (h : Rep u tm) (j : Rep u tm')
    (q : Rep u r) (z : M) (mode : F (at1 p.out.pr z) = Z)
    (clean : Clean (at1 p.out.pr z)) :
    let v := at1 p.out.pr z
    let C := at1 q.out.pr z
    let s := at1 g.out.pr z
    let x := at1 h.out.pr z
    let y := at1 j.out.pr z
    Parsed .term x → Parsed .term y → Input Low v C s x → Input Low v C (S s) y →
    Own (node3M 2 s x y) v C → treeCheckM (at1 (p.Matrix_mem g h j q).out.pr z) C = O := by
  intro v C s x y px py hx hy own
  rw [low_mem _ _ _ _ _ _ mode,fits_val]
  unfold Own at own
  rw [render_mem,render_mem] at own
  by_cases e : s = Z
  · rw [e] at hx hy
    obtain ⟨i,xi,_,li⟩ := hx.digit px
    obtain ⟨k,yk,rk⟩ := hy.index py
    have tx : fieldM (at1 h.out.pr z) 0 = lit 0 := by change fieldM x 0 = _; rw [xi,fieldM_node1_0]
    have ty : fieldM (at1 j.out.pr z) 0 = lit 1 := by change fieldM y 0 = _; rw [yk,fieldM_node2_0]
    have dx : at1 h.Port_digit.out.pr z = i := (digit _ _ tx).trans (by rw [show at1 h.out.pr z = _ from xi,fieldM_node1_1])
    have dy : at1 j.Matrix_index.out.pr z = k := (set_index _ _ ty).trans (by rw [show at1 j.out.pr z = _ from yk,fieldM_node2_2])
    rw [show at1 g.out.pr z = Z from e,ite_eq_left rfl,numeric_type _ _ tx,ite_eq_left rfl,
      set_type _ _ ty,show at1 j.out.pr z = _ from yk,fieldM_node2_1,real_val,ite_eq_left (show S (Z : M) = O from rfl),ite_eq_right oneNeZero]
    apply member_ok _ _ _ _ _ _ _ clean
    · rw [dx,dy]
      rw [xi,yk,digit_form,digit_form,set_form,set_form] at own
      exact own
    · rw [dx]; exact ⟨mode,li⟩
    rw [dy]; exact rk
  have se := (pos e).symm
  rw [se] at hx hy
  obtain ⟨i,xi,li⟩ := hx.index px
  obtain ⟨k,yk,rk⟩ := hy.index py

  have eqx := ((li mode).2 (Equations.nz _)).1
  have eqy := ((rk mode).2 (Equations.nz _)).1
  unfold lhs rhs at eqx eqy
  rw [xi,yk,set_form,set_form,set_form,set_form,← eqx,← eqy] at own
  rw [ite_eq_right e,ite_eq_left rfl,render_mem]
  change treeCheckM (Closing.proof (eApM (term y (lscope v)) (term x (lscope v))) Z C) C = O
  rw [xi,yk,set_form,set_form]
  exact identity_ok ((stored_read _ _ _ clean.1).1.ap (stored_read _ _ _ clean.1).1)
    (form_9 ..) own.1 own.2

#print axioms low_membership
end StockSponsor.PRA.Delayed.Covariance
