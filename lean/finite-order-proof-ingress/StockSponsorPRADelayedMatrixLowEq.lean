import StockSponsorPRADelayedMatrixFit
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

theorem safe_eq (s : M) {x y : M} (l : Stable x) (r : Stable y) :
    Numeric.Safe Z (eqAt s x y) := by
  by_cases e : s = Z
  · rw [e,eqAt,eq_nat]
    exact (number_safe l).conj ((number_safe r).conj (l.1.eq r.1))
  rw [← pos e,eq_succ,stepEq,liftTwice,liftTwice,l.2,l.2,r.2,r.2]
  apply Numeric.Safe.all
  apply Numeric.Safe.all
  exact (safe_slots _).arr (((l.1.mono (leZ _)).ap (safe_literal 1 2 (by decide))).iff
    ((r.1.mono (leZ _)).ap (safe_literal 0 2 (by decide))))

theorem digit_form (i d : M) : term (node1M 0 i) d = numeral d i := by
  rw [term_numeric _ _ (fieldM_node1_0 ..),fieldM_node1_1]

theorem set_form (s i d : M) : term (node2M 1 s i) d = readName d (S s) i := by
  rw [term_set_eval _ _ (fieldM_node2_0 ..),fieldM_node2_1,fieldM_node2_2]

theorem low_equality (p : Rep u v) (g : Rep u s) (h : Rep u tm) (j : Rep u tm')
    (q : Rep u r) (z : M) (mode : F (at1 p.out.pr z) = Z)
    (clean : Clean (at1 p.out.pr z)) :
    let v := at1 p.out.pr z
    let C := at1 q.out.pr z
    let s := at1 g.out.pr z
    let x := at1 h.out.pr z
    let y := at1 j.out.pr z
    Parsed .term x → Parsed .term y → Input Low v C s x → Input Low v C s y →
    Own (node3M 1 s x y) v C → treeCheckM (at1 (p.Matrix_eq g h j q).out.pr z) C = O := by
  intro v C s x y px py hx hy own
  rw [low_eq _ _ _ _ _ _ mode,fits_val]
  unfold Own at own
  rw [render_equal,render_equal] at own
  by_cases e : s = Z
  · rw [e] at hx hy own
    obtain ⟨i,xi,_,li⟩ := hx.digit px
    obtain ⟨k,yk,_,rk⟩ := hy.digit py
    have tx : fieldM (at1 h.out.pr z) 0 = lit 0 := by change fieldM x 0 = _; rw [xi,fieldM_node1_0]
    have ty : fieldM (at1 j.out.pr z) 0 = lit 0 := by change fieldM y 0 = _; rw [yk,fieldM_node1_0]
    have dx : at1 h.Port_digit.out.pr z = i := (digit _ _ tx).trans (by rw [show at1 h.out.pr z = _ from xi,fieldM_node1_1])
    have dy : at1 j.Port_digit.out.pr z = k := (digit _ _ ty).trans (by rw [show at1 j.out.pr z = _ from yk,fieldM_node1_1])
    rw [show at1 g.out.pr z = Z from e,ite_eq_left rfl,numeric_type _ _ tx,ite_eq_left rfl,
      numeric_type _ _ ty,Rep.sortNat,Calc_K_M,lit_zero,ite_eq_left rfl,ite_eq_right oneNeZero]
    apply arithmetic_ok _ _ _ _ _ _ _ clean
    · rw [dx,dy]
      rwa [xi,yk,digit_form,digit_form,digit_form,digit_form] at own
    · rw [dx]; exact ⟨mode,li⟩
    rw [dy]; exact ⟨mode,rk⟩
  have se := (pos e).symm
  rw [se] at hx hy own
  obtain ⟨i,xi,li⟩ := hx.index px
  obtain ⟨k,yk,rk⟩ := hy.index py
  have eqx := ((li mode).2 (Equations.nz _)).1
  have eqy := ((rk mode).2 (Equations.nz _)).1
  unfold lhs rhs at eqx eqy
  rw [xi,yk,set_form,set_form,set_form,set_form,← eqx,← eqy] at own
  rw [ite_eq_right e,ite_eq_left rfl,render_equal]
  change treeCheckM (Closing.proof (eqAt s (term x (lscope v)) (term y (lscope v))) Z C) C = O
  rw [se,xi,yk,set_form,set_form]
  exact identity_ok (safe_eq _ (stored_read _ _ _ clean.1) (stored_read _ _ _ clean.1))
    (form_equal ..) own.1 own.2

#print axioms safe_eq
#print axioms low_equality
end StockSponsor.PRA.Delayed.Covariance
