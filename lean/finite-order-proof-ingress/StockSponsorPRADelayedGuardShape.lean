import StockSponsorPRADelayedClosingFixed
import StockSponsorPRADelayedGuardOpen
import StockSponsorPRADelayedBinaryQF

/-!
**Search terms** · guard quotation | closed universal body | explicit identity tail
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

namespace Closing
open Static (Rep Branch dispatch readTag)
open Static.Identity (Data eqCase apCase negCase andCase allCase trivialCase)
open Aperture.Code (left right)
set_option maxHeartbeats 170000
open RichGentzen (E Tree Br Line)
open Static (Task Clause)
variable {X : Type} {u : X → Nat}

set_option linter.unusedSimpArgs false
open Static.Identity (atom)
open StockIndexedUnifiedPRTable (priorPR tablePR appendPR)
open Numeric (Safe)

open Numeric (isNat guard slot eqAt eq_nat eq_succ natEq stepEq iffM liftSlot liftTwice
  safe_slots safe_literal safe_p lift_p)

theorem form_arr {a b : M} (h : Form a) (g : Form b) : Form (arrM a b) :=
  form_10 _ (form_11 _ _ h (form_10 _ g))

theorem form_iff {a b : M} (h : Form a) (g : Form b) : Form (iffM a b) :=
  form_11 _ _ (form_arr h g) (form_arr g h)

theorem form_number (x : M) :
    let body := fieldM (isNat x) 2
    Form body ∧ Form (isNat x) := by
  intro body
  have a : Form body := by
    unfold body isNat
    rw [eAllM,fieldM_node2_2]
    refine form_arr (form_11 _ _ ?_ ?_) (form_9 ..)
    · exact form_12 _ _ (form_12 _ _ (form_arr (form_8 ..) (form_iff (form_9 ..) (form_9 ..))))
    · exact form_11 _ _ (form_9 ..) (form_12 _ _ (form_arr (form_9 ..) (form_9 ..)))
  refine ⟨a,form_12 _ _ ?_⟩
  unfold body isNat at a
  rw [eAllM,fieldM_node2_2] at a
  exact a

theorem form_step (s a b x : M) (h : Form x) :
    Form (eAllM s (arrM x (iffM (eApM (liftTwice a) (slot 1)) (eApM (liftTwice b) (slot 0))))) :=
  form_12 _ _ (form_arr h (form_iff (form_9 ..) (form_9 ..)))

theorem form_equal (s a b : M) : Form (eqAt s a b) := by
  have low (x y : M) : Form (eqAt Z x y) := by
    rw [eqAt,eq_nat,natEq]
    exact form_11 _ _ (form_number _).2 (form_11 _ _ (form_number _).2 (form_8 ..))
  have slots : ∀ t : M, Form (eqAt t (slot 1) (slot 0)) := by
    apply Model.induction
    · unfold Form shape eqAt; pra_matrix
    · exact low ..
    intro t ih
    rw [eq_succ,stepEq]
    exact form_12 _ _ (form_step _ _ _ _ ih)
  by_cases z : s = Z
  · rw [z]; exact low ..
  rw [← pos z,eq_succ,stepEq]
  exact form_12 _ _ (form_step _ _ _ _ (slots _))

theorem guard_shape (s t n : M) : ∃ j a, guard s (ePM t n) = eAllM j a ∧
    Numeric.Safe O a ∧ Form a := by
  let x := ePM t n
  by_cases z : s = Z
  · rw [Numeric.guard,z,condZ]
    let inv := E.conj (E.invariant (.slot 0)) (E.induct (.slot 0))
    let block := Template.shift (Z : M) inv
    have st : Numeric.Safe O block :=
      ⟨Template.wf ..,Template.close _ _ 1 (by decide)⟩
    have sh : isNat x = eAllM O (arrM block (eApM (slot 0) (liftSlot x))) := rfl
    have a := (form_number x).1
    rw [sh,eAllM,fieldM_node2_2] at a
    refine ⟨_,_,sh,?_,a⟩
    unfold x
    rw [lift_p]
    exact st.arr ((safe_literal 0 1 (by decide)).ap (safe_p ..))
  rw [Numeric.guard,condNZ z,← pos z,eq_succ,stepEq]
  refine ⟨_,_,rfl,?_,form_step _ _ _ _ (form_equal ..)⟩
  rw [liftTwice,lift_p,lift_p]
  apply Numeric.Safe.all
  exact (safe_slots _).arr (((safe_p ..).ap (safe_literal 1 2 (by decide))).iff
    ((safe_p ..).ap (safe_literal 0 2 (by decide))))

#print axioms form_equal
#print axioms guard_shape
end Closing
end StockSponsor.PRA.Delayed
