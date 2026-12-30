import StockSponsorPRADelayedIdentityInduct
import StockSponsorPRADelayedBinaryQF

/-!
**Search terms** · identity soundness | all model tree checker | signed membership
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
set_option maxHeartbeats 700000
open RichGentzen (E Tree Br Line)
open Static (Task Clause)
variable {X : Type} {u : X → Nat}

set_option linter.unusedSimpArgs false
open Static.Identity (atom)
open StockIndexedUnifiedPRTable (priorPR tablePR appendPR)

theorem correct (a L D : M) : Correct a L D := by
  refine induction ?_ a L D
  intro a L D nz left right form named p q
  rw [Form,shape_rec _ nz] at form
  rw [shut_rec] at p q
  by_cases t : fieldM a 0 = lit 7
  · rw [ite_eq_left t] at form
    split at form
    · rename_i e
      rw [read_7 _ _ _ t]
      apply check_bot
      simpa [e,eBotM,fieldM_node0_0,lit_eq_iff] using p
    exact False.elim (zeroNeOne form)
  rw [ite_eq_right t] at form
  by_cases t8 : fieldM a 0 = lit 8
  · simp [t8,lit_eq_iff] at p q
    rw [read_8 _ _ _ t8]
    obtain ⟨ok,ends⟩ := lineCheck_hyp p
    apply check_equal ok
    rw [ends,fstPair,sndPair]
    exact q
  rw [ite_eq_right t8] at form
  by_cases t9 : fieldM a 0 = lit 9
  · simp [t9,lit_eq_iff] at p q
    rw [read_9 _ _ _ t9]
    exact check_clash p q
  rw [ite_eq_right t9] at form
  by_cases t10 : fieldM a 0 = lit 10
  · simp [t10,lit_eq_iff] at p q
    rw [read_10 _ _ _ t10]
    rw [ite_eq_left t10] at form
    rw [firstFrame,t10,subSelf,condZ] at left
    exact check_deny p (check_affirm (memM_cons_tail q)
      (left form named (inside ..) (memM_cons_tail (inside ..))))
  rw [ite_eq_right t10] at form
  by_cases t11 : fieldM a 0 = lit 11
  · simp [t11,lit_eq_iff] at p q
    rw [read_11 _ _ _ t11]
    rw [ite_eq_left t11] at form
    split at form
    · rename_i both
      rw [firstFrame,t11,ltDiff (show (lit 10 : M) <ₚ lit 11 from leR _),condS] at left
      rw [secondArgs,t11,subSelf,condZ,fstPair,sndPair] at right
      exact check_split p (check_offer (memM_cons_tail (memM_cons_tail q))
        (left both.1 named (memM_cons_tail (inside ..)) (inside ..))
        (right both.2 named (memM_cons_tail (memM_cons_tail (inside ..))) (inside ..)))
    exact False.elim (zeroNeOne form)
  rw [ite_eq_right t11] at form
  by_cases t12 : fieldM a 0 = lit 12
  · simp [t12,lit_eq_iff] at p q
    rw [read_12 _ _ _ t12]
    rw [ite_eq_left t12] at form
    rw [secondArgs,t12,ltDiff (show (lit 11 : M) <ₚ lit 12 from leR _),
      condS,fstPair,sndPair] at right
    refine check_fresh q (bound_ok q) (check_inst (memM_cons_tail p) (param_ok ..) ?_)
    rw [O,shut_more _ _ _ _ named]
    exact right form (named_more _ _ _ named) (inside ..) (memM_cons_tail (inside ..))
  rw [ite_eq_right t12] at form
  exact False.elim (zeroNeOne form)

#print axioms correct
end Closing
end StockSponsor.PRA.Delayed
