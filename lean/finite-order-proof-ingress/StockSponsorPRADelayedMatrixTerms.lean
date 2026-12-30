import StockSponsorPRADelayedMatrixTermOps

/-!
**Search terms** · EqSubst | finite QF calls | Matrix subformula requests | primitive recursive signed contexts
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

open Numeric (bindScope guard slot guard_rep bind_eval level_val slot_eval)
open Linked (rightF rightT impF applyT rightF_eval rightT_eval impF_eval)
open Closing (proof)

open Numeric
open StockModelSourceGrammar (Parsed)

open Closing (inside check_deny check_affirm check_split check_offer)
open Linked (pairTerm binaryTerm wordTerm secondTerm atTerm Below Covers)

variable {I : M → Prop}

theorem unary_term : Term (unaryCall (M:=M)) := by
  have f := wordTerm 1 (fst_term (M:=M))
  have t : Term (fun w : M => node1M 3 (fieldM (F w) 1)) :=
    termAt (a:=node1M 3) (by unfold node1M consN pairN tri; pra_matrix) f
  have r := rev_term v_term (pairTerm t (pairTerm v_term C_term))
  exact pairTerm f (pairTerm r (pos_term (render_term f r_term) (deny_term (render_term f l_term) C_term)))

theorem imp_terms : Term (call (M:=M) impLeft) ∧ Term (call (M:=M) impRight) := by
  have f := wordTerm 1 (fst_term (M:=M))
  have g := wordTerm 2 (fst_term (M:=M))
  have t := binaryTerm (node2M 4) (by unfold node2M consN pairN tri F G; pra_matrix) f g
  have rev := rev_term v_term (pairTerm t (pairTerm v_term C_term))
  have l := render_term f l_term
  have r := render_term g l_term
  have x := render_term f r_term
  have y := render_term g r_term
  have H := pos_term x (pos_term (neg_term y)
    (pos_term (conj_term x (neg_term y)) (deny_term (conj_term l (neg_term r)) C_term)))
  exact ⟨pairTerm f (pairTerm rev (deny_term l H)),
    pairTerm g (pairTerm v_term (deny_term y (pos_term r (deny_term (neg_term r) H))))⟩

theorem conj_terms : Term (call (M:=M) conjLeft) ∧ Term (call (M:=M) conjRight) := by
  have f := wordTerm 1 (fst_term (M:=M))
  have g := wordTerm 2 (fst_term (M:=M))
  have H := pos_term (render_term f l_term) (pos_term (render_term g l_term) C_term)
  exact ⟨pairTerm f (pairTerm v_term (deny_term (render_term f r_term) H)),
    pairTerm g (pairTerm v_term (deny_term (render_term g r_term) H))⟩

theorem disj_terms : Term (call (M:=M) disjLeft) ∧ Term (call (M:=M) disjRight) := by
  have f := wordTerm 1 (fst_term (M:=M))
  have g := wordTerm 2 (fst_term (M:=M))
  have l := render_term f l_term
  have r := render_term g l_term
  have x := render_term f r_term
  have y := render_term g r_term
  have H := pos_term (neg_term x) (pos_term (neg_term y)
    (pos_term (conj_term (neg_term x) (neg_term y))
      (deny_term (conj_term (neg_term l) (neg_term r)) C_term)))
  exact ⟨pairTerm f (pairTerm v_term (deny_term x (pos_term l (deny_term (neg_term l) H)))),
    pairTerm g (pairTerm v_term (deny_term y (pos_term r (deny_term (neg_term r) H))))⟩

#print axioms unary_term
#print axioms imp_terms
#print axioms conj_terms
#print axioms disj_terms
end StockSponsor.PRA.Delayed.Covariance
