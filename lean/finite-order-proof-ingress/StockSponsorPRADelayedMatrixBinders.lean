import StockSponsorPRADelayedMatrixTerms

/-!
**Search terms** · EqSubst | quantified QF calls | Matrix subformula requests | primitive recursive signed contexts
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

variable {a₁ b₁ : M → M}
theorem bind_term (ha : Term a₁) (hb : Term b₁) :
    Term (fun x => bindScope (a₁ x) (b₁ x)) := by
  refine binaryTerm bindScope ?_ ha hb
  unfold bindScope node1M consN pairN tri F G
  pra_matrix

theorem issue_term (ha : Term a₁) (hb : Term b₁) :
    Term (fun x => issued (a₁ x) (b₁ x)) := by
  refine binaryTerm issued ?_ ha hb
  unfold issued brRoofM ePM node2M consN pairN tri F G
  pra_matrix

theorem uni_term (ha : Term a₁) (hb : Term b₁) :
    Term (fun x => univ (a₁ x) (b₁ x)) := by
  refine binaryTerm eAllM ?_ ha (neg_term (conj_term (guard_term ha (.par (slot 0))) hb))
  unfold eAllM node2M consN pairN tri F G
  pra_matrix

theorem all_term : Term (call (M:=M) allJob) := by
  have s := wordTerm 1 (fst_term (M:=M))
  have f := wordTerm 2 (fst_term (M:=M))
  have w := issue_term s C_term
  have g := guard_term s w
  have l := plug_term w (render_term f (bind_term s l_term))
  have r := plug_term w (render_term f (bind_term s r_term))
  have B := deny_term (aterm g r) C_term
  have D := pos_term (aterm g l) (deny_term r (pos_term g
    (pos_term (neg_term r) (pos_term (conj_term g (neg_term r)) B))))
  have H := pos_term l (deny_term (neg_term l) (deny_term (conj_term g (neg_term l)) D))
  exact pairTerm f (pairTerm (ext_term v_term s w H 5) H)

theorem ex_term : Term (call (M:=M) exJob) := by
  have s := wordTerm 1 (fst_term (M:=M))
  have f := wordTerm 2 (fst_term (M:=M))
  have u := render_term f (bind_term s l_term)
  have v := render_term f (bind_term s r_term)
  have B := deny_term (uni_term s u) C_term
  have w := issue_term s B
  have g := guard_term s w
  have l := plug_term w u
  have r := plug_term w v
  have X := conj_term g l
  have Y := conj_term g r
  have D := pos_term g (pos_term l (pos_term X (deny_term (neg_term X) B)))
  have H := deny_term r (deny_term Y (pos_term (neg_term Y) (pos_term (uni_term s v) D)))
  exact pairTerm f (pairTerm (ext_term v_term s w H 4) H)

#print axioms all_term
#print axioms ex_term
end StockSponsor.PRA.Delayed.Covariance
