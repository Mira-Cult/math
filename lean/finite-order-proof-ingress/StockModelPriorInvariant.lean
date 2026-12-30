import StockModelInferTableAt
import StockPRABoundedFold

/-! Uniform finite-row validity induction in arbitrary PRA models.
The checker audits a *prefix of the actual before-table*, not a guessed
success result, and can query only strictly earlier numeric rows. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelPriorInvariant
open Bridge Code
open StockIndexedUnifiedPRScaffold (tailPR)
open StockWordFields (tail_model)
open StockBoundedFold (out scan out_cons)
open StockModelInferTableAt (rows result table_succ suffix_rows)
variable {M : Type} [Ops M] [Model M]

theorem out_tail_le (score : PR 1) (w : M) : out score (tail w) ≤ₚ out score w := by
  by_cases z : w = Z
  · rw [z,StockPairRaw.tail_zero]
    exact leR _
  · have p := out_cons score (head w) (tail w)
    rw [StockPairRaw.cons_eta w z] at p
    rw [p]
    exact leParts' _ _

theorem out_after_drop (score : PR 1) (w i : M) :
    out score (run tailPR i w) ≤ₚ out score w := by
  refine Model.induction (fun j => out score (run tailPR j w) ≤ₚ out score w) ?_ ?_ ?_ i
  · unfold out run LEq
    pra_matrix
  · rw [runZ]
    exact leR _
  · intro j h
    rw [runS,tail_model]
    exact leTrans (out_tail_le _ _) h

theorem earlier_score (f : PR 3) (score : PR 1) (cfg i j : M) (lower : S j ≤ₚ i) :
    at1 score (result f cfg j) ≤ₚ out score (rows f cfg i) := by
  have a : at1 score (result f cfg j) ≤ₚ out score (rows f cfg (S j)) := by
    rw [table_succ,out_cons]
    exact leParts _ _
  have b := out_after_drop score (rows f cfg i) (i ⊖ₚ S j)
  have e := suffix_rows f cfg (S j) (i ⊖ₚ S j)
  rw [invSub _ _ lower] at e
  rw [e] at b
  exact leTrans a b

structure Local (f : PR 3) (score : PR 1) (cfg : M) : Prop where
  next : ∀ i : M,
    (∀ j : M, S j ≤ₚ i → at1 score (result f cfg j) = Z) →
    at1 score (result f cfg i) = Z

theorem audit_zero (f : PR 3) (score : PR 1) (cfg : M) (check : Local f score cfg) (i : M) :
    out score (rows f cfg i) = Z := by
  refine Model.induction (fun n => out score (rows f cfg n) = Z) ?_ ?_ ?_ i
  · unfold out rows
    pra_matrix
  · have q : rows f cfg (Z : M) = Z := by
      unfold rows at2 StockIndexedUnifiedPRTableAt.tableAt
      rw [Equations.recZ,Equations.zero]
    rw [q]
    unfold out scan
    rw [runZ,sndPair]
  · intro j h
    have more : at1 score (result f cfg j) = Z := check.next j (fun a below => by
      have q := earlier_score f score cfg j a below
      rw [h] at q
      have w := invSub _ _ q
      rw [subZero,addZ] at w
      exact w)
    rw [table_succ,out_cons,more,h,addZ]

theorem every_row (f : PR 3) (score : PR 1) (cfg : M) (check : Local f score cfg) (i : M) :
    at1 score (result f cfg i) = Z := by
  have q := earlier_score f score cfg (S i) i (leR _)
  rw [audit_zero f score cfg check] at q
  have r := invSub _ _ q
  rw [subZero,addZ] at r
  exact r

#print axioms every_row
end Aperture.PRA.StockModelPriorInvariant
