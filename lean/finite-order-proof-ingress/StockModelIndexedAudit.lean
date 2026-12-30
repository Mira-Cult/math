import StockModelInferTableAt

/-! Context-sensitive quantifier-free audit of an actual primitive recursive
table. The original transition cannot read the audit accumulator; the
audit can inspect the current original root and exact row index. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelIndexedAudit
open Bridge Code
open StockIndexedUnifiedPRTableAt (three)
open StockIndexedUnifiedPRPaint (pushPR)
open StockWordFields (push_model)
open StockModelInferTableAt (at_three rows result table_succ result_at)
variable {M : Type} [Ops M] [Model M]

def step (f score : PR 3) : PR 3 :=
  let old := one first (.proj 0)
  let cost := one second (.proj 0)
  let row := three f (.proj 1) old (.proj 2)
  let bad := three score (.proj 1) row (.proj 2)
  pair (pushPR row old) (Aperture.Code.add cost bad)

def audit (f score : PR 3) : PR 2 := .recN .zero (step f score)
def total (f score : PR 3) (cfg i : M) := G (at2 (audit f score) i cfg)
def localScore (f score : PR 3) (cfg i : M) := at3 score i (result f cfg i) cfg

theorem packed (f score : PR 3) (cfg i : M) :
    let old := at2 (audit f score) i cfg
    let r := at3 f i (F old) cfg
    at2 (audit f score) (S i) cfg =
      pairN (consN r (F old)) (G old ⊕ₚ at3 score i r cfg) := by
  unfold at2 audit
  rw [Equations.recS]
  unfold step
  rw [pairE,push_model,addE]
  simp only [at_three,oneE,Equations.proj]
  rfl

theorem first_exact (f score : PR 3) (cfg i : M) :
    F (at2 (audit f score) i cfg) = rows f cfg i := by
  refine Model.induction (fun n => F (at2 (audit f score) n cfg) = rows f cfg n) ?_ ?_ ?_ i
  · unfold rows
    pra_matrix
  · unfold at2 audit rows StockIndexedUnifiedPRTableAt.tableAt
    change F (eval (PR.recN .zero (step f score)) (push Z (push cfg Fin.elim0))) =
      eval (PR.recN .zero (StockIndexedUnifiedPRTableAt.pushAt f)) (push Z (push cfg Fin.elim0))
    rw [Equations.recZ,Equations.recZ,Equations.zero,fstZ]
  · intro j h
    rw [packed,fstPair,h,table_succ,result_at]

theorem total_zero (f score : PR 3) (cfg : M) : total f score cfg Z = Z := by
  unfold total at2 audit
  rw [Equations.recZ,Equations.zero,sndZ]

theorem total_succ (f score : PR 3) (cfg i : M) :
    total f score cfg (S i) = total f score cfg i ⊕ₚ localScore f score cfg i := by
  unfold total localScore
  rw [packed,sndPair,first_exact,result_at]

theorem grows (f score : PR 3) (cfg i d : M) :
    total f score cfg i ≤ₚ total f score cfg (i ⊕ₚ d) := by
  refine Model.induction (fun x => total f score cfg i ≤ₚ total f score cfg (i ⊕ₚ x)) ?_ ?_ ?_ d
  · unfold total LEq
    pra_matrix
  · rw [addZ]
    exact leR _
  · intro j h
    rw [addS,total_succ]
    exact leTrans h (leParts _ _)

theorem earlier (f score : PR 3) (cfg i j : M) (earlier : S j ≤ₚ i) :
    localScore f score cfg j ≤ₚ total f score cfg i := by
  have a := grows f score cfg (S j) (i ⊖ₚ S j)
  rw [invSub _ _ earlier,total_succ] at a
  exact leTrans (leParts' _ _) a

theorem all_zero (f score : PR 3) (cfg : M)
    (localStep : ∀ i : M, (∀ j : M, S j ≤ₚ i → localScore f score cfg j = Z) →
      localScore f score cfg i = Z) (i : M) : total f score cfg i = Z := by
  refine Model.induction (fun j => total f score cfg j = Z) ?_ (total_zero f score cfg) ?_ i
  · unfold total
    pra_matrix
  · intro j h
    have q := localStep j (fun u lt => by
      have e := earlier f score cfg j u lt
      rw [h] at e
      change localScore f score cfg u ⊖ₚ Z = Z at e
      rw [subZ] at e
      exact e)
    rw [total_succ,h,q,addZ]

theorem every_row (f score : PR 3) (cfg : M)
    (localStep : ∀ i : M, (∀ j : M, S j ≤ₚ i → localScore f score cfg j = Z) →
      localScore f score cfg i = Z) (i : M) : localScore f score cfg i = Z := by
  have t := earlier f score cfg (S i) i (leR _)
  rw [all_zero f score cfg localStep] at t
  change localScore f score cfg i ⊖ₚ Z = Z at t
  rw [subZ] at t
  exact t

#print axioms first_exact
#print axioms every_row
end Aperture.PRA.StockModelIndexedAudit
