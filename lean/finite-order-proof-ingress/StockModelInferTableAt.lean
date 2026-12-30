import StockModelReverseHeap
import StockModelCutRoutes
import SourceProofTransport.Indexed.StockIndexedSourcePRInferRoot

/-! Exact bounded prior view of the historical context-indexed inference
table, with a model-valued (possibly nonstandard) root parameter. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelInferTableAt
open Bridge Code
open StockWordFields (push_model)
open StockRawAppend (tail_remove)
open StockActualTable (prior_model)
open StockIndexedUnifiedPRScaffold (tailPR)
open StockIndexedUnifiedPRTableAt (tableAt appendAt pushAt three)
open StockIndexedUnifiedPRTable (priorPR)
open StockIndexedSourcePRInferRoot (inferenceStep childWord)
open StockModelReverseHeap (child order child_earlier)
open StockIndexedSourcePRRoute (stateChildPR)
variable {M : Type} [Ops M] [Model M]

def rows (f : PR 3) (cfg i : M) : M := at2 (tableAt f) i cfg
def result (f : PR 3) (cfg i : M) : M := at2 (appendAt f) i cfg

theorem at_three {k : Nat} (f : PR 3) (a b c : PR k) (v : Fin k → M) :
    eval (three f a b c) v = at3 f (eval a v) (eval b v) (eval c v) := by
  unfold three at3
  rw [Equations.comp]
  congr 1
  funext j
  refine Fin.cases rfl ?_ j
  intro b
  refine Fin.cases rfl ?_ b
  intro c
  exact Fin.cases rfl (fun q => Fin.elim0 q) c

theorem result_at (f : PR 3) (cfg i : M) : result f cfg i = at3 f i (rows f cfg i) cfg := by
  unfold result rows at2 appendAt
  rw [at_three,twoE,Equations.proj,Equations.proj]
  rfl

theorem table_succ (f : PR 3) (cfg i : M) :
    rows f cfg (S i) = consN (result f cfg i) (rows f cfg i) := by
  unfold rows at2 tableAt
  rw [Equations.recS,pushAt,push_model,at_three,Equations.proj,Equations.proj,Equations.proj]
  rw [result_at]
  rfl

theorem suffix_rows (f : PR 3) (cfg i k : M) :
    run tailPR k (rows f cfg (i ⊕ₚ k)) = rows f cfg i := by
  refine Model.induction (fun j => run tailPR j (rows f cfg (i ⊕ₚ j)) = rows f cfg i) ?_ ?_ ?_ k
  · unfold rows run
    pra_matrix
  · rw [addZ,runZ]
  · intro j h
    rw [addS,table_succ,tail_remove,h]

theorem earlier (f : PR 3) (cfg i a : M) (lt : S a ≤ₚ i) :
    head (run tailPR (i ⊖ₚ S a) (rows f cfg i)) = result f cfg a := by
  have q := suffix_rows f cfg (S a) (i ⊖ₚ S a)
  rw [invSub _ _ lt] at q
  rw [q,table_succ,headCons]

/-- The real childWord operator reads the *earlier actual row* at its
strict child heap index. The source condition is the successful actual
stateChild call, not a presumed semantic value of a child row. -/
theorem child_word {k : Nat} (v : Fin k → M) (cfg : M) (o cap j old table a : PR k)
    (t : eval table v = rows inferenceStep cfg (eval o v))
    (ord : eval o v = order (eval cap v) (eval j v)) (pos : eval j v ≠ Z)
    (bound : S (child (eval j v) (eval a v)) ≤ₚ eval cap v)
    (step : at2 stateChildPR (P (eval old v)) (eval a v) ≠ Z) :
    eval (childWord o cap j old table a) v =
      result inferenceStep cfg (order (eval cap v) (child (eval j v) (eval a v))) := by
  unfold childWord
  rw [chooseE,twoE,oneE]
  change cond (at2 stateChildPR (P (eval old v)) (eval a v)) _ _ = _
  rw [condNZ step,prior_model,subE,incE,addE,addE,t,ord]
  change head (run tailPR (order (eval cap v) (eval j v) ⊖ₚ
    S (order (eval cap v) (child (eval j v) (eval a v))))
    (rows inferenceStep cfg (order (eval cap v) (eval j v)))) = _
  exact earlier _ _ _ _ (child_earlier _ _ _ pos bound)

#print axioms child_word
end Aperture.PRA.StockModelInferTableAt
