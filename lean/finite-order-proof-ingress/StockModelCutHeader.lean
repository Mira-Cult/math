import StockCutHeaderTyped
import StockModelCutInstruction

/-! Model equations for the actual authored Cut header renderer followed
by the unchanged historical instruction. The two child View words and
translated pivot are issued by a separate checked source compiler. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelCutHeader
open Bridge Code
open StockWordFields (push_model const_model)
open StockModelCutRoles (edgePR)
open StockModelCutInstruction (execCut raw_cut)
open StockModelReturnSym (n5 n5_fields)
open StockCutHeaderTyped (headerPR)
open StockIndexedUnifiedPRTableAt (three)
open StockIndexedUnifiedPRInstruction (runInstrPR)
variable {M : Type} [Ops M] [Model M]

def at5 (p : PR 5) (a b c d e : M) := eval p (push a (push b (push c (push d (push e Fin.elim0)))))

theorem threeE {k : Nat} (f : PR 3) (a b c : PR k) (v : Fin k → M) :
    eval (three f a b c) v = at3 f (eval a v) (eval b v) (eval c v) := by
  unfold three at3
  rw [Equations.comp]
  congr 1
  funext i
  refine Fin.cases rfl ?_ i
  intro j
  refine Fin.cases rfl ?_ j
  intro x
  exact Fin.cases rfl (fun y => Fin.elim0 y) x

theorem header (F p A L R : M) :
    at5 headerPR F p A L R =
      n5 141 A (at3 edgePR F p Z) (at3 edgePR F p O) L R := by
  let v := push F (push p (push A (push L (push R Fin.elim0))))
  have e0 : v 0 = F := rfl
  have e1 : v 1 = p := rfl
  have e2 : v 2 = A := rfl
  have e3 : v 3 = L := rfl
  have e4 : v 4 = R := rfl
  change eval headerPR v = _
  unfold headerPR StockIndexedUnifiedPRRawPlay.node5 StockIndexedUnifiedPRRawLift.nodePR
  simp only [List.foldr_cons,List.foldr_nil,push_model,const_model,threeE,Equations.proj,
    Equations.zero,incE,e0,e1,e2,e3,e4]
  rfl

theorem run_original (C F g p A L R : M) :
    at3 runInstrPR C (StockStackScore.withTwo 57 F g) (at5 headerPR F p A L R) =
      execCut C (StockStackScore.withTwo 57 F g) A (at3 edgePR F p Z) (at3 edgePR F p O) L R := by
  rw [header]
  let w := n5 141 A (at3 edgePR F p Z) (at3 edgePR F p O) L R
  have f := n5_fields 141 A (at3 edgePR F p Z) (at3 edgePR F p O) L R
  change at3 runInstrPR C (StockStackScore.withTwo 57 F g) w = _
  rw [raw_cut _ _ _ f.1]
  rw [show StockWordFields.nth w 1 = A from f.2.1,
    show StockWordFields.nth w 2 = at3 edgePR F p Z from f.2.2.1,
    show StockWordFields.nth w 3 = at3 edgePR F p O from f.2.2.2.1,
    show StockWordFields.nth w 4 = L from f.2.2.2.2.1,
    show StockWordFields.nth w 5 = R from f.2.2.2.2.2]

#print axioms run_original
end Aperture.PRA.StockModelCutHeader

