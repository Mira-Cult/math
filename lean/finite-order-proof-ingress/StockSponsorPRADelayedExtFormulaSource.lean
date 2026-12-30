import StockSponsorPRADelayedExtRoof
import StockSponsorPRADelayedExtGrammar

/-! Literal formula bytes accepted by the original q24 clause. This is
reflection of the actual extPR; only the two authored prenex binders
are exposed, and the element sort remains an arbitrary model value. -/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed.ExtFormulaSource
open Aperture.Bridge (PR)
open Aperture.Code (inc)
open Aperture.PRA
open StockModelSourceGrammar (Parsed)
open StockD4LeafInfer (arg_eval firstArg)
open StockIndexedSourcePRInferTheory (extPR var0PR iffPR src3 litNode tmConst numConst)
open StockIndexedSourcePRNumTransform (buildNode src2)
open StockSponsor.PRA (pushE)
open StockWordFields (const_model)
open StockIndexedSourcePRScope (srcField)
variable {M : Type} [Ops M] [Model M]

def termVar (s : M) : M :=
  Aperture.PRA.cond s (node1M 0 (node1M 0 Z)) (node2M 1 (Aperture.PRA.P s) Z)

def iffWord (a b : M) : M := node2M 5 (node2M 4 a b) (node2M 4 b a)

def coreWord (s : M) : M :=
  let x := node2M 1 s O
  let y := node2M 1 s Z
  let u := termVar s
  node2M 4 (node2M 7 s (iffWord (node3M 2 s u x) (node3M 2 s u y)))
    (node3M 1 (S s) x y)

theorem source2 {k : Nat} (tag : Nat) (a b : PR k) (v : Fin k → M) :
    eval (src2 tag a b) v = node2M tag (eval a v) (eval b v) := by
  rw [src2,buildNode,incE,pairE,const_model,pushE,pushE,Equations.zero] <;> rfl

theorem source3 {k : Nat} (tag : Nat) (a b c : PR k) (v : Fin k → M) :
    eval (src3 tag a b c) v = node3M tag (eval a v) (eval b v) (eval c v) := by
  rw [src3,buildNode,incE,pairE,const_model,pushE,pushE,pushE,Equations.zero] <;> rfl

theorem term_variable {k : Nat} (s : PR k) (v : Fin k → M) :
    eval (var0PR s) v = termVar (eval s v) := by
  unfold var0PR termVar
  rw [chooseE,source2,oneE]
  change Aperture.PRA.cond (Aperture.PRA.eval s v) (Aperture.PRA.eval (tmConst _) v)
    (node2M 1 (Aperture.PRA.P (Aperture.PRA.eval s v)) (Aperture.PRA.eval .zero v)) = _
  simp only [tmConst,numConst,litNode,List.foldr_cons,List.foldr_nil,
    buildNode,incE,pairE,const_model,pushE,Equations.zero,lit_zero,node1M,consN]

theorem formula_exact {k : Nat} (s : PR k) (v : Fin k → M) :
    eval (extPR s) v =
      node2M 7 (S (eval s v)) (node2M 7 (S (eval s v)) (coreWord (eval s v))) := by
  simp only [extPR,iffPR,source2,source3,term_variable,coreWord,iffWord,
    incE,Equations.zero] <;> rfl

theorem originalSelected (p c : M) (parse : Parsed .proof p)
    (tag : Aperture.PRA.head p = lit 24) :
    let s := fieldM p 1
    ExtRoof.selectedFormula p c = node2M 7 (S s) (node2M 7 (S s) (coreWord s)) := by
  dsimp only
  unfold ExtRoof.selectedFormula
  rw [formula_exact]
  have fieldAt := arg_eval (PR.proj 0 : PR 2) (push p (push c Fin.elim0))
  rw [Equations.proj] at fieldAt
  change eval (srcField (PR.proj 0) 0) (push p (push c Fin.elim0)) = firstArg p at fieldAt
  rw [fieldAt]
  have arg : firstArg p = fieldM p 1 := by
    obtain ⟨s,eq,_⟩ := ExtGrammar.authoredPayload parse tag
    rw [eq,fieldM_cons_succ]
    unfold firstArg consN
    rw [predS,sndPair]
  rw [arg]

#print axioms originalSelected
end StockSponsor.PRA.Delayed.ExtFormulaSource
