import OriginalSeedRecoder.Transport.SourceMap
import OriginalSeedRecoder.Transport.ReviewSchemas

/-! Closed descriptors for the checked axiom schemata. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]

open Graded.PrimitiveDescent Graded.PrimitiveDescent.Walk Z3Source
open Checker (comprehension extension inductionFm choiceA dataN bin)
open DescentReview.Read

def dPA (d : M) :=
  let a := deq Z
  let b := dall Z
  cond d (b (dneg a)) (eqv d O (b (b (dimp a a)))
    (eqv d (lit 2) (b a) (eqv d (lit 4) (b a) (b (b a)))))

variable (s a : E) (r : Fin 1 → M)
@[pra_eval] theorem compDE :
    eval (compD s a) r = descN (comprehension (eval s r) (eval a r)) := by
  simp only [compD,iffD,comprehension,Checker.bic,Checker.membership,pra_eval,
    descEx,descAll,descAnd,descImp,descMem,descLift]
@[pra_eval] theorem extDE :
    eval (extD s) r = descN (extension (eval s r)) := by
  simp only [extD,iffD,extension,Checker.bic,Checker.membership,Checker.equality,pra_eval,
    descAll,descAnd,descImp,descMem,descEq]
@[pra_eval] theorem indDE :
    eval (indD a) r = descN (inductionFm (eval a r)) := by
  simp only [indD,inductionFm,pra_eval,descAll,descImp,descSub,descLift] <;> rfl
@[pra_eval] theorem paDE :
    eval (arithmeticD a) r = dPA (eval a r) := by
  simp only [arithmeticD,dPA,Exec.eqvE,pra_eval]; rfl

theorem dle (x y : NumTm) :
    descN (lit (form (.eqN x y)) : M) = deq Z := by
  rw [Fm.eqN,form,litPair,litPair]; exact descEq ..
theorem dla (x : Fm) :
    descN (lit (form (.all .nat x)) : M) = dall Z (descN (lit (form x))) := by
  rw [form,litPair,litPair];exact descAll ..
theorem dln (x : Fm) :
    descN (lit (form (.neg x)) : M) = dneg (descN (lit (form x))) := by
  rw [form,litPair];exact descNeg ..
theorem dli (x y : Fm) :
    descN (lit (form (.imp x y)) : M) = dimp (descN (lit (form x))) (descN (lit (form y))) := by
  rw [form,litPair,litPair];exact descImp ..

theorem descPA (d : M) (h : dataN 29 d = d) : dPA d = descN (choiceA d) := by
  obtain ⟨i,h,e,f⟩ := Checker.choices d h
  rw [f,e]
  have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp (config := {decide:=true}) only [dPA,show O = (lit 1:M) from rfl,
      eqvLit,ite_true,ite_false,getAx,PAAxiom.formula,dla,dln,dli,dle] <;>
    simp only [lit,condZ,condS] <;> rfl

#print axioms descPA
end Aperture.PRA.Finite.Expr.Plain
