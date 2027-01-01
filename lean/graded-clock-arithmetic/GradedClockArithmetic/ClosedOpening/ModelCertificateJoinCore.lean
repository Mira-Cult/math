import GradedClockArithmetic.ClosedOpening.ModelRuleRead
import GradedClockArithmetic.ModelWords

/-! Model-uniform monotonicity of the literal prior-row scanner under
packed table concatenation. The word induction uses the source
arithmetic induction schema, not external recursion on model codes. -/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.FoldModel
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open Aperture.Graded.ArrowFloor.Arithmetic Aperture.Graded.ArrowFloor.Model
open L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M] {B : Nat → M → Prop}

theorem anyNil (p : PR 2) (x : M) : at2 (Fold.anyPR p) x Z = Z := by
  rw [anyEval,runZ]
  unfold at1 liveTest
  simp only [clock_model,pra_eval,Aperture.PRA.push,Fin.cases_zero,sndPair,condZ]

theorem anyCons (p : PR 2) (x y t : M) :
    at2 (Fold.anyPR p) x (consN y t) =
      eqv (at2 p x y) O O (at2 (Fold.anyPR p) x t) := by
  by_cases hx : at2 p x y = O
  · rw [eqvHit _ _ hx]
    exact anyHead p x y t hx
  · rw [eqvMiss _ _ hx,anyEval,anyEval]
    have step : at1 (scanPR p) (pairN x (consN y t)) = pairN x t := by
      rw [scanEval,sndPair,fstPair,condNZ (show consN y t ≠ Z from Equations.nz _),
        headCons,tailCons,eqvMiss _ _ hx]
    rw [show consN y t = S (pairN y t) from rfl,Aperture.Graded.ArrowFloor.Arithmetic.runFirst]
    change at1 liveTest (run (scanPR p) (pairN y t) (at1 (scanPR p) (pairN x (consN y t)))) = _
    rw [step,pad rfl (scanStable p x t) (sndSmall _ _)]

theorem anyCat (I : FullInduction B) (p : PR 2) (x u v : M) :
    at2 (Fold.anyPR p) x (cat u v) =
      eqv (at2 (Fold.anyPR p) x u) O O (at2 (Fold.anyPR p) x v) := by
  let l : PR 3 := two (Fold.anyPR p) (.proj 1) (prCat (.proj 0) (.proj 2))
  let r : PR 3 := eqIf (two (Fold.anyPR p) (.proj 1) (.proj 0)) (constant 1)
    (constant 1) (two (Fold.anyPR p) (.proj 1) (.proj 2))
  apply I.word (eqF l r) (Aperture.Graded.ArrowFloor.Candidate.args2 x v) (p:=fun u => at2 (Fold.anyPR p) x (cat u v) =
      eqv (at2 (Fold.anyPR p) x u) O O (at2 (Fold.anyPR p) x v)) ?_ ?_ ?_ u
  · intro w
    simp only [eqModel,l,r,twoE,prCatE,eqvE,constE,Equations.proj]
    rfl
  · rw [catZero,anyNil,eqvMiss _ _ (show (Z:M) ≠ O from fun h => Equations.nz _ h.symm)]
  · intro y w ih
    rw [catPush I,anyCons,anyCons]
    by_cases yes : at2 p x y = O
    · rw [eqvHit _ _ yes,eqvHit _ _ yes,eqvHit _ _ rfl]
    · rw [eqvMiss _ _ yes,eqvMiss _ _ yes,ih]

theorem anyCatLeft (I : FullInduction B) (p : PR 2) (x u v : M)
    (h : at2 (Fold.anyPR p) x u = O) :
    at2 (Fold.anyPR p) x (cat u v) = O := by rw [anyCat I,h,eqvHit _ _ rfl]

theorem anyCatRight (I : FullInduction B) (p : PR 2) (x u v : M)
    (h : at2 (Fold.anyPR p) x v = O) :
    at2 (Fold.anyPR p) x (cat u v) = O := by
  rw [anyCat I,h]
  by_cases e : at2 (Fold.anyPR p) x u = O
  · exact eqvHit _ _ e
  · exact eqvMiss _ _ e

#print axioms anyCat
end Aperture.Graded.Port.Numerical.FoldModel
