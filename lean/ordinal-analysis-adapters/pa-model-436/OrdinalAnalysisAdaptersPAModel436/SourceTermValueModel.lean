import PRALogic.ModelAutomation.ParametricRow
import PALogic.NumericCheck.PATermPR
import PRALogic.ModelAutomation.StandardNumerals

/-! Exact original PA term-evaluation PR equations in every PRA model.
The term code itself may be nonstandard in the individual constructor laws. -/
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace PALogic.Spec.PA.NumericSyntax.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course Aperture.PRA.Packed.Course.ParamRow
open Aperture.Bridge Aperture.Code
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
attribute [local simp] oneE twoE fE gE fstPair sndPair constE Equations.proj Equations.zero chooseE incE condZ pairE
@[local simp] theorem evalLitEq (a b:Nat) : ((lit a:M)=lit b) ↔ a=b := ⟨litInjective _ _,fun h=>congrArg lit h⟩
private theorem litNZ' (n:Nat) (h:n≠0) : (lit n:M)≠Z := fun e=>h ((evalLitEq n 0).mp e)
private def valueStep := chooseZero pK (two wordGetDPR pA pParam)
    (eqIf pK (constant 1) .zero
      (eqIf pK (constant 2) (inc (pLook pA))
        (eqIf pK (constant 3) (add (pLook pL) (pLook pR))
          (eqIf pK (constant 4) (two mulPR (pLook pL) (pLook pR)) .zero))))
private theorem valueStepEq : valueStep=termEvalStep := rfl
private theorem termValue (i e : M) : at2 termEvalPR i e=Aperture.PRA.eval valueStep (pRow termEvalStep i e) := by
  rw [termEvalPR,paramCourseExact,valueStepEq];rfl

theorem evalVar (x e:M) : at2 termEvalPR (pairN Z x) e=at2 wordGetDPR x e := by
  rw [termValue];unfold valueStep
  rw [chooseE,rowPK,condZ,twoE,rowPA,rowParam]

theorem evalZero (e:M) : at2 termEvalPR (pairN (lit 1) Z) e=Z := by
  rw [termValue];unfold valueStep
  rw [chooseE,rowPK,condNZ (litNZ' 1 (by decide)),eqIfE',rowPK,constE,ite_eq_left rfl,Equations.zero]

theorem evalSucc (a e:M) : at2 termEvalPR (pairN (lit 2) a) e=S (at2 termEvalPR a e) := by
  rw [termValue];unfold valueStep
  rw [chooseE,rowPK,condNZ (litNZ' 2 (by decide))]
  simp only [eqIfE',rowPK,constE,evalLitEq,show ¬(2:Nat)=1 by decide,ite_false,ite_true,incE]
  rw [paramLookA _ _ _ _ (litNZ' 2 (by decide))]
  rfl

theorem evalAdd (a b e:M) : at2 termEvalPR (pairN (lit 3) (pairN a b)) e=at2 termEvalPR a e ⊕ₚ at2 termEvalPR b e := by
  rw [termValue];unfold valueStep
  rw [chooseE,rowPK,condNZ (litNZ' 3 (by decide))]
  simp only [eqIfE',rowPK,constE,evalLitEq,show ¬(3:Nat)=1 by decide,show ¬(3:Nat)=2 by decide,ite_false,ite_true,addE]
  rw [paramLookL _ _ _ _ _ (litNZ' 3 (by decide)),paramLookR _ _ _ _ _ (litNZ' 3 (by decide))]
  rfl

theorem evalMul (a b e:M) : at2 termEvalPR (pairN (lit 4) (pairN a b)) e=at2 mulPR (at2 termEvalPR a e) (at2 termEvalPR b e) := by
  rw [termValue];unfold valueStep
  rw [chooseE,rowPK,condNZ (litNZ' 4 (by decide))]
  simp only [eqIfE',rowPK,constE,evalLitEq,show ¬(4:Nat)=1 by decide,show ¬(4:Nat)=2 by decide,show ¬(4:Nat)=3 by decide,ite_false,ite_true,twoE]
  rw [paramLookL _ _ _ _ _ (litNZ' 4 (by decide)),paramLookR _ _ _ _ _ (litNZ' 4 (by decide))]
  rfl

#print axioms evalVar
#print axioms evalAdd
#print axioms evalMul
end PALogic.Spec.PA.NumericSyntax.Model
