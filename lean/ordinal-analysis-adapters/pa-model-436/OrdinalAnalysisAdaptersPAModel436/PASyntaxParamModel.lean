import OrdinalAnalysisAdaptersPAModel436.PASyntaxConstructorModel
import PRALogic.ModelAutomation.ParametricRow

/-! Shared parameterized constructor readback for the exact PA syntax
substitution, free-variable and capture-tests. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace PALogic.Spec.PA.NumericSyntax.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course
open Aperture.Bridge Aperture.Code
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
attribute [local simp] oneE twoE fE gE fstPair sndPair constE Equations.proj Equations.zero chooseE incE condZ pairE

export Aperture.PRA.Packed.Course.ParamRow (litEqM litNZ pRow pParam pI pTable pK pA pL pR pX pT pLook rowParam rowI rowPK rowPA rowPL rowPR rowPX rowPT paramPrior paramLookA paramLookL paramLookR)
attribute [local simp] litEqM rowParam rowI rowPK rowPA rowPL rowPR rowPX rowPT

private def subTermStep := chooseZero pK (eqIf pX pA pT pI)
    (eqIf pK (constant 2) (Aperture.Code.pair pK (pLook pA))
      (eqIf pK (constant 3) (Aperture.Code.pair pK (Aperture.Code.pair (pLook pL) (pLook pR)))
        (eqIf pK (constant 4) (Aperture.Code.pair pK (Aperture.Code.pair (pLook pL) (pLook pR))) pI)))
private theorem subTermStepEq : subTermStep=termSubStep := rfl
private def subFormStep := let atom := Aperture.Code.pair pK (Aperture.Code.pair (two termSubPR pL pParam) (two termSubPR pR pParam))
  chooseZero pK atom
    (eqIf pK (constant 1) atom
      (eqIf pK (constant 3) (Aperture.Code.pair pK (Aperture.Code.pair (pLook pL) (pLook pR)))
        (eqIf pK (constant 4) (Aperture.Code.pair pK (pLook pA))
          (eqIf pK (constant 5) (eqIf pX pL pI (Aperture.Code.pair pK (Aperture.Code.pair pL (pLook pR)))) pI))))
private theorem subFormStepEq : subFormStep=formSubStep := rfl

private theorem termSubEval (i u : M) : at2 termSubPR i u=Aperture.PRA.eval subTermStep (pRow termSubStep i u) := by rw [termSubPR,paramCourseExact,subTermStepEq];rfl
private theorem formSubEval (i u : M) : at2 formSubPR i u=Aperture.PRA.eval subFormStep (pRow formSubStep i u) := by rw [formSubPR,paramCourseExact,subFormStepEq];rfl

theorem subVar (x y t : M) : at2 termSubPR (pairN Z y) (pairN x t)=if x=y then t else pairN Z y := by
  rw [termSubEval];unfold subTermStep
  rw [chooseE,rowPK,condZ,eqIfE',rowPX,rowPA,rowPT,rowI]

theorem subZero (u : M) : at2 termSubPR (pairN (lit 1) (Z:M)) u=pairN (lit 1) Z := by
  rw [termSubEval];unfold subTermStep
  rw [chooseE,rowPK,condNZ (litNZ 1 (by decide))]
  simp only [eqIfE',rowPK,constE,litEqM,show ¬(1:Nat)=2 by decide,show ¬(1:Nat)=3 by decide,show ¬(1:Nat)=4 by decide,ite_false,rowI]

theorem subSucc (a u : M) : at2 termSubPR (pairN (lit 2) a) u=pairN (lit 2) (at2 termSubPR a u) := by
  rw [termSubEval];unfold subTermStep
  rw [chooseE,rowPK,condNZ (litNZ 2 (by decide))]
  simp only [eqIfE',rowPK,constE,litEqM,ite_true,pairE]
  rw [paramLookA _ _ _ _ (litNZ 2 (by decide))]
  rfl

theorem subBinary (k : Nat) (a b u : M) (h : k=3 ∨ k=4) : at2 termSubPR (pairN (lit k) (pairN a b)) u=pairN (lit k) (pairN (at2 termSubPR a u) (at2 termSubPR b u)) := by
  rcases h with rfl|rfl <;> rw [termSubEval] <;> unfold subTermStep <;> rw [chooseE,rowPK,condNZ (litNZ _ (by decide))] <;>
    simp only [eqIfE',rowPK,constE,litEqM,show ¬(3:Nat)=2 by decide,show ¬(4:Nat)=2 by decide,show ¬(4:Nat)=3 by decide,ite_false,ite_true,pairE] <;>
    rw [paramLookL _ _ _ _ _ (litNZ _ (by decide)),paramLookR _ _ _ _ _ (litNZ _ (by decide))] <;> rfl

theorem subAtom (k : Nat) (a b u : M) (h : k=0 ∨ k=1) : at2 formSubPR (pairN (lit k) (pairN a b)) u=pairN (lit k) (pairN (at2 termSubPR a u) (at2 termSubPR b u)) := by
  rcases h with rfl|rfl <;> rw [formSubEval] <;> unfold subFormStep <;> rw [chooseE,rowPK]
  · rw [show (lit 0:M)=Z from rfl,condZ]
    simp
  · rw [condNZ (litNZ 1 (by decide))]
    simp only [eqIfE',rowPK,constE,litEqM,ite_true,pairE,twoE,rowPL,rowPR,rowParam]

theorem subImp (a b u : M) : at2 formSubPR (pairN (lit 3) (pairN a b)) u=pairN (lit 3) (pairN (at2 formSubPR a u) (at2 formSubPR b u)) := by
  rw [formSubEval];unfold subFormStep
  rw [chooseE,rowPK,condNZ (litNZ 3 (by decide))]
  simp only [eqIfE',rowPK,constE,litEqM,show ¬(3:Nat)=1 by decide,ite_false,ite_true,pairE]
  rw [paramLookL _ _ _ _ _ (litNZ 3 (by decide)),paramLookR _ _ _ _ _ (litNZ 3 (by decide))]
  rfl

theorem subNeg (a u : M) : at2 formSubPR (pairN (lit 4) a) u=pairN (lit 4) (at2 formSubPR a u) := by
  rw [formSubEval];unfold subFormStep
  rw [chooseE,rowPK,condNZ (litNZ 4 (by decide))]
  simp only [eqIfE',rowPK,constE,litEqM,show ¬(4:Nat)=1 by decide,show ¬(4:Nat)=3 by decide,ite_false,ite_true,pairE]
  rw [paramLookA _ _ _ _ (litNZ 4 (by decide))]
  rfl

theorem subAll (x y a t : M) : at2 formSubPR (pairN (lit 5) (pairN y a)) (pairN x t)=
    if x=y then pairN (lit 5) (pairN y a) else pairN (lit 5) (pairN y (at2 formSubPR a (pairN x t))) := by
  rw [formSubEval];unfold subFormStep
  rw [chooseE,rowPK,condNZ (litNZ 5 (by decide))]
  simp only [eqIfE',rowPK,constE,litEqM,show ¬(5:Nat)=1 by decide,show ¬(5:Nat)=3 by decide,show ¬(5:Nat)=4 by decide,ite_false,ite_true,pairE,rowPX,rowPL,rowI]
  rw [paramLookR _ _ _ _ _ (litNZ 5 (by decide))]
  rfl

#print axioms subBinary
#print axioms subAll
end PALogic.Spec.PA.NumericSyntax.Model
