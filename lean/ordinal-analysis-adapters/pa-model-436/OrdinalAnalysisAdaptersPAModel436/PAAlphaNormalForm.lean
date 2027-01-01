import OrdinalAnalysisAdaptersPAModel436.PAAlphaGuarded

/-! Bottom-up numeric alpha normalization. Bound variables are chosen
from the common new namespace, indexed by literal formula height.
This code does not search for a proof. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace PALogic.Spec.PA.NumericSyntax.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course
open Aperture.Bridge Aperture.Code
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
attribute [local simp] oneE twoE fE gE fstPair sndPair constE Equations.proj Equations.zero chooseE incE condZ pairE rowParam rowI rowPK rowPA rowPL rowPR

def alphaName : PR 3 := add pParam (one formHeightPR pI)
def alphaStep : PR 3 :=
  let y := alphaName
  let sub := two formSubPR (pLook pR) (Aperture.Code.pair pL (Aperture.Code.pair .zero y))
  eqIf pK (constant 3) (Aperture.Code.pair pK (Aperture.Code.pair (pLook pL) (pLook pR)))
    (eqIf pK (constant 4) (Aperture.Code.pair pK (pLook pA))
      (eqIf pK (constant 5) (Aperture.Code.pair pK (Aperture.Code.pair y sub)) pI))
def alphaRawPR : PR 2 := paramCoursePR alphaStep

theorem alphaNameEval (s : PR 3) (n o : M) : eval alphaName (pRow s n o)=o ⊕ₚ at1 formHeightPR n := by
  rw [alphaName,addE,oneE,rowI,rowParam]

theorem alphaEval (n o : M) : at2 alphaRawPR n o=eval alphaStep (pRow alphaStep n o) := by
  rw [alphaRawPR,paramCourseExact];rfl

theorem alphaAtom (k : Nat) (a b o : M) (h : k=0 ∨ k=1) :
    at2 alphaRawPR (pairN (lit k) (pairN a b)) o=pairN (lit k) (pairN a b) := by
  rcases h with rfl|rfl <;> rw [alphaEval] <;> unfold alphaStep <;>
    simp only [eqIfE',rowPK,constE,litEqM,show ¬(0:Nat)=3 by decide,show ¬(0:Nat)=4 by decide,
      show ¬(0:Nat)=5 by decide,show ¬(1:Nat)=3 by decide,show ¬(1:Nat)=4 by decide,
      show ¬(1:Nat)=5 by decide,ite_false,rowI]

theorem alphaImp (a b o : M) :
    at2 alphaRawPR (pairN (lit 3) (pairN a b)) o =
      pairN (lit 3) (pairN (at2 alphaRawPR a o) (at2 alphaRawPR b o)) := by
  rw [alphaEval]; unfold alphaStep
  simp only [eqIfE',rowPK,constE,litEqM,ite_true,pairE]
  rw [paramLookL _ _ _ _ _ (litNZ 3 (by decide)),paramLookR _ _ _ _ _ (litNZ 3 (by decide))];rfl

theorem alphaNeg (a o : M) :
    at2 alphaRawPR (pairN (lit 4) a) o=pairN (lit 4) (at2 alphaRawPR a o) := by
  rw [alphaEval];unfold alphaStep
  simp only [eqIfE',rowPK,constE,litEqM,show ¬(4:Nat)=3 by decide,ite_false,ite_true,pairE]
  rw [paramLookA _ _ _ _ (litNZ 4 (by decide))];rfl

theorem alphaAll (x a o : M) :
    at2 alphaRawPR (pairN (lit 5) (pairN x a)) o=
    let y := o ⊕ₚ at1 formHeightPR (pairN (lit 5) (pairN x a))
    pairN (lit 5) (pairN y (at2 formSubPR (at2 alphaRawPR a o) (pairN x (pairN Z y)))) := by
  rw [alphaEval];unfold alphaStep
  simp only [eqIfE',rowPK,constE,litEqM,show ¬(5:Nat)=3 by decide,show ¬(5:Nat)=4 by decide,
    ite_false,ite_true,pairE,twoE,rowPL,Equations.zero,alphaNameEval]
  rw [paramLookR _ _ _ _ _ (litNZ 5 (by decide))];rfl

#print axioms alphaAll
end PALogic.Spec.PA.NumericSyntax.Model
