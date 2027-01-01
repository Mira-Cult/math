import OrdinalAnalysisAdaptersPAModel436.PALogicalSize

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

def logicalAlphaName : PR 3 := add pParam (one logicalSizePR pI)
def logicalAlphaStep : PR 3 :=
  let y := logicalAlphaName
  let sub := two formSubPR (pLook pR) (Aperture.Code.pair pL (Aperture.Code.pair .zero y))
  eqIf pK (constant 3) (Aperture.Code.pair pK (Aperture.Code.pair (pLook pL) (pLook pR)))
    (eqIf pK (constant 4) (Aperture.Code.pair pK (pLook pA))
      (eqIf pK (constant 5) (Aperture.Code.pair pK (Aperture.Code.pair y sub)) pI))
def logicalAlphaRawPR : PR 2 := paramCoursePR logicalAlphaStep

theorem logicalAlphaNameEval (s : PR 3) (n o : M) : eval logicalAlphaName (pRow s n o)=o ⊕ₚ at1 logicalSizePR n := by
  rw [logicalAlphaName,addE,oneE,rowI,rowParam]

theorem logicalAlphaEval (n o : M) : at2 logicalAlphaRawPR n o=eval logicalAlphaStep (pRow logicalAlphaStep n o) := by
  rw [logicalAlphaRawPR,paramCourseExact];rfl

theorem logicalAlphaAtom (k : Nat) (a b o : M) (h : k=0 ∨ k=1) :
    at2 logicalAlphaRawPR (pairN (lit k) (pairN a b)) o=pairN (lit k) (pairN a b) := by
  rcases h with rfl|rfl <;> rw [logicalAlphaEval] <;> unfold logicalAlphaStep <;>
    simp only [eqIfE',rowPK,constE,litEqM,show ¬(0:Nat)=3 by decide,show ¬(0:Nat)=4 by decide,
      show ¬(0:Nat)=5 by decide,show ¬(1:Nat)=3 by decide,show ¬(1:Nat)=4 by decide,
      show ¬(1:Nat)=5 by decide,ite_false,rowI]

theorem logicalAlphaImp (a b o : M) :
    at2 logicalAlphaRawPR (pairN (lit 3) (pairN a b)) o =
      pairN (lit 3) (pairN (at2 logicalAlphaRawPR a o) (at2 logicalAlphaRawPR b o)) := by
  rw [logicalAlphaEval]; unfold logicalAlphaStep
  simp only [eqIfE',rowPK,constE,litEqM,ite_true,pairE]
  rw [paramLookL _ _ _ _ _ (litNZ 3 (by decide)),paramLookR _ _ _ _ _ (litNZ 3 (by decide))];rfl

theorem logicalAlphaNeg (a o : M) :
    at2 logicalAlphaRawPR (pairN (lit 4) a) o=pairN (lit 4) (at2 logicalAlphaRawPR a o) := by
  rw [logicalAlphaEval];unfold logicalAlphaStep
  simp only [eqIfE',rowPK,constE,litEqM,show ¬(4:Nat)=3 by decide,ite_false,ite_true,pairE]
  rw [paramLookA _ _ _ _ (litNZ 4 (by decide))];rfl

theorem logicalAlphaAll (x a o : M) :
    at2 logicalAlphaRawPR (pairN (lit 5) (pairN x a)) o=
    let y := o ⊕ₚ at1 logicalSizePR (pairN (lit 5) (pairN x a))
    pairN (lit 5) (pairN y (at2 formSubPR (at2 logicalAlphaRawPR a o) (pairN x (pairN Z y)))) := by
  rw [logicalAlphaEval];unfold logicalAlphaStep
  simp only [eqIfE',rowPK,constE,litEqM,show ¬(5:Nat)=3 by decide,show ¬(5:Nat)=4 by decide,
    ite_false,ite_true,pairE,twoE,rowPL,Equations.zero,logicalAlphaNameEval]
  rw [paramLookR _ _ _ _ _ (litNZ 5 (by decide))];rfl

#print axioms logicalAlphaAll
end PALogic.Spec.PA.NumericSyntax.Model
