import PRALogic.ModelAutomation.IndexedCourse
import ArithmeticCoding.WordIndex

/-! Model-generic exact equations for the shared literal word fields used
by the original PA syntax and proof constructors. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.Packed.WordIndex
open Aperture.Bridge Aperture.Code Course
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M]

@[pra_eval] theorem wordGetE (i w : M) :
    at2 wordGetDPR i w = head (run tails i w) := by
  unfold wordGetDPR at2
  rw [headE,twoE,Equations.proj,Equations.proj]
  rfl

@[pra_eval] theorem getZero (a w : M) : at2 wordGetDPR Z (consN a w)=a := by
  rw [wordGetE,runZ,headCons]

@[pra_eval] theorem getSucc (i a w : M) :
    at2 wordGetDPR (S i) (consN a w)=at2 wordGetDPR i w := by
  rw [wordGetE,wordGetE]
  exact Rows.slotS i a w

@[pra_eval] theorem lengthZero : at1 wordLengthPR (Z : M)=Z := by
  rw [wordLengthPR,courseExact]
  unfold at2 lengthStep
  rw [chooseE,Equations.proj]
  change cond Z _ _ = Z
  rw [condZ,Equations.zero]

@[pra_eval] theorem lengthCons (a w : M) :
    at1 wordLengthPR (consN a w)=S (at1 wordLengthPR w) := by
  unfold wordLengthPR
  rw [courseExact]
  let v := push (consN a w) (push (at1 (tablePR lengthStep) (consN a w)) Fin.elim0)
  have v0 : v 0=consN a w := rfl
  have v1 : v 1=at1 (tablePR lengthStep) (consN a w) := rfl
  change Aperture.PRA.eval lengthStep v=S (at1 (coursePR lengthStep) w)
  unfold lengthStep
  have hn : consN a w ≠ Z := Equations.nz _
  rw [chooseE,Equations.proj,v0,condNZ hn,incE]
  rw [lookupValue (.proj 1) (.proj 0) (tl (.proj 0)) v lengthStep]
  · rw [tailE,Equations.proj,v0,tailCons]
    rfl
  · rw [Equations.proj,Equations.proj,v0,v1]
  · rw [tailE,Equations.proj,v0,tailCons]
    exact consGrows a w

#print axioms getSucc
#print axioms lengthCons
end Aperture.PRA.Packed.WordIndex
