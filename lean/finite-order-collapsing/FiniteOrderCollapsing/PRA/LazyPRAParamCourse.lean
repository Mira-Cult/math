import FiniteOrderCollapsing.PRA.LazyPRASemanticOpen
import PRALogic.ModelAutomation.PackedParamCourse
set_option linter.unusedSimpArgs false

namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
variable {M : Type} [Ops M] [Model M]

theorem modelPrevParamNode (f : PR 3) (t : Nat) (fs : List M) (i : Nat) (x p : M)
    (h : ((lit t : M)::fs)[i]?=some x) :
    at3 (PRCourse.prevParam (field i (.proj 0))) (nodeM t fs) (PRCourse.tableParamM f (nodeM t fs) p) p=PRCourse.courseParamM f x p := by
  have he : at3 (field i (.proj 0)) (nodeM t fs) (PRCourse.tableParamM f (nodeM t fs) p) p=x := by
    unfold at3
    rw [fieldE',Equations.proj]
    change fieldM i (nodeM t fs)=x
    rw [fieldNodeListM,h];rfl
  rw [PRCourse.prevParamCorrectM f (field i (.proj 0)) _ _ (by rw [he];exact packMemberLt _ _ (List.mem_of_getElem? h)),he]

#print axioms PRCourse.prevParamCorrectM
#print axioms modelPrevParamNode
end FiniteTrace.LazyNumeric

