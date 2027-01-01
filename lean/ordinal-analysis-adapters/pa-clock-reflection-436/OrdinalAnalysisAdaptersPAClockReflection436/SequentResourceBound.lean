import OrdinalAnalysisAdaptersPAClockReflection436.SequentWords
import OrdinalAnalysisAdaptersPAClockReflection436.CNFNormModel
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Course Aperture.PRA.Packed.Rows
open Aperture.PRA.LiteralDiagonal.Model
open OrdinalProperties.Goodstein.Model BeeperPA.Ordinal.Coding.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
/-- Freund's k(Γ): the maximum of 1 and all negative resource
membership indices. Positive and arithmetic literals do not affect it. -/
def resourceStep : PR 3 :=
  let w:=PR.proj (1:Fin 3)
  let a:=hd w
  let r:=tl w
  let v:=lookupPrev (.proj 2) w r
  chooseZero w (constant 1)
    (eqIf (one first a) (constant 3) (normMaxPR (one second a) v) v)
def resourceBoundPR : PR 1:=two (paramCoursePR resourceStep) (.proj 0) .zero
def resourceBound (w:M):M:=at1 resourceBoundPR w
theorem resourceCourse (w:M):resourceBound w=at2 (paramCoursePR resourceStep) w Z := by
  unfold resourceBound resourceBoundPR at1
  rw [twoE,Equations.proj,Equations.zero];rfl
theorem resourceZero :resourceBound (Z:M)=O := by
  rw [resourceCourse,paramCourseExact]
  unfold at3 resourceStep
  rw [chooseE,Equations.proj];change cond Z _ _=O
  rw [condZ,constE];rfl
theorem resourceCons (a r:M):resourceBound (consN a r)=
    if F a=lit 3 then normMax (G a) (resourceBound r) else resourceBound r := by
  rw [resourceCourse,paramCourseExact]
  let w:=consN a r
  let v:=push (Z:M) (push w (push (at2 (paramTablePR resourceStep) w Z) Fin.elim0))
  have v1:v 1=w:=rfl
  have v2:v 2=at2 (paramTablePR resourceStep) w Z:=rfl
  change eval resourceStep v=_
  unfold resourceStep
  rw [chooseE,Equations.proj,v1,condNZ (show w≠Z from Equations.nz _)]
  have hv:eval (lookupPrev (.proj 2) (.proj 1) (tl (.proj 1))) v=resourceBound r:=by
    rw [paramLookup _ _ _ _ resourceStep Z]
    · rw [tailE,Equations.proj,v1,tailCons,resourceCourse]
    · rw [Equations.proj,Equations.proj,v1,v2]
    · rw [tailE,Equations.proj,v1,tailCons];exact consGrows _ _
  rw [eqIfE',oneE,constE,fE,headE,Equations.proj,v1,headCons,normMaxExact,oneE,gE,headE,Equations.proj,v1,headCons,hv]
#print axioms resourceCons
end PALogic.Spec.PA.Signed
