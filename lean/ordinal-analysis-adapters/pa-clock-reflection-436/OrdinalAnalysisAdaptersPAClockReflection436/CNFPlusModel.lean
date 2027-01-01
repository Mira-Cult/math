import OrdinalAnalysisAdaptersPAClockReflection436.CNFNormModel
import PRALogic.ModelAutomation.ParametricRow
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace Aperture.PRA.LiteralDiagonal.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course Aperture.PRA.Packed.Rows
open Aperture.PRA.Packed.Course.ParamRow
open Aperture.Bridge Aperture.Code
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model
open OrdinalProperties.Goodstein.Coded OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
/-- Ordinary normalized CNF addition, retaining the prefix of the left
operand whose exponents are no smaller than the right leading exponent.
Separate from literal concatenation, used for meshing prefixes. -/
def plusStep : PR 3 :=
  let b:=PR.proj (0:Fin 3)
  let a:=PR.proj (1:Fin 3)
  let e:=hd a
  let r:=tl a
  chooseZero b a (chooseZero a b
    (chooseZero (two rawLess e (hd b))
      (inc (pair e (lookupPrev (.proj 2) a r))) b))
def plusPR : PR 2:=paramCoursePR plusStep
def plusM (a b:M):M:=at2 plusPR a b
theorem plusZeroRight (a:M):plusM a Z=a := by
  unfold plusM plusPR;rw [paramCourseExact]
  unfold at3 plusStep
  rw [chooseE,Equations.proj];change cond Z _ _=_
  rw [condZ,Equations.proj];rfl
theorem plusZeroLeft (b:M):plusM Z b=b := by
  unfold plusM plusPR;rw [paramCourseExact]
  unfold at3 plusStep
  rw [chooseE,Equations.proj]
  change cond b _ _=_
  by_cases bz:b=Z
  · rw [bz,condZ,Equations.proj];rfl
  · rw [condNZ bz,chooseE,Equations.proj];change cond Z _ _=_
    rw [condZ,Equations.proj];rfl
theorem plusCons (e r b:M)(hb:b≠Z):
    plusM (consN e r) b=if lessM e (head b)=Z then consN e (plusM r b) else b := by
  change at2 (paramCoursePR plusStep) (consN e r) b=_
  rw [paramCourseExact]
  let a:=consN e r
  let v:=push b (push a (push (at2 (paramTablePR plusStep) a b) Fin.elim0))
  have v0:v 0=b:=rfl
  have v1:v 1=a:=rfl
  have v2:v 2=at2 (paramTablePR plusStep) a b:=rfl
  change eval plusStep v=_
  unfold plusStep
  rw [chooseE,Equations.proj,v0,condNZ hb,chooseE,Equations.proj,v1,condNZ (show a≠Z from Equations.nz _),chooseE,twoE,headE,headE,Equations.proj,Equations.proj,v0,v1,headCons]
  change cond (lessM e (head b)) _ _=_
  have ev:eval (lookupPrev (.proj 2) (.proj 1) (tl (.proj 1))) v=plusM r b:=by
    rw [paramLookup _ _ _ _ plusStep b]
    · rw [tailE,Equations.proj,v1,tailCons];rfl
    · rw [Equations.proj,Equations.proj,v1,v2]
    · rw [tailE,Equations.proj,v1,tailCons];exact consGrows _ _
  by_cases h:lessM e (head b)=Z
  · rw [ite_eq_left h,h,condZ,incE,pairE,headE,Equations.proj,v1,headCons,ev];rfl
  · rw [ite_eq_right h,condNZ h]
#print axioms plusCons
end Aperture.PRA.LiteralDiagonal.Model
