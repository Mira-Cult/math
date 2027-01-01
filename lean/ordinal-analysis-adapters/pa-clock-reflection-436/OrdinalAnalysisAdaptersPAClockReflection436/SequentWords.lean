import OrdinalAnalysisAdaptersPAClockReflection436.SignedSequents
import PRALogic.ModelAutomation.ParametricRow
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Course Aperture.PRA.Packed.Rows
open Aperture.PRA.Packed.Course.ParamRow
open OrdinalProperties.Goodstein.Model BeeperPA.Ordinal.Coding.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
/-- Actual structural deletion of all equal occurrences, preserving
remaining order and multiplicity. Sequent union is concatenation; no
choice of a canonical order is needed for local inference. -/
def deleteStep : PR 3 :=
  let i:=PR.proj (1:Fin 3)
  let a:=hd i
  let r:=tl i
  let v:=lookupPrev (.proj 2) i r
  chooseZero i .zero (eqIf a (.proj 0) v (inc (pair a v)))
def deletePR : PR 2:=paramCoursePR deleteStep
def deleteM (p w:M):M:=at2 deletePR w p
theorem deleteZero (p:M):deleteM p Z=Z := by
  unfold deleteM deletePR
  rw [paramCourseExact]
  unfold at3 deleteStep
  rw [chooseE,Equations.proj]
  change cond Z _ _=Z
  rw [condZ,Equations.zero]
theorem deleteCons (p a w:M):deleteM p (consN a w)=if a=p then deleteM p w else consN a (deleteM p w) := by
  change at2 (paramCoursePR deleteStep) (consN a w) p=_
  rw [paramCourseExact]
  let i:=consN a w
  let v:=push p (push i (push (at2 (paramTablePR deleteStep) i p) Fin.elim0))
  have v1:v 1=i:=rfl
  have v2:v 2=at2 (paramTablePR deleteStep) i p:=rfl
  change eval deleteStep v=_
  unfold deleteStep
  rw [chooseE,Equations.proj,v1,condNZ (show i≠Z from Equations.nz _),eqIfE']
  have he:eval (hd (.proj (1:Fin 3))) v=a:=by rw [headE,Equations.proj,v1,headCons]
  have hr:eval (tl (.proj (1:Fin 3))) v=w:=by rw [tailE,Equations.proj,v1,tailCons]
  have hh:eval (lookupPrev (.proj 2) (.proj 1) (tl (.proj 1))) v=deleteM p w:=by
    rw [paramLookup _ _ _ _ deleteStep p]
    · rw [hr];rfl
    · rw [Equations.proj,Equations.proj,v1,v2]
    · rw [hr,Equations.proj,v1];exact consGrows _ _
  rw [he,hh,incE,pairE,he,hh,Equations.proj]
  rfl
/-- Resource literal roster `0 notin N,...,m notin N` in reverse numeric
order. It uses the same literal absent tag and packed sequent list. -/
def absentRangePR : PR 1:=.recN (inc (pair (absentPR .zero) .zero))
  (inc (pair (absentPR (inc (.proj 1))) (.proj 0)))
def absentRangeM (m:M):M:=at1 absentRangePR m
theorem absentRangeZero :absentRangeM (Z:M)=consN (pairN (lit 3) Z) Z := by
  unfold absentRangeM at1 absentRangePR
  rw [Equations.recZ,incE,pairE,absentPR,pairE,constE,Equations.zero];rfl
theorem absentRangeSucc (m:M):absentRangeM (S m)=consN (pairN (lit 3) (S m)) (absentRangeM m) := by
  unfold absentRangeM at1 absentRangePR
  rw [Equations.recS,incE,pairE,absentPR,pairE,constE,incE,Equations.proj,Equations.proj];rfl
#print axioms deleteCons
#print axioms absentRangeSucc
end PALogic.Spec.PA.Signed
