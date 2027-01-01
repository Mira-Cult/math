import OrdinalAnalysisAdaptersPAClockReflection436.CNFReplaceModel

/-! Reverse the literal stack's least-first exponent sequence into the
greatest-first CNF rank list. All operations are explicit PR syntax. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace Aperture.PRA.LiteralDiagonal.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course Aperture.PRA.Packed.Rows
open Aperture.Bridge Aperture.Code
open BeeperPA.Ordinal.Coding.Model
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

def reverseStep : PR 3 := chooseZero (.proj 1) .zero
  (two appendPR (lookupPrev (.proj 2) (.proj 1) (tl (.proj 1))) (inc (pair (hd (.proj 1)) .zero)))
def reversePR : PR 1 := two (paramCoursePR reverseStep) (.proj 0) .zero
def reverseM (w : M) := at1 reversePR w

theorem reverseCourse (w : M) : reverseM w=at2 (paramCoursePR reverseStep) w Z := by
  unfold reverseM reversePR at1
  rw [twoE,Equations.proj,Equations.zero]
  rfl

theorem reverseZero : reverseM (Z:M)=Z := by
  rw [reverseCourse,paramCourseExact]
  unfold at3 reverseStep
  rw [chooseE,Equations.proj];change cond Z _ _=Z
  rw [condZ,Equations.zero]

theorem reverseCons (e r : M) : reverseM (consN e r)=appendM (reverseM r) (consN e Z) := by
  rw [reverseCourse,paramCourseExact,reverseCourse]
  let v := push (Z:M) (push (consN e r) (push (at2 (paramTablePR reverseStep) (consN e r) Z) Fin.elim0))
  have v1 : v 1=consN e r := rfl
  have v2 : v 2=at2 (paramTablePR reverseStep) (consN e r) Z := rfl
  change Aperture.PRA.eval reverseStep v=_
  unfold reverseStep
  rw [chooseE,Equations.proj,v1,condNZ (show consN e r≠Z from Equations.nz _),twoE]
  rw [paramLookup (.proj 2) (.proj 1) (tl (.proj 1)) v reverseStep Z]
  · rw [tailE,Equations.proj,v1,tailCons,incE,pairE,headE,Equations.proj,v1,headCons,Equations.zero];rfl
  · rw [Equations.proj,Equations.proj,v1,v2]
  · rw [tailE,Equations.proj,v1,tailCons];exact consGrows e r

theorem copiesSnoc (n a : M) : appendM (copiesM n a Z) (consN a Z)=copiesM (S n) a Z := by
  apply Model.induction (fun n=>appendM (copiesM n a Z) (consN a Z)=copiesM (S n) a Z)
    (by unfold appendM copiesM;pra_matrix)
  · rw [copiesZero,appendZero,copiesSucc,copiesZero]
  · intro i ih;rw [copiesSucc,appendCons,ih,← copiesSucc]

theorem reverseCopies (n a r : M) :
    reverseM (copiesM n a r)=appendM (reverseM r) (copiesM n a Z) := by
  apply Model.induction (fun n=>reverseM (copiesM n a r)=appendM (reverseM r) (copiesM n a Z))
    (by unfold reverseM appendM copiesM;pra_matrix)
  · rw [copiesZero,copiesZero,appendRightZero]
  · intro i ih
    rw [copiesSucc,reverseCons,ih,appendAssoc,copiesSnoc]

#print axioms reverseCons
#print axioms reverseCopies
end Aperture.PRA.LiteralDiagonal.Model
