import ArithmeticCoding.PRCourse
import PRALogic.ModelAutomation.PackedRows

/-! Course-of-values primitive recursion in arbitrary PRA models. -/
namespace FiniteTrace.PRCourse
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
variable {M : Type} [Ops M] [Model M]

def tableM (f : PR 2) (n : M) := at1 (table f) n
def courseM (f : PR 2) (n : M) := at1 (course f) n

theorem tableZeroM (f : PR 2) : tableM f (Z:M)=Z := by
  unfold tableM at1 table
  rw [Equations.recZ,Equations.zero]

theorem tableSuccM (f : PR 2) (n : M) :
    tableM f (S n)=consN (at2 f n (tableM f n)) (tableM f n) := by
  unfold tableM at1 table
  rw [Equations.recS,incE,pairE,twoE,Equations.proj,Equations.proj]
  rfl

theorem courseEqM (f : PR 2) (n : M) :
    courseM f n=at2 f n (tableM f n) := by
  unfold courseM at1 course
  rw [headE,oneE,incE,Equations.proj]
  change head (tableM f (S n))=_
  rw [tableSuccM,headCons]

theorem tableDropM (f : PR 2) (n i : M) (h : i≤ₚ n) :
    drop i (tableM f n)=tableM f (n⊖ₚ i) := by
  revert h
  refine Model.induction (fun i => i≤ₚ n → drop i (tableM f n)=tableM f (n⊖ₚ i)) (by unfold tableM;pra_matrix) ?_ ?_ i
  · intro _
    rw [dropZ,subZ]
  · intro j ih h
    rw [dropS,ih (leTrans (leStep _) h),ltDiff h,tableSuccM,tailCons]

theorem tableSlotM (f : PR 2) (n i : M) (h : i<ₚ n) :
    slot i (tableM f n)=courseM f (n⊖ₚ S i) := by
  unfold slot
  rw [tableDropM f n i (leTrans (leStep _) h),ltDiff h,tableSuccM,headCons,courseEqM]

theorem prevCorrectM (f : PR 2) (j : PR 2) (n : M)
    (h : at2 j n (tableM f n) <ₚ n) :
    at2 (prev j) n (tableM f n)=courseM f (at2 j n (tableM f n)) := by
  unfold prev at2
  rw [headE,twoE,subE,oneE,predE,Equations.proj,Equations.proj,iterE]
  change slot (P n ⊖ₚ at2 j n (tableM f n)) (tableM f n)=_
  have hn : n≠Z := fun e => noSuccZ _ (e ▸ h)
  have e : P n ⊖ₚ at2 j n (tableM f n)=n⊖ₚ S (at2 j n (tableM f n)) := by
    rw [←pos hn,subSS,predS]
  rw [e,tableSlotM f n _ (reflectLt h),reflectTwice h]
  rfl

#print axioms prevCorrectM
end FiniteTrace.PRCourse

