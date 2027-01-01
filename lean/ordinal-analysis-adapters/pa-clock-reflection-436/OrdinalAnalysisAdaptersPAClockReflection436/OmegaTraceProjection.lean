import OrdinalAnalysisAdaptersPAClockReflection436.FixedFundTrace
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
namespace Aperture.PRA.LiteralDiagonal.Model
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Rows Aperture.PRA.Packed.Course
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

theorem headFund (w n:M):
    head (fundM w n)=if tail w=Z then fundM (head w) n else head w := by
  rcases splitWord w with h|⟨e,r,h⟩
  · rw [h,fundZero,head,predZ,fstZ,tail,predZ,sndZ,ite_eq_left rfl,fundZero]
  · rw [h,headCons,tailCons,fundCons]
    by_cases rz:r=Z
    · rw [ite_eq_left rz,ite_eq_left rz]
      by_cases ez:e=Z
      · rw [ite_eq_left ez,ez,fundZero,head,predZ,fstZ]
      · rw [ite_eq_right ez]
        by_cases s:succM e n=Z
        · rw [ite_eq_left s,headCons]
        · rw [ite_eq_right s,copiesHead]
    · rw [ite_eq_right rz,headCons,ite_eq_right rz]

/-- Count genuine head-exponent steps in a fixed-parameter
fundamental-sequence orbit. This is a numerical primitive-recursive
projection of a supplied parent trajectory, not a total termination
algorithm. -/
def headCountPR :PR 3:=.recN .zero
  (chooseZero
    (tl (three fundIterPR (.proj 1) (inc (pair (.proj 2) .zero)) (.proj 3)))
    (inc (.proj 0)) (.proj 0))
def headCount (t a n:M):M:=at3 headCountPR t a n
theorem headCountZero (a n:M):headCount Z a n=Z := by
  unfold headCount at3 headCountPR;rw [Equations.recZ,Equations.zero]
theorem headCountSucc (t a n:M):headCount (S t) a n=
    if tail (fundIter t (consN a Z) n)=Z then S (headCount t a n) else headCount t a n := by
  unfold headCount at3 headCountPR
  simp only [Equations.recS,chooseE,tailE,threeE,Equations.proj,incE,pairE,Equations.zero]
  change cond (tail (fundIter t (consN a Z) n)) (S (headCount t a n)) (headCount t a n)=_
  by_cases h:tail (fundIter t (consN a Z) n)=Z
  · rw [h,condZ,ite_eq_left rfl];rfl
  · rw [condNZ h,ite_eq_right h];rfl
theorem headCountBound (t a n:M):headCount t a n≤ₚt := by
  apply Model.induction (fun t=>headCount t a n≤ₚt) (by unfold headCount;pra_matrix)
  · rw [headCountZero];exact leR _
  · intro i ih
    rw [headCountSucc]
    split
    · exact leSucc ih
    · exact leTrans ih (leStep _)
theorem headCountExact (t a n:M):
    head (fundIter t (consN a Z) n)=fundIter (headCount t a n) a n := by
  apply Model.induction (fun t=>head (fundIter t (consN a Z) n)=fundIter (headCount t a n) a n)
    (by unfold head fundIter headCount consN;pra_matrix)
  · rw [fundIterZero,headCons,headCountZero,fundIterZero]
  · intro i ih
    rw [fundIterSucc,headFund,headCountSucc]
    by_cases h:tail (fundIter i (consN a Z) n)=Z
    · rw [ite_eq_left h,ite_eq_left h,ih,fundIterSucc]
    · rw [ite_eq_right h,ite_eq_right h,ih]
theorem terminalOmegaProjects (t a n:M)(h:fundIter t (consN a Z) n=Z):
    headCount t a n≤ₚt∧fundIter (headCount t a n) a n=Z := by
  refine ⟨headCountBound _ _ _,?_⟩
  have e:=headCountExact t a n
  rw [h,head,predZ,fstZ] at e
  exact e.symm
#print axioms terminalOmegaProjects
end Aperture.PRA.LiteralDiagonal.Model
