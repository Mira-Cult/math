import PRALogic.ModelAutomation.ParametricCourse
import PRALogic.ModelAutomation.WordIndex
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.Packed.Course
open Aperture.Bridge Aperture.Code
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
/-- Pack an arbitrary fixed PR row program (index, parameter) into the
existing reversed parameterized course. -/
def rowStep (f:PR 2):PR 3:=two f (.proj 1) (.proj 0)
def rowTable (f:PR 2):PR 2:=paramTablePR (rowStep f)

theorem reverseIndex (n i:M)(hi:i<ₚ n):
    P n⊖ₚ i<ₚ n ∧ P n⊖ₚ (P n⊖ₚ i)=i := by
  obtain ⟨p,rfl⟩:=casesZS n |>.resolve_left (fun e=>noSuccZ i (e ▸ hi))
  rw [predS]
  have h: i≤ₚ p:=lePred hi
  let d:=p⊖ₚ i
  have e:i⊕ₚ d=p:=invSub _ _ h
  change d<ₚ S p ∧ p⊖ₚ d=i
  constructor
  · have hp:d≤ₚ i⊕ₚ d:=leParts' i d
    rw [e] at hp
    exact leSucc hp
  · rw [←e,cancelRight]

theorem rowAtReverse (f:PR 2)(n a i:M)(hi:i<ₚ n):
    at2 wordGetDPR (P n⊖ₚ i) (at2 (rowTable f) n a)=at2 f i a := by
  let v:=push (at2 (rowTable f) n a) (push n (push i Fin.elim0))
  have h:=paramLookup (.proj 0) (.proj 1) (.proj 2) v (rowStep f) a
    (by rw [Equations.proj,Equations.proj];rfl) (by rw [Equations.proj,Equations.proj];exact hi)
  rw [lookupExact,Equations.proj,Equations.proj,Equations.proj] at h
  change head (run tails (P n⊖ₚ i) (at2 (rowTable f) n a))=at2 (paramCoursePR (rowStep f)) i a at h
  rw [WordIndex.wordGetE,h,paramCourseExact]
  unfold rowStep
  rw [at3,twoE,Equations.proj,Equations.proj]
  rfl

theorem rowAt (f:PR 2)(n a i:M)(hi:i<ₚ n):
    at2 wordGetDPR i (at2 (rowTable f) n a)=at2 f (P n⊖ₚ i) a := by
  obtain ⟨hk,he⟩:=reverseIndex n i hi
  have h:=rowAtReverse f n a (P n⊖ₚ i) hk
  rw [he] at h
  exact h
#print axioms rowAt
end Aperture.PRA.Packed.Course
