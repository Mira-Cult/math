import ParameterFreeReadersCoding.OracleTaskTruth
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates (useSequent)
open Candidates.ND (Derives hyp theoremIn andIntro andLeft andRight orLeft orRight orElim contradiction weaken)
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- A nonzero task entry exposes the chosen active alternative, not
merely the truth of its formula. -/
def taskActiveRead (lt eq oracle : Nat) (W : Formula) (F : Formula) (e z : NTerm)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) :
    Derives B truth [taskSpec eq oracle W F e z,active lt z] (taskActiveSpec eq oracle W F e z) := by
  unfold taskSpec
  apply orElim (hyp List.mem_cons_self)
  · exact contradiction (hyp (by simp))
      (useSequent [.arith eq [z,.num 0] true] (activeNotZero lt eq hLt hEq z) (fun q h=>by
        have e:=List.mem_singleton.mp h; subst q; exact andLeft (hyp List.mem_cons_self)))
  · exact hyp List.mem_cons_self

/-- Parent and selected child entries satisfy the two disjunctive
branches required by the finite table clause. -/
def taskDisjBranches (lt eq oracle : Nat) (W A C : Formula) (e x y z : NTerm)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) :
    Derives B truth [taskSpec eq oracle W (.disj A C) e x,active lt x,
      taskSpec eq oracle W A e y,taskSpec eq oracle W C e z]
      (.disj (.conj (.arith eq [x,.num 1] true) (active lt y))
        (.conj (.arith eq [x,.num 2] true) (active lt z))) := by
  let S:=taskActiveSpec eq oracle W (.disj A C) e x
  have d : Derives B truth [taskSpec eq oracle W (.disj A C) e x,active lt x,
      taskSpec eq oracle W A e y,taskSpec eq oracle W C e z] S :=
    weaken (by intro q h; simp at h ⊢; grind) (taskActiveRead lt eq oracle W (.disj A C) e x hLt hEq)
  unfold S taskActiveSpec at d
  apply orElim d
  · apply orLeft
    apply andIntro
    · exact andLeft (hyp List.mem_cons_self)
    · apply useSequent [taskSpec eq oracle W A e y,envEvalOracle A oracle W e]
        (taskActiveFromTruth lt eq oracle W A e y hLt hEq)
      intro q h
      by_cases hq:q=taskSpec eq oracle W A e y
      · subst q; exact hyp (by simp)
      · have he:q=envEvalOracle A oracle W e := by simpa [hq] using h
        subst q
        exact andRight (hyp List.mem_cons_self)
  · apply orRight
    apply andIntro
    · exact andLeft (hyp List.mem_cons_self)
    · apply useSequent [taskSpec eq oracle W C e z,envEvalOracle C oracle W e]
        (taskActiveFromTruth lt eq oracle W C e z hLt hEq)
      intro q h
      by_cases hq:q=taskSpec eq oracle W C e z
      · subst q; exact hyp (by simp)
      · have he:q=envEvalOracle C oracle W e := by simpa [hq] using h
        subst q
        exact andRight (hyp List.mem_cons_self)

#print axioms taskDisjBranches
end ParameterFreeReaders.Buchholz.ID.ND
