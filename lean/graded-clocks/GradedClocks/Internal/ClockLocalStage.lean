import GradedClocks.Internal.ClockGateStock
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace Aperture.Graded.RoleContext.PrivateFrames

def LocalList : List I → Prop
 | [] => True
 | o::u => Local o ∧ LocalList u

def LocalState : State Nat Nat → Prop
 | .blocked => True
 | .run _ u => LocalList u

theorem localAppend {u v : List I} (hu : LocalList u) (hv : LocalList v) : LocalList (u++v) := by
 induction u with
 | nil => exact hv
 | cons o u ih => exact ⟨hu.1,ih hu.2⟩

theorem pickLocal (u : List V) (a : Nat) : LocalState (pick u a []) := by
 unfold pick
 split <;> trivial

theorem hitLocal (d z c : Nat) (r : Bool) (x : V) : LocalState (hit d z r c x []) := by
 unfold hit
 repeat' first | split | trivial

theorem stepLocal (x : V) (o : I) (a : Nat) (ho : Local o) :
 LocalState (step (clock 0 4) x [] a o) := by
 cases o with
 | launch => contradiction
 | observe => contradiction
 | ask => contradiction
 | build p u =>
   simp only [step]
   split
   · exact pickLocal _ _
   · trivial
   · exact ⟨trivial,trivial,trivial⟩
   · exact ⟨trivial,trivial,trivial,trivial⟩
   · exact ⟨trivial,trivial,trivial,trivial⟩
 | second p u => exact ⟨trivial,trivial,trivial⟩
 | transport => trivial
 | call f =>
   cases f with
   | clos => exact ⟨trivial,trivial⟩
   | arr => exact ⟨trivial,trivial,trivial,trivial⟩
   | iter => exact ⟨trivial,trivial⟩
   | guard h m r f => cases h with
     | zero => trivial
     | succ h => exact ⟨trivial,trivial,trivial⟩
   | _ => trivial
 | «unseal» => exact ⟨trivial,trivial⟩
 | opening =>
   cases x with
   | clos => exact ⟨trivial,trivial⟩
   | pair => exact ⟨trivial,trivial,trivial⟩
   | guard h m r f => cases h with
     | zero => trivial
     | succ h => exact ⟨trivial,trivial,trivial⟩
   | num n b => cases b <;> trivial
   | _ => trivial
 | wire w z r =>
   simp only [step]
   split
   · trivial
   · exact hitLocal _ _ _ _ _
   · trivial
   · trivial
 | loop n f => cases n with
   | zero => trivial
   | succ n => exact ⟨trivial,trivial,trivial⟩

theorem localOutput {x y : V} {o : I} {v : List I}
 (a : Nat) (ho : Local o) (e : step (clock 0 4) x [] a o=.run y v) :
 LocalList v := by
 have h := stepLocal x o a ho
 rw [e] at h
 exact h

theorem earlyAgrees {x : V} {k : List I} {o : I} (a : Nat)
 (h : o≠.call .dot ∨ a=0) : Early.step (clock 0 4) x k a o=step (clock 0 4) x k a o := by
 cases o with
 | call f =>
   cases f <;> try rfl
   rcases h with hn|ha
   · exact False.elim (hn rfl)
   · simp [Early.step,ha,clock]
 | _ => rfl

theorem earlyJump (x : V) (k : List I) (a : Nat) (ha : a≠0) :
 Early.step (clock 0 4) x k a (.call .dot)=.run (wrap 4 (.tag 0 0 (.gate x))) [.observe] := by
 simp [Early.step,ha,clock]

theorem jumpStop {x : V} {k : List I} (h : Early.Stops (clock 0 4) (.run x (.call .dot::k))) :
 Early.Stops (clock 0 4) (FiniteHeight.askScene x) := by
 cases h with
 | next hs =>
   have h' : Early.Stops (clock 0 4) (.run (wrap 4 (.tag 0 0 (.gate x))) [.observe]) := hs 1
   cases h' with
   | next ht => exact ht 0

#print axioms localOutput
#print axioms earlyAgrees
#print axioms jumpStop
end Aperture.Graded.RoleContext.PrivateFrames
