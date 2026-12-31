import ParameterFreeReaders.BuchholzIDCheckedCompiler

namespace ParameterFreeReaders.Buchholz

namespace ID.Example

def B : Bank where
  operators := [.arith 0 [] true]
  positive := by
    intro i A h
    cases i with
    | zero =>
      simp at h
      subst A
      trivial
    | succ i => simp at h

def truth : Nat → List Nat → Bool := fun _ _=>true

def F : Formula := .arith 0 [] true

/-- This is the actual leastness principal used in the finite source:
its normalized head goes through the genuine high callback. -/
def leastProof : Proof := .least 0 F (.num 0)

def leastRun : NormalizedState B truth :=
  compileRaw B truth 1 (by decide) leastProof trivial (by decide)

def renderState (s : NormalizedState B truth) : String × Bool :=
  (s.term.render,legalBool s.term)

#eval renderState leastRun
#eval (leastRun.walk [0]).map renderState
#eval (leastRun.walk [0,0]).map renderState

def cutProof : Proof :=
  .R (.row 0 (.num 0) true)
    (.closure 0 (.num 0) (.ax [F]))
    leastProof

def cutRun : NormalizedState B truth :=
  compileRaw B truth 1 (by decide) cutProof ⟨trivial,trivial⟩ (by decide)

#eval renderState cutRun
#eval (cutRun.walk [0]).map renderState

#print axioms leastRun
#print axioms cutRun

end ID.Example
end ParameterFreeReaders.Buchholz
