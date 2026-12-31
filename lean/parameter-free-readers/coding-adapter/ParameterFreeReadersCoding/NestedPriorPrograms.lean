import ParameterFreeReadersCoding.PrefixModels
import ParameterFreeReadersCoding.ClosedProofParameters

namespace ParameterFreeReaders.ObjectID
open RowRealizability

def nestedPriorBody (j : Nat) (C : Formula) : Formula :=
  .imp (FAtom j (.var 1) (.var 0))
    (.imp (unaryAt (priorRows j) 2 1) (unaryAt C 2 0))
def nestedPriorStatement (j : Nat) (C : Formula) : Formula := allClose 2 (nestedPriorBody j C)

namespace ScopedProof

/-- Every earlier row clause is inherited by a first-generator
argument using the actual nested-generator implication. -/
def nestedPriorStep (l j : Nat) :
    ScopedProof [subset (priorRows j) (priorClause l),fNestedStatement l j]
      (nestedPriorStatement j (priorClause l)) 0 := by
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.impI
  rw [priorClauseAtExact]
  apply ScopedProof.allI
  apply ScopedProof.impI
  let Γ := [subset (priorRows j) (priorClause l),fNestedStatement l j]
  let HF := FAtom j (.var 1) (.var 0)
  let HP := unaryAt (priorRows j) 2 1
  let Γu := HP::HF::shiftContext 2 Γ
  let Γv := FAtom l (.var 1) (.var 0)::Γu.map Formula.shift
  change ScopedProof Γv (rowAtom l (.var 0)) 3
  have hProj : ScopedProof Γv (shiftedFormula 3 (subset (priorRows j) (priorClause l))) 3 := by
    have h : ScopedProof Γu (shiftedFormula 2 (subset (priorRows j) (priorClause l))) 2 :=
      weakenLeft (weakenLeft (shiftTimes
        (show ScopedProof Γ (subset (priorRows j) (priorClause l)) 0 from .hyp 0 rfl) 2))
    rw [← shiftedFormulaSucc]
    exact weakenLeft (shift h)
  have hs : ScopedProof Γv (unaryAt (priorRows j) 3 2) 3 := by
    rw [← unaryAtShift]
    exact weakenLeft (shift (show ScopedProof Γu HP 2 from .hyp 0 rfl))
  have hC := ScopedProof.impE (priorProjectionAt 2 (by decide) hProj) hs
  have hF : ScopedProof Γv (.imp (FAtom j (.var 2) (.var 1))
    (.imp (FAtom l (.var 1) (.var 0)) (FAtom l (.var 2) (.var 0)))) 3 :=
    weakenLeft (openShifted (weakenLeft (weakenLeft (openShifted (openShifted
      (show ScopedProof Γ (fNestedStatement l j) 0 from .hyp 1 rfl))))))
  exact .impE (priorClauseUse 0 (by decide) hC)
    (.impE (.impE hF (.hyp 2 rfl)) (.hyp 0 rfl))

def nestedPriorEmpty (j : Nat) : ScopedProof [] (nestedPriorStatement j (priorRows 0)) 0 :=
  .allI (.allI (.impI (.impI (.impI (.hyp 0 rfl)))))

def nestedPriorJoin (j : Nat) (A B : Formula) :
    ScopedProof [] (.imp (nestedPriorStatement j A)
      (.imp (nestedPriorStatement j B) (nestedPriorStatement j (A.conj B)))) 0 := by
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.impI
  let Γ := [nestedPriorStatement j B,nestedPriorStatement j A]
  let Γu := unaryAt (priorRows j) 2 1::FAtom j (.var 1) (.var 0)::shiftContext 2 Γ
  change ScopedProof Γu ((unaryAt A 2 0).conj (unaryAt B 2 0)) 2
  let lift2 {q} (h : ScopedProof Γ (allClose 2 q) 0) : ScopedProof Γu q 2 :=
    weakenLeft (weakenLeft (openShifted (openShifted h)))
  have hA := lift2 (show ScopedProof Γ (nestedPriorStatement j A) 0 from .hyp 1 rfl)
  have hB := lift2 (show ScopedProof Γ (nestedPriorStatement j B) 0 from .hyp 0 rfl)
  exact conjI (.impE (.impE hA (.hyp 1 rfl)) (.hyp 0 rfl))
    (.impE (.impE hB (.hyp 1 rfl)) (.hyp 0 rfl))

end ScopedProof

def nestedPriorStepProgram (grade l j : Nat) (hl : l<j) :
    RowProgram grade (nestedPriorStatement j (priorClause l)) :=
  RowRoster.compile (ScopedProof.nestedPriorStep l j)
    (RowRoster.cons (priorProjection grade l j hl)
      (RowRoster.cons (RowProgram.arithmetic grade (fNestedAxiom grade l j hl) (by prefix_bounded)) (RowRoster.nil grade)))

/-- The actual guard on a first-generator argument inherits every
needed earlier row from the original word, by finite recursion. -/
def nestedPriorProgram (grade j : Nat) :
    (n : Nat) → n≤j → RowProgram grade (nestedPriorStatement j (priorRows n))
  | 0,_ => RowProgram.logic (ScopedProof.nestedPriorEmpty j)
  | n+1,h =>
    (RowProgram.logic (ScopedProof.nestedPriorJoin j (priorRows n) (priorClause n))).impE
      (nestedPriorProgram grade j n (by omega)) |>.impE (nestedPriorStepProgram grade n j (by omega))

#print axioms nestedPriorProgram

end ParameterFreeReaders.ObjectID
