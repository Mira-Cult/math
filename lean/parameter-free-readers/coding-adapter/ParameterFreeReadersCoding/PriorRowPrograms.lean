import ParameterFreeReadersCoding.PrefixModels
import ParameterFreeReadersCoding.RNStructuralArithmetic

namespace ParameterFreeReaders.ObjectID
open RowRealizability

def priorClause (i : Nat) : Formula :=
  .all (.imp (FAtom i (.var 1) (.var 0)) (rowAtom i (.var 0)))

namespace ScopedProof

def conjRightSubset (A B : Formula) :
    ScopedProof [dneAll B] (subset (A.conj B) B) 0 :=
  .allI (.impI (conjRight (weakenLeft (openShifted (.hyp 0 rfl))) (.hyp 0 rfl)))

def subsetTrans (A B C : Formula) :
    ScopedProof [] (.imp (subset A B) (.imp (subset B C) (subset A C))) 0 := by
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.allI
  apply ScopedProof.impI
  let Γ := [subset B C,subset A B]
  let Γx := A::Γ.map Formula.shift
  change ScopedProof Γx C 1
  have h1 := weakenLeft (q:=A) (openShifted (show ScopedProof Γ (subset A B) 0 from .hyp 1 rfl))
  have h2 := weakenLeft (q:=A) (openShifted (show ScopedProof Γ (subset B C) 0 from .hyp 0 rfl))
  exact .impE h2 (.impE h1 (.hyp 0 rfl))

end ScopedProof

namespace RowProgram

def conjRightSub (m : Nat) (A B : Formula) : RowProgram m (subset (A.conj B) B) where
  trace := .linked (ScopedProof.conjRightSubset A B) traceRoster![ProofTrace.dne m 1 B]
  level := by
    apply (ScopedProof.conjRightSubset A B).proof.linkedLevelTyped
      (Nat.eq_zero_of_le_zero (ScopedProof.conjRightSubset A B).need)
      (rowAtomTypeAtLevel arithmeticBaseTy arithmeticBaseTyProperties m)
    refine ⟨?_,True.intro⟩
    apply closedDNELevel
    intro s; exact ⟨(rowBaseTypeProperties arithmeticBaseTy (fun s =>
      ⟨(arithmeticBaseTyProperties s).1,(arithmeticBaseTyProperties s).2.1⟩) m s).2,
      rowBaseTypeLevel arithmeticBaseTy (fun s => (arithmeticBaseTyProperties s).2.2) m s⟩
  real Mdl R ν := (ScopedProof.conjRightSubset A B).proof.linkedReal
    (Nat.eq_zero_of_le_zero (ScopedProof.conjRightSubset A B).need)
    ⟨closedDNEReal Mdl.op R _ 1 B ν,True.intro⟩

def subsetTrans (m : Nat) (A B C : Formula)
    (h1 : RowProgram m (subset A B)) (h2 : RowProgram m (subset B C)) :
    RowProgram m (subset A C) :=
  (logic (ScopedProof.subsetTrans A B C)).impE h1 |>.impE h2

end RowProgram

/-- Actual recursive projection of an earlier row clause from the
finite conjunction in the source guard. -/
def priorProjection (grade i : Nat) : (m : Nat) → i<m →
    RowProgram grade (subset (priorRows m) (priorClause i))
  | 0,hi => False.elim (by omega)
  | n+1,hi =>
    if he : i=n then
      he ▸ RowProgram.conjRightSub grade (priorRows n) (priorClause n)
    else
      RowProgram.subsetTrans grade (priorRows (n+1)) (priorRows n) (priorClause i)
        (RowProgram.conjLeftSub grade (priorRows n) (priorClause n))
        (priorProjection grade i n (by omega))

def priorClauseAt (i _k t : Nat) : Formula :=
  .all (.imp (FAtom i (.var (t+1)) (.var 0)) (rowAtom i (.var 0)))

theorem priorClauseAtExact (i k t : Nat) :
    unaryAt (priorClause i) k t=priorClauseAt i k t := rfl

namespace ScopedProof

def priorProjectionAt {Γ m i k : _} (t : Nat) (ht : t<k)
    (h : ScopedProof Γ (shiftedFormula k (subset (priorRows m) (priorClause i))) k) :
    ScopedProof Γ (.imp (unaryAt (priorRows m) k t) (priorClauseAt i k t)) k := by
  have h' := specializeShifted [t] (by simpa) h
  have he : shiftedSpecializeMap k [t]=unaryMap k t := by
    funext j
    cases j with
    | zero => rfl
    | succ j => exact shiftedSpecializeAbove k [t] j
  rw [he] at h'
  exact h'

def priorClauseUse {Γ i k t : _} (u : Nat) (hu : u<k)
    (h : ScopedProof Γ (priorClauseAt i k t) k) :
    ScopedProof Γ (.imp (FAtom i (.var t) (.var u)) (rowAtom i (.var u))) k :=
  allE u hu (show ScopedProof Γ (.all (.imp (FAtom i (.var (t+1)) (.var 0))
    (rowAtom i (.var 0)))) k from h)

end ScopedProof

def highPriorBody (m : Nat) (C : Formula) : Formula :=
  .imp (memberAtom (.var 1) (.var 2)) (.imp (principalPairAtom m (.var 0) (.var 1))
    (.imp (unaryAt (priorRows m) 3 2) (unaryAt C 3 0)))
def highPriorStatement (m : Nat) (C : Formula) : Formula := allClose 3 (highPriorBody m C)

namespace ScopedProof

/-- A high principal's generator inclusion supplies one actual
earlier-row guard clause by the existing row predicate for the
original word. -/
def highPriorStep (j m : Nat) :
    ScopedProof [subset (priorRows m) (priorClause j),highFStatement j m]
      (highPriorStatement m (priorClause j)) 0 := by
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.impI
  rw [priorClauseAtExact]
  apply ScopedProof.allI
  apply ScopedProof.impI
  let Γ := [subset (priorRows m) (priorClause j), highFStatement j m]
  let HM := memberAtom (.var 1) (.var 2)
  let HP := principalPairAtom m (.var 0) (.var 1)
  let HD := unaryAt (priorRows m) 3 2
  let Γa := HD::HP::HM::shiftContext 3 Γ
  let Γu := FAtom j (.var 1) (.var 0)::Γa.map Formula.shift
  change ScopedProof Γu (rowAtom j (.var 0)) 4
  have hProj : ScopedProof Γu (shiftedFormula 4 (subset (priorRows m) (priorClause j))) 4 := by
    have h : ScopedProof Γa (shiftedFormula 3 (subset (priorRows m) (priorClause j))) 3 :=
      weakenLeft (weakenLeft (weakenLeft (shiftTimes
        (show ScopedProof Γ (subset (priorRows m) (priorClause j)) 0 from .hyp 0 rfl) 3)))
    rw [← shiftedFormulaSucc]
    exact weakenLeft (shift h)
  have ht : ScopedProof Γu (unaryAt (priorRows m) 4 3) 4 := by
    rw [← unaryAtShift]
    exact weakenLeft (shift (show ScopedProof Γa HD 3 from .hyp 0 rfl))
  have hClause := ScopedProof.impE (priorProjectionAt 3 (by decide) hProj) ht
  have hF : ScopedProof Γu (.imp (memberAtom (.var 2) (.var 3))
    (.imp (principalPairAtom m (.var 1) (.var 2))
      (.imp (FAtom j (.var 1) (.var 0)) (FAtom j (.var 3) (.var 0))))) 4 :=
    weakenLeft (openShifted (weakenLeft (weakenLeft (weakenLeft (openThree
      (show ScopedProof Γ (highFStatement j m) 0 from .hyp 1 rfl))))))
  have hu := ScopedProof.impE (ScopedProof.impE (ScopedProof.impE hF (.hyp 3 rfl))
    (.hyp 2 rfl)) (.hyp 0 rfl)
  exact .impE (priorClauseUse 0 (by decide) hClause) hu

end ScopedProof

def highPriorStepProgram (grade j m : Nat) (hj : j<m) :
    RowProgram grade (highPriorStatement m (priorClause j)) where
  trace := .linked (ScopedProof.highPriorStep j m) traceRoster![
    (priorProjection grade j m hj).trace,ProofTrace.arithmetic (highFAxiom grade j m hj)]
  level := (ScopedProof.highPriorStep j m).proof.linkedLevelTyped
    (Nat.eq_zero_of_le_zero (ScopedProof.highPriorStep j m).need)
    (rowAtomTypeAtLevel arithmeticBaseTy arithmeticBaseTyProperties grade)
    ⟨(priorProjection grade j m hj).level,(highFAxiom grade j m hj).programLevelTyped,True.intro⟩
  real Mdl R ν := (ScopedProof.highPriorStep j m).proof.linkedReal
    (Nat.eq_zero_of_le_zero (ScopedProof.highPriorStep j m).need)
    ⟨(priorProjection grade j m hj).real Mdl R ν,Mdl.axiomReal (highFAxiom grade j m hj) (by prefix_bounded) R ν,True.intro⟩

namespace ScopedProof

def highPriorEmpty (m : Nat) : ScopedProof [] (highPriorStatement m (priorRows 0)) 0 :=
  .allI (.allI (.allI (.impI (.impI (.impI (.impI (.hyp 0 rfl)))))))

def highPriorJoin (m : Nat) (A B : Formula) :
    ScopedProof [] (.imp (highPriorStatement m A)
      (.imp (highPriorStatement m B) (highPriorStatement m (A.conj B)))) 0 := by
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.impI
  let Γ := [highPriorStatement m B,highPriorStatement m A]
  let Γa := unaryAt (priorRows m) 3 2::principalPairAtom m (.var 0) (.var 1)::
    memberAtom (.var 1) (.var 2)::shiftContext 3 Γ
  change ScopedProof Γa ((unaryAt A 3 0).conj (unaryAt B 3 0)) 3
  let lift3 {q} (h : ScopedProof Γ (allClose 3 q) 0) : ScopedProof Γa q 3 :=
    weakenLeft (weakenLeft (weakenLeft (openThree h)))
  have hA := lift3 (show ScopedProof Γ (highPriorStatement m A) 0 from .hyp 1 rfl)
  have hB := lift3 (show ScopedProof Γ (highPriorStatement m B) 0 from .hyp 0 rfl)
  exact conjI (.impE (.impE (.impE hA (.hyp 2 rfl)) (.hyp 1 rfl)) (.hyp 0 rfl))
    (.impE (.impE (.impE hB (.hyp 2 rfl)) (.hyp 1 rfl)) (.hyp 0 rfl))

end ScopedProof

def highPriorProgram (grade m : Nat) :
    (n : Nat) → n≤m → RowProgram grade (highPriorStatement m (priorRows n))
  | 0,_ => RowProgram.logic (ScopedProof.highPriorEmpty m)
  | n+1,h =>
    (RowProgram.logic (ScopedProof.highPriorJoin m (priorRows n) (priorClause n))).impE
      (highPriorProgram grade m n (by omega)) |>.impE (highPriorStepProgram grade n m (by omega))

#print axioms priorProjection
#print axioms highPriorStepProgram
#print axioms highPriorProgram

end ParameterFreeReaders.ObjectID
