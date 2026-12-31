import ParameterFreeReadersCoding.ExtendedArithmeticID

namespace ParameterFreeReaders.ObjectID
open RowRealizability RowReaders

/-- Supply an external vocabulary without changing the first four numerical
symbols. Row installation still follows the exact same finite prefix. -/
def ExtendedArithmetic.expand {op} (A : ExtendedArithmetic op) (external : AtomReal) : AtomReal :=
  fun s xs => if s<4 then A.base s xs else external s xs

theorem ExtendedArithmetic.expandLow {op} (A : ExtendedArithmetic op)
    (external : AtomReal) {s : Nat} (h : s<4) (xs : List Nat) :
    A.expand external s xs=A.base s xs := by simp [expand,h]

theorem ExtendedArithmetic.expandOriginal {op} (A : ExtendedArithmetic op) :
    A.expand A.base=A.base := by funext s xs; simp [expand]

/-- Symbols beyond the installed rows retain their given interpretation. -/
theorem rowBaseAbove (op : Op) (R : Candidate) (B : AtomReal)
    (m s : Nat) (h : rowSymbol m ≤ s) (xs : List Nat) :
    rowBase op R B m s xs=B s xs := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hn : s≠rowSymbol m := by unfold rowSymbol at h ⊢; omega
    simp only [rowBase,hn,↓reduceIte]
    exact ih (by unfold rowSymbol at h ⊢; omega)

theorem ExtendedArithmetic.expandArithReal {op} (A : ExtendedArithmetic op)
    (external : AtomReal) (R : Candidate) (m : Nat) (p : Formula) (h : AvoidFrom 0 p) (ν : Nat → Nat) :
    p.real op R (rowInterpretation op R (A.expand external) m) ν =
      p.real op R (arithmeticAtomReal op R A.truth) ν := by
  apply Formula.realSymbolCongr op R h
  intro s hs xs
  rw [rowInterpretationStable op R (A.expand external) (i:=0) (Nat.zero_le _) hs]
  change J op R (A.expand external s xs) = J op R (A.base s xs)
  rw [A.expandLow external (by simpa [rowSymbol] using hs)]

theorem ExtendedArithmetic.expandedSuccReal {op} (A : ExtendedArithmetic op)
    (external : AtomReal) (R : Candidate) (m i : Nat) (E : List Value) :
    RealComp op (rowInterpretation op R (A.expand external) m 0 [i,i+1]) trueAtomTerm E := by
  rw [rowInterpretationStable op R (A.expand external) (i:=0) (Nat.zero_le _) (by decide)]
  change RealComp op (J op R (A.expand external 0 [i,i+1])) trueAtomTerm E
  rw [A.expandLow external (by decide)]
  exact trueAtomReal op R _ ⟨rfl,A.succTruth i⟩ E

theorem IDAxiom.expandedReal {op} (A : ExtendedArithmetic op) (external : AtomReal)
    (R : Candidate) {m : Nat} {ax : IDAxiom} (ha : ax.admitted m) (ν : Nat → Nat) :
    RealComp op (ax.formula.real op R (rowInterpretation op R (A.expand external) m) ν)
      (ax.program A.succCode) [] := by
  cases ax with
  | closure i => exact literalClosureReal op R (A.expand external) ha ν []
  | leastness i Q => exact literalLeastnessReal op R (A.expand external) ha.1 Q ν []
  | induction Q =>
    exact inductionStatementReal op R _ 0 Q ν A.succCode trueAtomTerm A.succCorrect
      (fun i E => A.expandedSuccReal external R m i E) []
  | dne Q => exact dneReal op R (rowBase op R (A.expand external) m) ν Q []
  | exfalso Q => exact exFalsoReal op R (rowBase op R (A.expand external) m) ν Q []

theorem ExtendedArithmetic.expandedEqReal {op} (A : ExtendedArithmetic op)
    (external : AtomReal) (R : Candidate) (m : Nat) (Q : Formula) (ν : Nat → Nat) :
    RealComp op ((equalityStatement A.eqSymbol A.eqTag Q).real op R
      (rowInterpretation op R (A.expand external) m) ν) (equalityTerm Q) [] := by
  apply equalityStatementReal
  intro i j v hv
  rw [rowBaseStable op R (A.expand external) (i:=0) (Nat.zero_le _) (by simpa [rowSymbol] using A.eqArithmetic)] at hv
  change A.expand external A.eqSymbol [A.eqTag,i,j] v at hv
  rw [A.expandLow external A.eqArithmetic] at hv
  exact A.eqTruth i j hv.2

/-- The finite source axiom roster has uniform realization in an arbitrarily
expanded base, while all its checked arithmetic decisions stay unchanged. -/
theorem ExtendedIDAxiom.programExpandedReal {op A m} (ax : @ExtendedIDAxiom op A m)
    (external : AtomReal) (R : Candidate) (ν : Nat → Nat) :
    RealComp op (ax.formula.real op R (rowInterpretation op R (A.expand external) m) ν) ax.program [] := by
  cases ax with
  | id a ha => exact a.expandedReal A external R ha ν
  | equality Q h => exact A.expandedEqReal external R m Q ν
  | universal p hq hc harith ht =>
    change RealComp op (p.real op R (rowInterpretation op R (A.expand external) m) ν) _ []
    rw [A.expandArithReal external R m p harith ν]
    exact (closedUniversalQFReader A.decide R p hq hc ht).2 ν
  | witnessed p hc harith W =>
    change RealComp op (p.real op R (rowInterpretation op R (A.expand external) m) ν) _ []
    rw [A.expandArithReal external R m p harith ν]
    exact W.closedReal A.decide hc R ν
  | skolem p hc harith W =>
    change RealComp op (p.real op R (rowInterpretation op R (A.expand external) m) ν) _ []
    rw [A.expandArithReal external R m p harith ν]
    exact W.closedReal A.decide hc R ν True.intro

theorem ExtendedRowProof.compileExpandedReal {op A m p} (d : @ExtendedRowProof op A m p)
    (external : AtomReal) (R : Candidate) (ν : Nat → Nat) :
    RealComp op (p.real op R (rowInterpretation op R (A.expand external) m) ν) d.compile [] := by
  apply d.proof.linkedReal d.closedRuntime
  induction d.axioms with
  | nil => trivial
  | cons ax axs ih => exact ⟨ax.programExpandedReal external R ν,ih⟩

#print axioms ExtendedIDAxiom.programExpandedReal
#print axioms ExtendedRowProof.compileExpandedReal

end ParameterFreeReaders.ObjectID
