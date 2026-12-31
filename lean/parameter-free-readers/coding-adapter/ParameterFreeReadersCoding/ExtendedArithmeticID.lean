import ParameterFreeReaders.EqualityRules
import ParameterFreeReaders.ArithmeticSkolem
import ParameterFreeReadersCoding.ArithmeticExistence

namespace ParameterFreeReaders.ObjectID
open RowRealizability RowReaders

/-- An explicitly interpreted numerical signature. New arithmetic
relations need not change the row calculus or its proof compiler. -/
structure ExtendedArithmetic (op : Op) where
  truth : ArithTruth
  decide : AtomDecision op truth
  succCode : Nat
  succCorrect : ∀ n, op succCode n 0=n+1
  succTruth : ∀ n, truth 0 [n,n+1]
  eqSymbol : Nat
  eqTag : Nat
  eqArithmetic : eqSymbol<4
  eqTruth : ∀ x y, truth eqSymbol [eqTag,x,y] → x=y

def ExtendedArithmetic.base {op} (A : ExtendedArithmetic op) : AtomReal :=
  fun s xs v => v=.num 0 ∧ A.truth s xs

theorem ExtendedArithmetic.succReal {op} (A : ExtendedArithmetic op)
    (R : Candidate) (n i : Nat) (E : List Value) :
    RealComp op (rowInterpretation op R A.base n 0 [i,i+1]) trueAtomTerm E := by
  rw [rowInterpretationStable op R A.base (i:=0) (Nat.zero_le _) (by decide)]
  exact trueAtomReal op R _ ⟨rfl,A.succTruth i⟩ E

theorem IDAxiom.extendedReal {op} (A : ExtendedArithmetic op) (R : Candidate)
    {n : Nat} {ax : IDAxiom} (ha : ax.admitted n) (ν : Nat → Nat) :
    RealComp op (ax.formula.real op R (rowInterpretation op R A.base n) ν)
      (ax.program A.succCode) [] := by
  cases ax with
  | closure i => exact literalClosureReal op R A.base ha ν []
  | leastness i Q => exact literalLeastnessReal op R A.base ha.1 Q ν []
  | induction Q =>
    exact inductionStatementReal op R _ 0 Q ν A.succCode trueAtomTerm A.succCorrect
      (fun i E => A.succReal R n i E) []
  | dne Q => exact dneReal op R (rowBase op R A.base n) ν Q []
  | exfalso Q => exact exFalsoReal op R (rowBase op R A.base n) ν Q []

theorem ExtendedArithmetic.eqReal {op} (A : ExtendedArithmetic op) (R : Candidate)
    (n : Nat) (Q : Formula) (ν : Nat → Nat) :
    RealComp op ((equalityStatement A.eqSymbol A.eqTag Q).real op R
      (rowInterpretation op R A.base n) ν) (equalityTerm Q) [] := by
  apply equalityStatementReal
  intro i j v hv
  rw [rowBaseStable op R A.base (i:=0) (Nat.zero_le _) (by simpa [rowSymbol] using A.eqArithmetic)] at hv
  exact A.eqTruth i j hv.2

/-- Concrete finite roster: ordinary row axioms, actual equality
substitution, true QF numerical facts, and explicitly witnessed
existential numerical facts. No ambient well-ordering axiom is admitted. -/
inductive ExtendedIDAxiom {op} (A : ExtendedArithmetic op) (n : Nat) where
  | id (ax : IDAxiom) (ha : ax.admitted n)
  | equality (Q : Formula) (h : AvoidFrom n Q)
  | universal (p : Formula) (hq : p.universalQF) (hc : p.vars=[])
      (harith : AvoidFrom 0 p) (ht : ∀ ν, formulaTruth A.truth ν p)
  | witnessed (p : Formula) (hc : p.vars=[]) (harith : AvoidFrom 0 p)
      (W : WitnessPlan op A.truth p)
  | skolem (p : Formula) (hc : p.vars=[]) (harith : AvoidFrom 0 p)
      (W : SkolemPlan op A.truth p (fun _ => True))

def ExtendedIDAxiom.formula {op A n} : @ExtendedIDAxiom op A n → Formula
  | .id ax _ => ax.formula
  | .equality Q _ => equalityStatement A.eqSymbol A.eqTag Q
  | .universal p _ _ _ _ => p
  | .witnessed p _ _ _ => p
  | .skolem p _ _ _ => p

def ExtendedIDAxiom.program {op A n} : @ExtendedIDAxiom op A n → Term
  | .id ax _ => ax.program A.succCode
  | .equality Q _ => equalityTerm Q
  | .universal p _ _ _ _ => universalQFProgram A.decide _root_.id p
  | .witnessed _ _ _ w => w.program A.decide _root_.id
  | .skolem _ _ _ w => w.program A.decide _root_.id

theorem arithmeticTypeEq (n : Nat) (p : Formula) (h : AvoidFrom 0 p) :
    p.readerType (rowAtomType arithmeticBaseTy n)=p.readerType arithmeticAtomTy := by
  apply Formula.typeSymbolCongr h
  intro s hs
  exact rowAtomTypeStable arithmeticBaseTy (i:=0) (Nat.zero_le _) hs

theorem ExtendedArithmetic.arithRealEq {op} (A : ExtendedArithmetic op) (R : Candidate)
    (n : Nat) (p : Formula) (h : AvoidFrom 0 p) (ν : Nat → Nat) :
    p.real op R (rowInterpretation op R A.base n) ν =
      p.real op R (arithmeticAtomReal op R A.truth) ν := by
  apply Formula.realSymbolCongr op R h
  intro s hs xs
  exact rowInterpretationStable op R A.base (i:=0) (Nat.zero_le _) hs xs

theorem ExtendedIDAxiom.programLevelTyped {op A n} (ax : @ExtendedIDAxiom op A n) :
    LevelTyped n [] ax.program (ax.formula.readerType (rowAtomType arithmeticBaseTy n)) := by
  cases ax with
  | id a ha => exact a.programLevelTyped ha A.succCode
  | equality Q h =>
    exact equalityStatementLevelTyped (rowBaseType arithmeticBaseTy n)
      (fun s => ⟨(rowBaseTypeProperties arithmeticBaseTy (fun _ => ⟨True.intro,True.intro⟩) n s).2,
        rowBaseTypeLevel arithmeticBaseTy (fun _ => rfl) n s⟩) A.eqSymbol A.eqTag Q
  | universal p hq hc harith ht =>
    change LevelTyped n [] _ (p.readerType (rowAtomType arithmeticBaseTy n))
    rw [arithmeticTypeEq n p harith]
    exact ((closedUniversalQFReader A.decide (fun _ => True) p hq hc ht).1).mono (Nat.zero_le _)
  | witnessed p hc harith W =>
    change LevelTyped n [] _ (p.readerType (rowAtomType arithmeticBaseTy n))
    rw [arithmeticTypeEq n p harith]
    exact (W.closedLevelTyped A.decide hc).mono (Nat.zero_le _)
  | skolem p hc harith W =>
    change LevelTyped n [] _ (p.readerType (rowAtomType arithmeticBaseTy n))
    rw [arithmeticTypeEq n p harith]
    exact (W.closedLevelTyped A.decide hc).mono (Nat.zero_le _)

theorem ExtendedIDAxiom.programReal {op A n} (ax : @ExtendedIDAxiom op A n)
    (R : Candidate) (ν : Nat → Nat) :
    RealComp op (ax.formula.real op R (rowInterpretation op R A.base n) ν) ax.program [] := by
  cases ax with
  | id a ha => exact a.extendedReal A R ha ν
  | equality Q h => exact A.eqReal R n Q ν
  | universal p hq hc harith ht =>
    change RealComp op (p.real op R (rowInterpretation op R A.base n) ν) _ []
    rw [A.arithRealEq R n p harith ν]
    exact (closedUniversalQFReader A.decide R p hq hc ht).2 ν
  | witnessed p hc harith W =>
    change RealComp op (p.real op R (rowInterpretation op R A.base n) ν) _ []
    rw [A.arithRealEq R n p harith ν]
    exact W.closedReal A.decide hc R ν
  | skolem p hc harith W =>
    change RealComp op (p.real op R (rowInterpretation op R A.base n) ν) _ []
    rw [A.arithRealEq R n p harith ν]
    exact W.closedReal A.decide hc R ν True.intro

structure ExtendedRowProof {op} (A : ExtendedArithmetic op) (n : Nat) (p : Formula) where
  axioms : List (ExtendedIDAxiom A n)
  proof : Proof (axioms.map ExtendedIDAxiom.formula) p
  finiteVocabulary : ∀ f∈proof.formulas, AvoidFrom n f
  closedRuntime : proof.need=0

def ExtendedRowProof.compile {op A n p} (d : @ExtendedRowProof op A n p) : Term :=
  d.proof.linked (d.axioms.map ExtendedIDAxiom.program)

theorem ExtendedRowProof.compileLevelTyped {op A n p} (d : @ExtendedRowProof op A n p) :
    LevelTyped n [] d.compile (p.readerType (rowAtomType arithmeticBaseTy n)) := by
  apply d.proof.linkedLevelTyped d.closedRuntime (rowAtomTypeAtLevel arithmeticBaseTy arithmeticBaseTyProperties n)
  induction d.axioms with
  | nil => trivial
  | cons ax axs ih => exact ⟨ax.programLevelTyped,ih⟩

theorem ExtendedRowProof.compileReal {op A n p} (d : @ExtendedRowProof op A n p)
    (R : Candidate) (ν : Nat → Nat) :
    RealComp op (p.real op R (rowInterpretation op R A.base n) ν) d.compile [] := by
  apply d.proof.linkedReal d.closedRuntime
  induction d.axioms with
  | nil => trivial
  | cons ax axs ih => exact ⟨ax.programReal R ν,ih⟩

#print axioms ExtendedArithmetic.eqReal
#print axioms ExtendedIDAxiom.programLevelTyped
#print axioms ExtendedRowProof.compileReal

end ParameterFreeReaders.ObjectID
