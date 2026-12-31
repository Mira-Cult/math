import ParameterFreeReaders.ArithmeticWitness
import ParameterFreeReadersCoding.ArithmeticDecisions

namespace ParameterFreeReaders.ObjectID
open RowRealizability RowReaders

def successorMatrix : Formula := .atom 0 [.var 1,.var 0]
def successorExists : Formula := .all (existsF successorMatrix)

/-- Concrete, executable arithmetic witness, not an admitted true
existential fact. The same numeric primitive is used by induction. -/
def successorWitness {op} (succCode : Nat) (hcode : ∀ i, op succCode i 0=i+1) :
    QFWitnessGenerator op arithmeticTruth successorMatrix where
  term ρ := .prim succCode (.var (ρ 0)) (.num 0)
  witness ν := ν 0+1
  typed := by
    intro ρ Γ h
    exact .prim (.var (h 0 (by decide)) (natAtLevel 0)) .num
  eval := by
    intro ρ ν E h
    rw [← hcode (ν 0)]
    exact .prim (.var (h 0 (by decide))) .num
  correct := by
    intro ν
    rfl

def successorPlan {op} (succCode : Nat) (hcode : ∀ i, op succCode i 0=i+1) :
    WitnessPlan op arithmeticTruth successorExists :=
  .all (.exists True.intro (successorWitness succCode hcode))

theorem successorPlanTyped {op offset} (hd : ArithmeticDispatch op offset)
    (succCode : Nat) (hcode : ∀ i, op succCode i 0=i+1) :
    LevelTyped 0 [] ((successorPlan succCode hcode).program (literalAtomDecision hd) id)
      (successorExists.readerType arithmeticAtomTy) :=
  (successorPlan succCode hcode).closedLevelTyped (literalAtomDecision hd) (by decide)

theorem successorPlanReal {op offset} (hd : ArithmeticDispatch op offset)
    (succCode : Nat) (hcode : ∀ i, op succCode i 0=i+1) (R : Candidate) (ν : Nat → Nat) :
    RealComp op (successorExists.real op R (arithmeticAtomReal op R arithmeticTruth) ν)
      ((successorPlan succCode hcode).program (literalAtomDecision hd) id) [] :=
  (successorPlan succCode hcode).closedReal (literalAtomDecision hd) (by decide) R ν

#print axioms successorPlanTyped
#print axioms successorPlanReal

end ParameterFreeReaders.ObjectID
