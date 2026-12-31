import ParameterFreeReadersCoding.ExtendedArithmeticDispatch
import ParameterFreeReadersCoding.BuchholzWordCode

set_option maxHeartbeats 60000

namespace ParameterFreeReaders.ObjectID
open Aperture.Bridge Aperture.Batch Aperture.KB Aperture.Code

/-- Additional exact numerical relations needed in the conventional
finite-word induction proof. Tag 0 is equality (supplied by the
extension); tags 3, 4 and 5 are the exact graph tests for
concatenation, repetition and split. -/
def packedBinaryGraphPR (f : PR 2) : PR 2 :=
  let w : PR 2 := .proj 0
  eqIf (two f (hd w) (hd (tl w))) (hd (tl (tl w))) (inc .zero) .zero

theorem packedBinaryGraphExact (f : PR 2) (x y z : Nat) :
    test (packedBinaryGraphPR f) (pack [x,y,z]) 0=1 ↔ test f x y=z := by
  unfold packedBinaryGraphPR test
  simp only [runEq,runTwo,runInc,runHd,runTl]
  change (if test f (Aperture.Batch.decode (pack [x,y,z]-1)).1
    (Aperture.Batch.decode ((Aperture.Batch.decode (pack [x,y,z]-1)).2-1)).1 =
    (Aperture.Batch.decode ((Aperture.Batch.decode
      ((Aperture.Batch.decode (pack [x,y,z]-1)).2-1)).2-1)).1 then 1 else 0)=1 ↔ _
  simp [pack,decoded]
  rfl

def wordArithmeticRoster : List (PR 2) :=
  [.zero,.zero,.zero,packedBinaryGraphPR Buchholz.termAppendPR,
    packedBinaryGraphPR Buchholz.termRepeatPR,packedBinaryGraphPR Buchholz.termSplitPR]

def wordArithmeticPR : PR 2 := Buchholz.three
  (Numeric.dispatcher wordArithmeticRoster) (.proj 0) (.proj 1) .zero

theorem wordArithmeticDispatch (tag w : Nat) :
    test wordArithmeticPR tag w =
      ((wordArithmeticRoster[tag]?).map (fun p => test p w 0)).getD 0 := by
  unfold wordArithmeticPR test
  rw [Buchholz.runThree]
  change Numeric.dispatch (Numeric.dispatcher wordArithmeticRoster) tag w 0=_
  exact Numeric.dispatcherExact _ _ _ _

def wordTruth := extTruth wordArithmeticPR

theorem taggedWordTruth (tag x y z : Nat) (h : tag≠0) :
    wordTruth 0 [tag,x,y,z] ↔ test wordArithmeticPR tag (pack [x,y,z])=1 := by
  change test (extendedCheckPR wordArithmeticPR) tag (pack [x,y,z])=1 ↔ _
  unfold extendedCheckPR test
  simp only [runChoose,runEq,runTwo,runInc]
  change (if tag=0 then _ else if test wordArithmeticPR tag (pack [x,y,z])=1 then 1 else 0)=1 ↔ _
  rw [ite_eq_right h]
  simp
  rfl

theorem wordTruthAppend (x y z : Nat) :
    wordTruth 0 [3,x,y,z] ↔ test Buchholz.termAppendPR x y=z := by
  rw [taggedWordTruth _ _ _ _ (by decide),wordArithmeticDispatch]
  change test (packedBinaryGraphPR Buchholz.termAppendPR) (pack [x,y,z]) 0=1 ↔ _
  exact packedBinaryGraphExact _ _ _ _

theorem wordTruthRepeat (n a w : Nat) :
    wordTruth 0 [4,n,a,w] ↔ test Buchholz.termRepeatPR n a=w := by
  rw [taggedWordTruth _ _ _ _ (by decide),wordArithmeticDispatch]
  change test (packedBinaryGraphPR Buchholz.termRepeatPR) (pack [n,a,w]) 0=1 ↔ _
  exact packedBinaryGraphExact _ _ _ _

theorem wordTruthSplit (a t r : Nat) :
    wordTruth 0 [5,a,t,r] ↔ test Buchholz.termSplitPR a t=r := by
  rw [taggedWordTruth _ _ _ _ (by decide),wordArithmeticDispatch]
  change test (packedBinaryGraphPR Buchholz.termSplitPR) (pack [a,t,r]) 0=1 ↔ _
  exact packedBinaryGraphExact _ _ _ _

def appendMatrix : Formula := .atom 0 [.lit 3,.var 2,.var 1,.var 0]
def repeatMatrix : Formula := .atom 0 [.lit 4,.var 2,.var 1,.var 0]
def splitMatrix : Formula := .atom 0 [.lit 5,.var 2,.var 1,.var 0]

def appendExists : Formula := .all (.all (existsF appendMatrix))
def repeatExists : Formula := .all (.all (existsF repeatMatrix))
def splitExists : Formula := .all (.all (existsF splitMatrix))

/-- An actual binary primitive supplies the witness for the
graph statement. The two variables are ordered x,y before w. -/
def binaryGraphWitness {op truth p} (f : Nat → Nat → Nat) (slot : Nat)
    (hslot : ∀ x y, op slot x y=f x y)
    (hvars : (Formula.all p).vars=[1,0])
    (ht : ∀ ν, formulaTruth truth (numExtend (f (ν 1) (ν 0)) ν) p) :
    QFWitnessGenerator op truth p where
  term ρ := .prim slot (.var (ρ 1)) (.var (ρ 0))
  witness ν := f (ν 1) (ν 0)
  typed := by
    intro ρ Γ h
    exact .prim (.var (h 1 (by simp [hvars])) (natAtLevel 0))
      (.var (h 0 (by simp [hvars])) (natAtLevel 0))
  eval := by
    intro ρ ν E h
    rw [← hslot]
    exact .prim (.var (h 1 (by simp [hvars]))) (.var (h 0 (by simp [hvars])))
  correct := ht

def appendWitnessPlan {op} (slot : Nat)
    (hslot : ∀ x y, op slot x y=test Buchholz.termAppendPR x y) :
    WitnessPlan op wordTruth appendExists :=
  .all (.all (.exists True.intro (binaryGraphWitness (test Buchholz.termAppendPR) slot hslot rfl
    (fun _ν => (wordTruthAppend _ _ _).mpr rfl))))

def repeatWitnessPlan {op} (slot : Nat)
    (hslot : ∀ x y, op slot x y=test Buchholz.termRepeatPR x y) :
    WitnessPlan op wordTruth repeatExists :=
  .all (.all (.exists True.intro (binaryGraphWitness (test Buchholz.termRepeatPR) slot hslot rfl
    (fun _ν => (wordTruthRepeat _ _ _).mpr rfl))))

def splitWitnessPlan {op} (slot : Nat)
    (hslot : ∀ x y, op slot x y=test Buchholz.termSplitPR x y) :
    WitnessPlan op wordTruth splitExists :=
  .all (.all (.exists True.intro (binaryGraphWitness (test Buchholz.termSplitPR) slot hslot rfl
    (fun _ν => (wordTruthSplit _ _ _).mpr rfl))))

#print axioms appendWitnessPlan
#print axioms repeatWitnessPlan
#print axioms splitWitnessPlan

end ParameterFreeReaders.ObjectID

namespace ParameterFreeReaders.ObjectID
open Aperture.Bridge Aperture.Code RowRealizability

def wordSource : List (PR 2) :=
  [Buchholz.termAppendPR,Buchholz.termRepeatPR,Buchholz.termSplitPR]

def wordOp : Op := Numeric.dispatch (Numeric.dispatcher (wordSource++extendedRoster wordArithmeticPR))
def wordSignature : ExtendedArithmetic wordOp := concreteExtendedArithmetic wordSource wordArithmeticPR

theorem wordAppendSlot (x y : Nat) : wordOp 0 x y=test Buchholz.termAppendPR x y := by
  unfold wordOp
  rw [Numeric.dispatcherExact]
  rfl

theorem wordRepeatSlot (x y : Nat) : wordOp 1 x y=test Buchholz.termRepeatPR x y := by
  unfold wordOp
  rw [Numeric.dispatcherExact]
  rfl

theorem wordSplitSlot (x y : Nat) : wordOp 2 x y=test Buchholz.termSplitPR x y := by
  unfold wordOp
  rw [Numeric.dispatcherExact]
  rfl

/-- Witness-bearing arithmetic facts for the actual source dispatcher.
Each program is finite, grade zero, and operates with the exact
primitive-recursive graph predicates used by the conventional words. -/
def appendExistenceAxiom (n : Nat) : ExtendedIDAxiom wordSignature n :=
  .witnessed appendExists (by decide) (by decide) (appendWitnessPlan 0 wordAppendSlot)

def repeatExistenceAxiom (n : Nat) : ExtendedIDAxiom wordSignature n :=
  .witnessed repeatExists (by decide) (by decide) (repeatWitnessPlan 1 wordRepeatSlot)

def splitExistenceAxiom (n : Nat) : ExtendedIDAxiom wordSignature n :=
  .witnessed splitExists (by decide) (by decide) (splitWitnessPlan 2 wordSplitSlot)

theorem appendExistenceProgram (R : Candidate) (ν : Nat → Nat) :
    LevelTyped 0 [] (appendExistenceAxiom 0).program
      (appendExists.readerType (rowAtomType arithmeticBaseTy 0)) ∧
    RealComp wordOp (appendExists.real wordOp R
      (rowInterpretation wordOp R wordSignature.base 0) ν) (appendExistenceAxiom 0).program [] :=
  ⟨(appendExistenceAxiom 0).programLevelTyped,(appendExistenceAxiom 0).programReal R ν⟩

theorem repeatExistenceProgram (R : Candidate) (ν : Nat → Nat) :
    LevelTyped 0 [] (repeatExistenceAxiom 0).program
      (repeatExists.readerType (rowAtomType arithmeticBaseTy 0)) ∧
    RealComp wordOp (repeatExists.real wordOp R
      (rowInterpretation wordOp R wordSignature.base 0) ν) (repeatExistenceAxiom 0).program [] :=
  ⟨(repeatExistenceAxiom 0).programLevelTyped,(repeatExistenceAxiom 0).programReal R ν⟩

theorem splitExistenceProgram (R : Candidate) (ν : Nat → Nat) :
    LevelTyped 0 [] (splitExistenceAxiom 0).program
      (splitExists.readerType (rowAtomType arithmeticBaseTy 0)) ∧
    RealComp wordOp (splitExists.real wordOp R
      (rowInterpretation wordOp R wordSignature.base 0) ν) (splitExistenceAxiom 0).program [] :=
  ⟨(splitExistenceAxiom 0).programLevelTyped,(splitExistenceAxiom 0).programReal R ν⟩

#print axioms appendExistenceProgram
#print axioms repeatExistenceProgram
#print axioms splitExistenceProgram

end ParameterFreeReaders.ObjectID
