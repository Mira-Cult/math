import NativeLaverNotation
import OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursiveABI

/-! The original padded PR comparison is guarded by its unchanged
legal-code test before exporting the raw exact strict relation. -/
namespace NativeLaverNotation
open OrdinalAnalysis Aperture.Bridge Aperture.Code Aperture.Batch
open Aperture.MarkerAddress
open OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive
open Aperture.Graded.PrimitiveDescent.Index

def strictCode (M : Interface) (q : Nat) : PR 2 :=
  chooseZero (one (validCodePR M q) (.proj 0)) .zero
    (chooseZero (one (validCodePR M q) (.proj 1)) .zero (beforeCodePR M q))

theorem strictExact (M : Interface) (q a b : Nat) :
    test (strictCode M q) a b = if validCode M q a && validCode M q b && beforeCode M q a b then 1 else 0 := by
  unfold test strictCode
  simp only [runChoose,runOne,validCodeExact]
  change (if (if validCode M q a then 1 else 0)=0 then 0 else if (if validCode M q b then 1 else 0)=0 then 0 else test (beforeCodePR M q) a b)=_
  rw [beforeCodeExact]
  by_cases ha : validCode M q a = true <;> by_cases hb : validCode M q b=true <;> by_cases hc : beforeCode M q a b=true <;> simp [ha,hb,hc]

def strictUnary (M : Interface) (q : Nat) : PR 1 :=
  two (strictCode M q) (one first (.proj 0)) (one second (.proj 0))

theorem strictDenote (M : Interface) (q n : Nat) :
    abi.denote (serialFast (strictUnary M q)) n =
      test (strictCode M q) (decodeFast n).1 (decodeFast n).2 := by
  rw [denote_fastSerial]
  unfold unary strictUnary
  rw [runTwo,runOne,runOne]
  change test (strictCode M q) (unary first n) (unary second n) = _
  rw [runFirst,runSecond,decodeFast_eq]

def markerDecision (M : Interface) (q : Nat) :
    Capability.Realization.RawArithmeticDecision (markNotation M q).order naturalEncoding abi pairDecode where
  legalIndex := serialFast (validCodePR M q)
  compareIndex := serialFast (strictUnary M q)
  legalCheck := check_fastSerial _
  compareCheck := check_fastSerial _
  legalBit n := by
    rw [denote_fastSerial,validCodeExact]
    cases validCode M q n <;> simp
  compareBit n := by
    rw [strictDenote,strictExact]
    split <;> simp
  legalExact n := by
    rw [denote_fastSerial,validCodeExact]
    simp [rawLegal,naturalEncoding,markNotation,OrdinalNotation.ofOrder]
  compareExact n := by
    rw [strictDenote,strictExact]
    simp [rawBefore,naturalEncoding,markNotation,pairDecode,OrdinalNotation.ofOrder,
      Bool.and_eq_true]
    constructor
    · intro h; exact ⟨_,_,rfl,h⟩
    · rintro ⟨a,b,e,h⟩
      rw [e]
      exact h

instance effectiveMark (M : Interface) (q : Nat) [W : WellOrderedNotation (markNotation M q)] :
    EffectiveWellOrderedNotation (markNotation M q) abi where
  toWellOrderedNotation := W
  encoding := naturalEncoding
  pairDecoding := pairDecode
  decision := markerDecision M q

example : EffectiveWellOrderedNotation (markNotation Graph.interface 0) abi := inferInstance

example (q : NativeLongAsk.HistoricalQuietGraph.State) :
    EffectiveWellOrderedNotation (historicalMarkNotation q) abi := inferInstance

#print axioms strictExact
#print axioms markerDecision
#print axioms effectiveMark
end NativeLaverNotation
