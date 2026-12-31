import GradeRankNamePR
import LocalMasterSelector
import OrdinalAnalysis.VerifiedNotation
import OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursiveABI

/-! Literal primitive-recursive name comparators. All natural codes
are names: invalid geometric codes are the actual finite-rank
numerical padding, not rejected holes in the master order. -/
namespace NativeRankNameNotation
noncomputable section
open OrdinalAnalysis Aperture.Bridge Aperture.Code Aperture.Batch
open OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive
open Aperture.Graded.PrimitiveDescent.Index

def notationOf (E : Aperture.Descent.Order) : OrdinalNotation :=
  OrdinalNotation.ofOrder {legal := fun _ : Nat => True,before := E.lt}
instance notationWF (E : Aperture.Descent.Order) : WellOrderedNotation (notationOf E) where
  irrefl a _ := E.irrefl a
  trans _ _ _ _ _ _ h k := E.trans h k
  total a b _ _ := E.total a b
  wf := ⟨InvImage.wf Subtype.val E.wf⟩

def unaryCompare (p : PR 2) : PR 1 :=
  two p (one first (.proj 0)) (one second (.proj 0))

theorem unaryDenote (p : PR 2) (n : Nat) :
    abi.denote (serialFast (unaryCompare p)) n =
      test p (decodeFast n).1 (decodeFast n).2 := by
  rw [denote_fastSerial]
  unfold unary unaryCompare
  rw [runTwo,runOne,runOne]
  change test p (unary first n) (unary second n) = _
  rw [runFirst,runSecond,decodeFast_eq]

def nameDecision (E : Aperture.Descent.Order) (p : PR 2)
    (exact : ∀ y x, test p y x = if E.lt y x then 1 else 0) :
    Capability.Realization.RawArithmeticDecision (notationOf E).order naturalEncoding abi pairDecode where
  legalIndex := serialFast (constant 1 : PR 1)
  compareIndex := serialFast (unaryCompare p)
  legalCheck := check_fastSerial _
  compareCheck := check_fastSerial _
  legalBit n := by rw [denote_fastSerial,constEq]; simp
  compareBit n := by rw [unaryDenote,exact]; split <;> simp
  legalExact n := by rw [denote_fastSerial,constEq]; simp [rawLegal,naturalEncoding,notationOf,OrdinalNotation.ofOrder]
  compareExact n := by
    rw [unaryDenote,exact]
    simp [rawBefore,naturalEncoding,notationOf,pairDecode,OrdinalNotation.ofOrder]
    constructor
    · intro h; exact ⟨_,_,rfl,h⟩
    · rintro ⟨a,b,e,h⟩
      rw [e]
      exact h

def gradeNotation (g : Nat) : OrdinalNotation := notationOf (NativeQuery.GradeRankSelector.nameOrder g)
def masterNotation : OrdinalNotation := notationOf NativeQuery.LocalMasterSelector.nameOrder
instance gradeWF (g : Nat) : WellOrderedNotation (gradeNotation g) := notationWF _
instance masterWF : WellOrderedNotation masterNotation := notationWF _

instance gradeEffective (g : Nat) : EffectiveWellOrderedNotation (gradeNotation g) abi where
  toWellOrderedNotation := gradeWF g
  encoding := naturalEncoding
  pairDecoding := pairDecode
  decision := nameDecision _ (NativeQuery.GradeRankSelector.nameProgram g)
    (NativeQuery.GradeRankSelector.nameProgramExact g)
instance masterEffective : EffectiveWellOrderedNotation masterNotation abi where
  toWellOrderedNotation := masterWF
  encoding := naturalEncoding
  pairDecoding := pairDecode
  decision := nameDecision _ NativeQuery.LocalMasterSelector.nameProgram
    NativeQuery.LocalMasterSelector.nameProgramExact

example (g : Nat) : EffectiveWellOrderedNotation (gradeNotation g) abi := inferInstance
example : EffectiveWellOrderedNotation masterNotation abi := inferInstance

#print axioms gradeEffective
#print axioms masterEffective
end
end NativeRankNameNotation
