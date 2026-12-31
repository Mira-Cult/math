import OrdinalAnalysisMathlib.PrimeVector
import ArithmeticCodingMathlib.PrimrecBridge
import OrdinalAnalysis.VerifiedNotation
import OrdinalAnalysis.Adapters
import OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursiveABI

set_option autoImplicit false
namespace OrdinalAnalysisAdaptersReading436
open OrdinalAnalysis OrdinalAnalysis.Adapters
open OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive
open OrdinalAnalysisMathlib.PrimeVector
open Aperture.Bridge Aperture.Code Aperture.Graded.PrimitiveDescent.Index
open Aperture.ComputabilityBridge
open Primrec

noncomputable section

/-- All natural prime-product codes denote ordinals below omega^omega.
The comparison is independent of any arithmetic proof predicate. -/
def vectorNotation : OrdinalNotation :=
  OrdinalNotation.ofOrder ⟨fun _ : Nat => True,boundedLess⟩

instance vectorIsWO : IsWellOrder Nat boundedLess :=
  (show boundedLess ↪r primeLess from ⟨⟨id,Function.injective_id⟩,by
    intro n m; exact (bound_eq n m).symm⟩).isWellOrder

instance vectorWellOrdered : WellOrderedNotation vectorNotation where
  irrefl a _ := by
    change ¬boundedLess a a
    exact @irrefl Nat boundedLess (inferInstance : Std.Irrefl boundedLess) (show Nat from a)
  trans a b c _ _ _ := by
    change boundedLess a b → boundedLess b c → boundedLess a c
    exact @IsTrans.trans Nat boundedLess (inferInstance : IsTrans Nat boundedLess) (show Nat from a) b c
  total a b _ _ := by
    rcases trichotomous_of boundedLess a b with lt|eq|gt
    · exact Or.inr (Or.inl lt)
    · exact Or.inl eq
    · exact Or.inr (Or.inr gt)
  wf := WellFoundedSpec.ofAmbient (IsWellOrder.wf (r:=boundedLess))

def legalCode : PR 1 := .comp .succ (fun _=>.zero)

theorem legalCodeEval (n : Nat) : unary legalCode n=1 := rfl

def unaryCompare (p : PR 2) : PR 1 :=
  two p (one first (.proj 0)) (one second (.proj 0))

theorem unaryCompareEval (p : PR 2) (n : Nat) :
    unary (unaryCompare p) n=test p (Aperture.Batch.decodeFast n).1 (Aperture.Batch.decodeFast n).2 := by
  unfold unary unaryCompare
  rw [runTwo,runOne,runOne]
  change test p (unary first n) (unary second n)=_
  rw [runFirst,runSecond,Aperture.Batch.decodeFast_eq]

/-- The literal PR conversion is applied to the already verified bounded
numeric comparison. This supplies code syntax, not a new oracle. -/
theorem compareCodeExists :
    ∃ p : PR 2, ∀ a b, test p a b=(if boundedLess a b then 1 else 0) := by
  apply literalPR₂
  exact Primrec.ite boundedLessPR (Primrec.const 1) (Primrec.const 0)

@[instance_reducible] def effectiveFromCode (p : PR 2)
    (hp : ∀ a b, test p a b=(if boundedLess a b then 1 else 0)) :
    EffectiveWellOrderedNotation vectorNotation abi where
  toWellOrderedNotation := vectorWellOrdered
  encoding := naturalEncoding
  pairDecoding := pairDecode
  decision := {
    legalIndex := serialFast legalCode
    compareIndex := serialFast (unaryCompare p)
    legalCheck := check_fastSerial legalCode
    compareCheck := check_fastSerial _
    legalBit := fun n=>Or.inr (by rw [denote_fastSerial,legalCodeEval])
    compareBit := fun n=>by
      rw [denote_fastSerial,unaryCompareEval,hp]
      split <;> simp
    legalExact := fun n=>by
      rw [denote_fastSerial,legalCodeEval]
      simp [rawLegal,naturalEncoding,vectorNotation,OrdinalNotation.ofOrder]
    compareExact := fun n=>by
      rw [denote_fastSerial,unaryCompareEval,hp]
      simp only [ite_eq_left_iff,zero_ne_one]
      unfold rawBefore naturalEncoding pairDecode vectorNotation OrdinalNotation.ofOrder
      cases h : Aperture.Batch.decodeFast n with
      | mk a b =>
        simp [h]
  }

theorem vectorEffectiveExists : Nonempty (EffectiveWellOrderedNotation vectorNotation abi) := by
  obtain ⟨p,hp⟩ := compareCodeExists
  exact ⟨effectiveFromCode p hp⟩

/-- This dictionary chooses a proved literal code; runtime comparison
of supplied names then uses the ABI on that code. The proof-to-code
choice is not presented as a Lean executable extraction algorithm. -/
@[instance_reducible] def vectorEffective : EffectiveWellOrderedNotation vectorNotation abi :=
  Classical.choice vectorEffectiveExists

def vectorKey : AdapterKey := ⟨"classical-omega^omega","prime-product-CNF",none⟩
def vectorProfile : Profile vectorKey OrdinalNotation := ⟨vectorNotation⟩
instance vectorProvidesWO : Provides vectorProfile WellOrderedNotation := provide _ _ vectorWellOrdered
instance vectorProvidesEffective : Provides vectorProfile (fun N => EffectiveWellOrderedNotation N abi) :=
  provide _ _ vectorEffective

#print axioms compareCodeExists
#print axioms vectorWellOrdered
#print axioms vectorEffective
#print axioms vectorProvidesEffective
end
end OrdinalAnalysisAdaptersReading436
