import NumericAggregateCalibration
import OrdinalAnalysis.VerifiedNotation
import OrdinalAnalysis.Capability.Calibration
import OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursiveABI

/-! Actual numerical trace-indexed ordinal notation. The raw ABI is total,
canonical, and rejects illegal term codes on either side of comparison.
No source proof or semantic oracle is used in the numerical checks. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk OrdinalAnalysis Ordinal
open OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive
open Aperture Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB Aperture.MarkerAddress
open Aperture.Graded.PrimitiveDescent.Index (serial)
open NativeLongAsk.ReceiptProofPlan.Numeric

/-- Boolean version of the actual raw legal-term verifier. -/
def numericLegalBitPR (g n : Nat) : PR 1 :=
  eqIf (bhLegalPR g n) (constant 1) (constant 1) .zero

theorem numericLegalBitEval (g n a : Nat) :
    unary (numericLegalBitPR g n) a = if unary (bhLegalPR g n) a=1 then 1 else 0 := by
  unfold numericLegalBitPR unary
  rw [runEq,runConstant]
  rfl

/-- The same actual pair comparison, guarded by both actual legal-term
checks, on the canonical ABI's Cantor-paired raw input. -/
def numericCompareBitPR (g n : Nat) : PR 1 :=
  eqIf (one (bhLegalPR g n) first) (constant 1)
    (eqIf (one (bhLegalPR g n) second) (constant 1)
      (eqIf (two bhComparePR first second) (constant 1) (constant 1) .zero) .zero) .zero

theorem numericCompareBitEval (g n x : Nat) :
    unary (numericCompareBitPR g n) x =
      if unary (bhLegalPR g n) (decode x).1=1 ∧ unary (bhLegalPR g n) (decode x).2=1 ∧
          test bhComparePR (decode x).1 (decode x).2=1 then 1 else 0 := by
  unfold numericCompareBitPR unary
  rw [runEq,runEq,runEq,runOne,runOne,runTwo]
  simp only [runConstant]
  change (if unary (bhLegalPR g n) (unary first x)=1 then
      if unary (bhLegalPR g n) (unary second x)=1 then
        if test bhComparePR (unary first x) (unary second x)=1 then 1 else 0
      else 0 else 0) = (if unary (bhLegalPR g n) (decode x).1=1 ∧ unary (bhLegalPR g n) (decode x).2=1 ∧ test bhComparePR (decode x).1 (decode x).2=1 then 1 else 0)
  rw [runFirst,runSecond]
  by_cases h₁ : unary (bhLegalPR g n) (decode x).1=1 <;>
    by_cases h₂ : unary (bhLegalPR g n) (decode x).2=1 <;>
    by_cases h₃ : test bhComparePR (decode x).1 (decode x).2=1 <;> simp [h₁,h₂,h₃]

def numericNotation (g n : Nat) : OrdinalNotation where
  Code := Nat
  order := numericHostOrder g n

theorem numericWellOrderedNotation (g n : Nat) : WellOrderedNotation (numericNotation g n) where
  irrefl a ha := by
    letI := numericNotationWO g n
    exact (numericWF g n).irrefl.irrefl (⟨a,ha⟩ : (numericHostOrder g n).Carrier)
  trans a b c ha hb hc h₁ h₂ := by
    letI := numericNotationWO g n
    exact @IsTrans.trans (numericHostOrder g n).Carrier (numericHostOrder g n).lt _ ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ h₁ h₂
  total a b ha hb := by
    letI := numericNotationWO g n
    rcases @trichotomous (numericHostOrder g n).Carrier (numericHostOrder g n).lt _ ⟨a,ha⟩ ⟨b,hb⟩ with h|h|h
    · exact Or.inr (Or.inl h)
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (Or.inr h)
  wf := ⟨numericWF g n⟩

def numericRawDecision (g n : Nat) :
    Capability.Realization.RawArithmeticDecision (numericNotation g n).order naturalEncoding abi pairDecode where
  legalIndex := serial (numericLegalBitPR g n)
  compareIndex := serial (numericCompareBitPR g n)
  legalCheck := check_serial _
  compareCheck := check_serial _
  legalBit a := by rw [denote_serial,numericLegalBitEval]; split <;> simp
  compareBit a := by rw [denote_serial,numericCompareBitEval]; split <;> simp
  legalExact a := by
    rw [denote_serial,numericLegalBitEval]
    simp [rawLegal,naturalEncoding,numericNotation,numericHostOrder,numericLegal]
  compareExact x := by
    rw [denote_serial,numericCompareBitEval]
    simp [pairDecode,decodeFast_eq,rawBefore,naturalEncoding,numericNotation,numericHostOrder,numericLegal,numericLess]
    cases decode x
    rename_i a b
    simp only [Prod.mk.injEq]
    constructor
    · intro h; exact ⟨a,b,⟨rfl,rfl⟩,h⟩
    · rintro ⟨_,_,⟨rfl,rfl⟩,h⟩; exact h

@[instance_reducible] def numericEffectiveNotation (g n : Nat) :
    EffectiveWellOrderedNotation (numericNotation g n) abi where
  toWellOrderedNotation := numericWellOrderedNotation g n
  encoding := naturalEncoding
  pairDecoding := pairDecode
  decision := numericRawDecision g n

/-- Exact isomorphism to the original ordinary trace notation; unlike
raw comparison this inverse may use classical choice, as allowed by its
host-level contract. -/
noncomputable def numericOrderIsomorphism (g n : Nat) :
    Capability.Notation.OrderIsomorphism (numericNotation g n).order (ordinaryNotation.{0} g n) := by
  let e := numericOrdinaryIso g n
  exact {
    forward := ⟨e,fun _ _ h=>e.injective h,fun _ _=>e.map_rel_iff⟩
    inverse := e.symm
    leftInverse := e.symm_apply_apply
    rightInverse := e.apply_symm_apply }

theorem numericIrrefl (g n : Nat) : Capability.Notation.OrderIrreflexive (numericNotation g n).order :=
  (numericWellOrderedNotation g n).irrefl

theorem numericTransitive (g n : Nat) : Capability.Notation.OrderTransitive (numericNotation g n).order :=
  (numericWellOrderedNotation g n).trans

theorem numericComparable (g n : Nat) : Capability.Notation.OrderComparable (numericNotation g n).order :=
  (numericWellOrderedNotation g n).total

theorem numericWellFoundedSpec (g n : Nat) : Capability.Notation.WellFoundedSpec (numericNotation g n).order :=
  (numericWellOrderedNotation g n).wf

noncomputable def numericEmbedding (g n : Nat) : StrictEmbedding (numericNotation g n).order.lt (ordinaryNotation.{0} g n).lt :=
  (numericOrderIsomorphism g n).forward

/-- The cofinal lower obligation for the actual numeric stages.
This does not infer a source-theory upper from the host isomorphism. -/
theorem numericSupremumLeast (g : Nat) :
    Capability.Calibration.SupremumLeast (·≤·) (numericStageType g) (NativeLongAsk.HistoricalQuietGraph.gradeNorm (g+2)) :=
  fun _upper h => le_trans (numericCofinalLower g) (Ordinal.iSup_le h)

#print axioms numericSupremumLeast
#print axioms numericOrderIsomorphism
#print axioms numericLegalBitEval
#print axioms numericCompareBitEval
#print axioms numericWellOrderedNotation
#print axioms numericEffectiveNotation
end NativeLongAsk.OrderSemantic.OpenAggregate
