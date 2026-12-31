import OrdinalAnalysisAdaptersBuchholzMathlib436.FullNumericLegal
import OrdinalAnalysisAdaptersBuchholzMathlib436.FreshEffective
set_option autoImplicit false
namespace ClassicalBuchholz.FullNumeric
open ClassicalBuchholz Ordinal Order
open Aperture.Batch Aperture.KB Aperture.Bridge Aperture.Code
open ParameterFreeReaders.Buchholz (uncode code_uncode uncode_code code_injective)
open scoped Ordinal
local notation "rawCode" => ParameterFreeReaders.Buchholz.code

def cutoff : Raw := .cons 2 .zero .zero

theorem cutoffLegal : Indexed.Legal (liftTerm cutoff) := by
  simp [cutoff,liftTerm,Indexed.Legal,Indexed.O,Indexed.G,Indexed.headLE]
theorem cutoffValue : Full.value (liftTerm cutoff)=marker 1 := by
  change Full.psi (some 1) 0 + 0 = marker 1
  rw [Full.psi_zero,add_zero]
  rfl

theorem countableCut {t : Raw} (ht : Legal t) :
    LT t cutoff ↔ Full.countableOuter (liftTerm t) := by
  have hs := Full.semantic_of_legal ((Legal_lift _).mp ht)
  rw [Full.countable_outer_iff hs,Full.next_some]
  change Indexed.LT (liftTerm t) (liftTerm cutoff) ↔ _
  rw [Full.semantic_lt_iff hs (Full.semantic_of_legal cutoffLegal),cutoffValue]

def countableValidPR : PR 1 :=
  eqIf (one legalPR (.proj 0)) (inc .zero)
    (two comparePR (.proj 0) (constant (rawCode cutoff))) .zero

theorem countableValidExact (n : Nat) :
    unary countableValidPR n=1 ↔
      Indexed.Legal (liftTerm (uncode n)) ∧ Full.countableOuter (liftTerm (uncode n)) := by
  unfold unary countableValidPR
  simp only [runEq,runOne,runInc,runTwo,runConstant]
  change (if unary legalPR n=1 then test comparePR n (rawCode cutoff) else 0)=1 ↔ _
  rw [comparePRExact]
  simp only [beforeCode,uncode_code]
  by_cases h : unary legalPR n=1
  · have ht := (legalPRExact n).mp h
    simp [h,(Legal_lift _).mp ht,before_iff,countableCut ht]
  · have hh : ¬ Indexed.Legal (liftTerm (uncode n)) := fun hh=>h ((legalPRExact n).mpr ((Legal_lift _).mpr hh))
    simp [h,hh]

theorem countableValidBit (n : Nat) : unary countableValidPR n=0 ∨ unary countableValidPR n=1 := by
  unfold unary countableValidPR
  simp only [runEq,runOne,runInc,runTwo,runConstant]
  change (if unary legalPR n=1 then test comparePR n (rawCode cutoff) else 0)=0 ∨
    (if unary legalPR n=1 then test comparePR n (rawCode cutoff) else 0)=1
  rw [comparePRExact]
  by_cases h : unary legalPR n=1 <;> cases beforeCode n (rawCode cutoff) <;> simp [h]

def countableCompareRawPR : PR 1 :=
  let a := one first (.proj 0 : PR 1)
  let b := one second (.proj 0 : PR 1)
  chooseZero (one countableValidPR a) .zero
    (chooseZero (one countableValidPR b) .zero (two comparePR a b))

theorem countableCompareRawEval (n : Nat) :
    unary countableCompareRawPR n=
      if unary countableValidPR (Aperture.Batch.decode n).1=0 then 0
      else if unary countableValidPR (Aperture.Batch.decode n).2=0 then 0
      else test comparePR (Aperture.Batch.decode n).1 (Aperture.Batch.decode n).2 := by
  unfold unary countableCompareRawPR
  simp only [runChoose,runOne,runFirst,runSecond,runTwo]
  rfl

theorem countableCompareRawBit (n : Nat) : unary countableCompareRawPR n=0 ∨ unary countableCompareRawPR n=1 := by
  rw [countableCompareRawEval,comparePRExact]
  split
  · exact Or.inl rfl
  · split
    · exact Or.inl rfl
    · cases beforeCode (Aperture.Batch.decode n).1 (Aperture.Batch.decode n).2 <;> simp

theorem countableCompareRawExact (n : Nat) :
    unary countableCompareRawPR n=1 ↔
    unary countableValidPR (Aperture.Batch.decode n).1=1 ∧
    unary countableValidPR (Aperture.Batch.decode n).2=1 ∧
    test comparePR (Aperture.Batch.decode n).1 (Aperture.Batch.decode n).2=1 := by
  rw [countableCompareRawEval]
  rcases countableValidBit (Aperture.Batch.decode n).1 with ha|ha <;>
    rcases countableValidBit (Aperture.Batch.decode n).2 with hb|hb <;> simp [ha,hb]

theorem codeBefore (a b : Nat) :
    test comparePR a b=1 ↔ Indexed.LT (liftTerm (uncode a)) (liftTerm (uncode b)) := by
  rw [comparePRExact]
  change (if before (uncode a) (uncode b) then 1 else 0)=1 ↔ LT (uncode a) (uncode b)
  rw [←before_iff]
  by_cases h : before (uncode a) (uncode b)=true <;> simp [h]

end ClassicalBuchholz.FullNumeric

namespace OrdinalAnalysisAdaptersBuchholzMathlib436
open OrdinalAnalysis OrdinalAnalysis.Adapters
open OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive
open ClassicalBuchholz.FullNumeric
open Aperture.Batch Aperture.KB Aperture.Bridge Aperture.Code
open Aperture.Graded.PrimitiveDescent.Index
open ParameterFreeReaders.Buchholz (uncode code_uncode uncode_code code_injective)
local notation "rawCode" => ParameterFreeReaders.Buchholz.code

def fullNotation : OrdinalNotation :=
  OrdinalNotation.ofOrder ⟨fun n=>unary countableValidPR n=1,fun a b=>test comparePR a b=1⟩

instance fullWellOrdered : WellOrderedNotation fullNotation where
  irrefl := by intro a _ h; exact ClassicalBuchholz.Indexed.irrefl _ ((codeBefore a a).mp h)
  trans := by
    intro a b c _ _ _ h h'
    exact (codeBefore a c).mpr (ClassicalBuchholz.Indexed.trans ((codeBefore a b).mp h) ((codeBefore b c).mp h'))
  total := by
    intro a b _ _
    rcases ClassicalBuchholz.Indexed.trichotomy (liftTerm (uncode a)) (liftTerm (uncode b)) with h|h|h
    · exact Or.inr (Or.inl ((codeBefore a b).mpr h))
    · left
      exact (code_uncode a).symm.trans ((congrArg rawCode (lift_injective h)).trans (code_uncode b))
    · exact Or.inr (Or.inr ((codeBefore b a).mpr h))
  wf := by
    constructor
    let into := fun x : fullNotation.order.Carrier =>
      (⟨liftTerm (uncode x.val),(countableValidExact x.val).mp x.property⟩ : ClassicalBuchholz.Full.CountableTerm)
    apply Subrelation.wf _ (InvImage.wf into ClassicalBuchholz.Full.countableWF)
    intro a b h
    exact (codeBefore a.val b.val).mp h

instance fullEffective : EffectiveWellOrderedNotation fullNotation abi where
  toWellOrderedNotation := fullWellOrdered
  encoding := naturalEncoding
  pairDecoding := pairDecode
  decision := {
    legalIndex := serialFast countableValidPR
    compareIndex := serialFast countableCompareRawPR
    legalCheck := check_fastSerial _
    compareCheck := check_fastSerial _
    legalBit := fun n => by rw [denote_fastSerial]; exact countableValidBit n
    compareBit := fun n => by rw [denote_fastSerial]; exact countableCompareRawBit n
    legalExact := by
      intro n
      rw [denote_fastSerial]
      unfold rawLegal naturalEncoding fullNotation OrdinalNotation.ofOrder
      simp
    compareExact := by
      intro n
      rw [denote_fastSerial,countableCompareRawExact]
      unfold rawBefore naturalEncoding pairDecode fullNotation OrdinalNotation.ofOrder
      simp [decodeFast_eq]
      cases Aperture.Batch.decode n with
      | mk a b =>
        simp
  }

def fullKey : Adapters.AdapterKey := ⟨"Buchholz","generalized omega-index countable term order",none⟩
def fullProfile : Adapters.Profile fullKey OrdinalNotation := ⟨fullNotation⟩
instance fullProvidesWO : Adapters.Provides fullProfile WellOrderedNotation :=
  Adapters.provide _ _ fullWellOrdered
instance fullProvidesEffective : Adapters.Provides fullProfile
    (fun N => EffectiveWellOrderedNotation N abi) :=
  Adapters.provide _ _ fullEffective

#print axioms ClassicalBuchholz.FullNumeric.countableValidExact
#print axioms fullWellOrdered
#print axioms fullEffective
end OrdinalAnalysisAdaptersBuchholzMathlib436
