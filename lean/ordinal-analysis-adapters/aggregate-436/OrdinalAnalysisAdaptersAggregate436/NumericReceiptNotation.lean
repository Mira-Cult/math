import OrdinalAnalysisAdaptersAggregate436.NumericReceiptOrder
import OrdinalAnalysis.VerifiedNotation
import OrdinalAnalysisAdaptersAggregate436.SemanticProfile
import OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursiveABI
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrdinalAnalysis
open Aperture.Bridge Aperture.Code
open Aperture.Batch (encode decode decodeFast_eq)
open Aperture.Graded.PrimitiveDescent.Index (serial)
open OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive

/-- The fixed all-natural, padded order, not an ordinal extracted
from the proof system. Every natural code is legal; valid semantic
positions lie in the final segment. -/
def paddedReceiptNotation (v : Value) : OrdinalNotation where
  Code := Nat
  order := ⟨fun _=>True,paddedReceiptLT (valueCode (eraseVal v))⟩

theorem AddressRep.paddedNotationWF {v : Value} {A : RelationalOrder.{0}} (e : AddressRep v A)
    (hA : WellFounded A.lt) : WellOrderedNotation (paddedReceiptNotation v) where
  irrefl a _ := e.paddedOrder.irrefl a
  trans a b c _ _ _ := e.paddedOrder.trans a b c
  total a b _ _ := e.paddedOrder.total a b
  wf := ⟨InvImage.wf Subtype.val (e.paddedReceiptWF hA)⟩

def paddedReceiptUnaryPR (code : Nat) : PR 1 :=
  two (paddedReceiptBeforePR code) (one first (.proj 0)) (one second (.proj 0))

theorem paddedReceiptUnaryExact (code z : Nat) :
    unary (paddedReceiptUnaryPR code) z=test (paddedReceiptBeforePR code) (decode z).1 (decode z).2 := by
  unfold paddedReceiptUnaryPR unary
  rw [runTwo,runOne,runFirst,runOne,runSecond]
  rfl

theorem paddedReceiptComparisonBit (code a b : Nat) :
    test (paddedReceiptBeforePR code) a b=0 ∨ test (paddedReceiptBeforePR code) a b=1 := by
  have h : test (paddedReceiptBeforePR code) a b=
    (if unary (positionValidPR code) a=0 then if unary (positionValidPR code) b=0 then
      (if a<b then 1 else 0) else 1 else if unary (positionValidPR code) b=0 then 0
      else test addressTotalComparePR (decode a).1 (decode b).1) := by
    unfold paddedReceiptBeforePR test
    simp only [runChoose,runOne,runLt,runTwo,runConstant,runFirst,PR.eval,cons]
    rfl
  rw [h,addressTotalCompareExact]
  by_cases ha:unary (positionValidPR code) a=0 <;> by_cases hb:unary (positionValidPR code) b=0 <;>
    by_cases hab:a<b <;> cases hc : Address.numericBefore (decode a).1 (decode b).1 <;>
      simp [ha,hb,hab]

def paddedReceiptDecision (v : Value) :
    Capability.Realization.RawArithmeticDecision (paddedReceiptNotation v).order naturalEncoding abi pairDecode where
  legalIndex := serial (constant 1 : PR 1)
  compareIndex := serial (paddedReceiptUnaryPR (valueCode (eraseVal v)))
  legalCheck := check_serial _
  compareCheck := check_serial _
  legalBit n := .inr (by rw [denote_serial];exact runConstant _ _)
  compareBit n := by
    rw [denote_serial,paddedReceiptUnaryExact]
    exact paddedReceiptComparisonBit _ _ _
  legalExact n := by
    rw [denote_serial]
    simp [rawLegal,naturalEncoding,paddedReceiptNotation,unary,runConstant]
  compareExact n := by
    rw [denote_serial,paddedReceiptUnaryExact,paddedReceiptBeforeExact]
    simp [pairDecode,decodeFast_eq,rawBefore,naturalEncoding,paddedReceiptNotation]
    cases decode n
    rename_i a b
    simp only [Prod.mk.injEq]
    constructor
    · intro h; exact ⟨a,b,⟨rfl,rfl⟩,h⟩
    · rintro ⟨_,_,⟨rfl,rfl⟩,h⟩;exact h

@[instance_reducible] def AddressRep.paddedEffectiveWF {v : Value} {A : RelationalOrder.{0}} (e : AddressRep v A)
    (h : WellFounded A.lt) : EffectiveWellOrderedNotation (paddedReceiptNotation v) abi where
  toWellOrderedNotation := e.paddedNotationWF h
  encoding := naturalEncoding
  pairDecoding := pairDecode
  decision := paddedReceiptDecision v

/-- Check a finite root computation receipt against its exact
erased task. This is also a literal PR two-input predicate. -/
def evalPairPR : PR 2 :=
  eqIf (one evalReceiptPR (.proj 0)) (constant 1)
    (eqIf (one first (one pred (.proj 0))) (.proj 1) (constant 1) .zero) .zero

theorem evalPairExact (r q : Nat) :
    test evalPairPR r q=1 ↔ unary evalReceiptPR r=1 ∧ receiptTask r=q := by
  unfold evalPairPR test
  simp only [runEq,runOne,runConstant,runFirst,runPred,PR.eval,cons]
  change (if unary evalReceiptPR r=1 then if receiptTask r=q then 1 else 0 else 0)=1 ↔ _
  by_cases h:unary evalReceiptPR r=1 <;> by_cases hq:receiptTask r=q <;> simp [h,hq]

def stageTaskCode (t : Term) : Nat := taskCode (eraseTask (.eval t primitiveEnv))

theorem stageLeastReceipt {t : Term} {v : Value} (h : Eval t primitiveEnv v) :
    ∃ r,test (leastAccept evalPairPR) r (stageTaskCode t)=1 := by
  obtain ⟨r,hr,hq,_⟩ := h.erases.receiptComplete
  exact leastAcceptExists _ _ ⟨r,(evalPairExact _ _).mpr ⟨hr,hq⟩⟩

theorem stageReceiptOutput {t : Term} {v : Value} {r : Nat} (h : Eval t primitiveEnv v)
    (hr : test (leastAccept evalPairPR) r (stageTaskCode t)=1) :
    receiptValue r=valueCode (eraseVal v) := by
  obtain ⟨he,hq⟩ := (evalPairExact _ _).mp ((leastAcceptExact _ _ _).mp hr).1
  obtain ⟨w,hw,eq⟩ := evalReceiptSound _ (eraseTask (.eval t primitiveEnv)) he hq
  rw [SRun.unique hw h.erases] at eq
  exact eq

/-- Every actually emitted aggregate stage has an effective all-N PR
presentation. Its value-code parameter is obtained by least-receipt
search on the executable ordinary stage term. No object-theory
derivability assertion is made here. -/
theorem actualStageNumericNotation {g b : Nat} {t : Term}
    (h : ordinarySemanticStage g b=some t) :
    ∃ (v : Value) (A : RelationalOrder.{0}) (r : Nat),
      Eval t primitiveEnv v ∧ Meaning v A ∧
      test (leastAccept evalPairPR) r (stageTaskCode t)=1 ∧
      receiptValue r=valueCode (eraseVal v) ∧
      Nonempty (EffectiveWellOrderedNotation (paddedReceiptNotation v) abi) ∧
      WellFounded (fun a b=>test (paddedReceiptBeforePR (receiptValue r)) a b=1) := by
  obtain ⟨_,_,p,_,he,hm⟩ := OrdinalAnalysisAdaptersAggregate436.SemanticProfile.ordinaryStageTypedMeaning h
  obtain ⟨r,hr⟩ := stageLeastReceipt he
  have hv := stageReceiptOutput he hr
  obtain ⟨e⟩ := hm.addressRep
  exact ⟨potentialValue p,potentialOrder p,r,he,hm,hr,hv,⟨e.paddedEffectiveWF hm.wf⟩,
    by rw [hv];exact e.paddedPRWF hm.wf⟩

#print axioms actualStageNumericNotation
#print axioms AddressRep.paddedEffectiveWF
#print axioms paddedReceiptDecision
end NativeLongAsk.OrderSemantic