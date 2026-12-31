import OrdinalAnalysisAdaptersAggregate436.AdmissionFuel
import ArithmeticCodingMathlib.FastUniversalFuel
import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.WitnessDatum
import OrdinalAnalysisAdaptersAggregate436.Generation
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
namespace NativeLongAsk.OrderSemantic.CompactDemo
open NativeLongAsk NativeLongAsk.OrderFormation OrdinalAnalysis
/-- One opaque order input and one declared kind. This is a compact
signature of the original formation algebra, not its full root clock
signature. -/
def signature : Signature := ⟨[.star],[I],I⟩
def stage (n : Nat) : Option Term :=
  ((semanticAlgebra 0).synth 1 n signature).map (·.term)
def thirdTerm : Term :=
  .app (.app (.var 1) (.var 0)) (.app (.app (.var 1) (.var 0)) (.var 0))




/-- An actual ordinary countable sum of singleton orders.
The argument is a Church numeral, but the closure returns the stored one. -/
def omegaValue : Value := .indexed (.closure (.var 1) [.one])
def outputValue : Value := .add omegaValue (.add omegaValue omegaValue)

def evaluateStage (n : Nat) : Option Value := do
  let t ← stage n
  runFuel 50 (.eval t [omegaValue,.plus])

theorem stageThreeEvaluates (h : stage 3=some thirdTerm) : evaluateStage 3=some outputValue := by
  rw [evaluateStage,h]
  rfl

theorem outputMeaning : Meaning outputValue
    (RelationalOrder.addition
      (RelationalOrder.indexedSum RelationalOrder.natural (fun _=>RelationalOrder.singleton))
      (RelationalOrder.addition
        (RelationalOrder.indexedSum RelationalOrder.natural (fun _=>RelationalOrder.singleton))
        (RelationalOrder.indexedSum RelationalOrder.natural (fun _=>RelationalOrder.singleton)))) := by
  have h : Meaning omegaValue (RelationalOrder.indexedSum RelationalOrder.natural (fun _=>RelationalOrder.singleton)) :=
    .indexed (v:=fun _=>.one) (fun _=>.closure (.var rfl)) (fun _=>.one)
  exact .add h (.add h h)

def sourcePosition (n : Nat) : Address := .indexed n .unit
def imagePosition (n : Nat) : Address := .left (sourcePosition n)
theorem sourceAdmitted (n : Nat) : Admits omegaValue (sourcePosition n) :=
  .indexed (.closure (.var rfl)) .one
theorem imageAdmitted (n : Nat) : Admits outputValue (imagePosition n) :=
  .left (sourceAdmitted n)
theorem embeddingExact (a b : Nat) :
    Address.before (imagePosition a) (imagePosition b)=decide (a<b) := by
  simp [imagePosition,sourcePosition,Address.before]
theorem imageInjective : Function.Injective imagePosition := by
  intro a b h
  simpa [imagePosition,sourcePosition] using h

/-- The actual existing ground join's left code, not a new oracle. -/
theorem sameJoinMap :
    EffectiveAddressEmbedding omegaValue outputValue leftTagCode :=
  leftTagEmbedding _ _
theorem sameJoinMapExact (n : Nat) :
    leftTagCode.eval (sourcePosition n).code=Part.some (imagePosition n).code :=
  leftTagCodeEval _

def checkedRow (n : Nat) : Nat × Nat × Bool :=
  ((sourcePosition n).code,(imagePosition n).code,
    admitFuel 50 outputValue (imagePosition n))

def rows : List (Nat × Nat × Bool) := (List.range 5).map checkedRow
open Aperture.ComputabilityBridge.RecursiveReceipt
def numericRows : List (Nat × Nat × Option Nat) := (List.range 5).map (fun n=>
  ((sourcePosition n).code,(imagePosition n).code,fastFuel 10000 leftTagCode (sourcePosition n).code))
-- A depth bound is not a numerical magnitude bound. The first test
-- uses the exact numerical code of successor, the next two of double
-- successor.
#eval universalFast 2 (Encodable.encode Nat.Partrec.Code.succ) 1000000000
#eval universalFast 1 (Encodable.encode (.comp .succ .succ : Machine)) 1000000000
#eval universalFast 3 (Encodable.encode (.comp .succ .succ : Machine)) 1000000000
#eval evaluateStage 3
#eval numericRows
#eval stage 3
#eval rows
#eval Address.before (imagePosition 2) (imagePosition 3)
#eval Address.before (imagePosition 3) (imagePosition 2)
#print axioms stageThreeEvaluates
#print axioms sameJoinMap
#print axioms sameJoinMapExact
#print axioms embeddingExact
#print axioms outputMeaning
end NativeLongAsk.OrderSemantic.CompactDemo
