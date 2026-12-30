import StockPAFamiliesShift
import StockPANumberClosedShift
import StockPABitTableChecked

namespace StockPAAllShape
open Z3Source RichGentzen RichGentzen.Signed
open StockPAOuterShift StockPAFamiliesShift StockPAIdentityLeavesShift StockPAZeroShift

theorem rigid {n : Nat} {C D : Br} (h : StockScopeFieldShift.Aligned n C D) (tag : PAAxiom) :
    StockPALeavesSymbolicSix.kit C tag = tree n (StockPALeavesSymbolicSix.kit D tag) := by
  cases tag
  · exact neZero h
  · exact injection h false
  · exact addZero h false
  · exact arithmetic (fun v _ _ h => StockPANumberClosedShift.transport v h) h false false
  · exact mulZero h false
  · exact arithmetic (fun v _ _ h => StockPANumberClosedShift.transport v h) h true false

def bitQuote (C : Br) (tag : PAAxiom) : Nat :=
  StockPABitPrototype.upper (StockPABitTableChecked.bits tag) (StockPAProfileQuote.quote tag) (bound C)

theorem bytes (C : Br) (tag : PAAxiom) :
    let p := StockPALeavesSymbolicSix.kit C tag
    let b := StockPABitTableChecked.bits tag
    let w := 1+bound C+b.2
    (∀ e ∈ StockLiteralBitBound.treeExpr p, StockQuoteSyntaxSizes.units e ≤ b.1 ∧ StockReceiptFieldBound.highest e < w) ∧
    StockPABitPrototype.peak p < w ∧ StockLiteralBitBound.materialBits w p ≤ bitQuote C tag := by
  have checked := StockPABitPrototype.shapeBound tag C (rigid (StockScopeFieldShift.base C) tag)
  dsimp only [bitQuote]
  simpa only [StockPABitTableChecked.witness] using checked

#print axioms rigid
#print axioms bytes
end StockPAAllShape
