import StockPAAllShape
import StockRetainedPAQuote

namespace StockRetainedAllPABits
open Z3Source RichGentzen RichGentzen.Signed
open StockTheoryLeafEnvelope (Root Sealed)

theorem exact {R : Root} {path : Site} (s : Sealed R path) (a : PAAxiom)
    (hk : 1 < s.request.context.length) (tag : s.request.rule = .pa a) :
    let C := s.request.target
    let t := StockPALeavesSymbolicSix.kit C a
    let b := StockPABitTableChecked.bits a
    let w := 1+bound C+b.2
    StockRetainedTheory.constructRetained s = some ⟨s.request,StockLogicalBase.embed t⟩ ∧
    t.audit s.request.context.length C = true ∧
    (∀ e ∈ StockLiteralBitBound.treeExpr t, StockQuoteSyntaxSizes.units e ≤ b.1 ∧ StockReceiptFieldBound.highest e < w) ∧
    StockPABitPrototype.peak t < w ∧
    StockLiteralBitBound.materialBits w t ≤ StockPAAllShape.bitQuote C a := by
  have ⟨literal,_,audit⟩ := StockRetainedPAQuote.selectedAccepted s a hk tag
  exact ⟨literal,audit,StockPAAllShape.bytes s.request.target a⟩

#print axioms exact
end StockRetainedAllPABits
