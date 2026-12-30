import SourceProofTransport.Source.StockRetainedTheory

/-! The retained provider's ordinary exact audit does not require a price bound. -/
namespace StockRetainedTheory
open Z3Source RichGentzen
open StockTheoryLeafEnvelope (Root Sealed)

theorem auditRetained {R : Root} {p : Site} (s : Sealed R p)
    (hk : 1 < s.request.context.length) :
    ∃ t : Tree, constructRetained s = some ⟨s.request,StockLogicalBase.embed t⟩ ∧
      t.audit s.request.context.length s.request.target = true := by
  obtain ⟨t,ok,_,installed⟩ := StockUnifiedSourceReceipt.returned s hk
  exact ⟨t,(constructExact s).trans installed,ok⟩

#print axioms auditRetained
end StockRetainedTheory
