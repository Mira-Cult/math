import SourceProofTransport.Source.StockPreparedReady
import SourceProofTransport.Source.StockNatReflAllSource

namespace StockNatReflReadyAllSource
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal
open StockTheoryLeafEnvelope StockPreparedReady
open StockIndexedCutTree.Full

theorem all {R : Root} {path : Site} (s : Sealed R path) (a : NumTm)
    (rule : s.request.rule = .eqRefl .nat (.num a)) (k : 1 < s.request.context.length) :
    let F := Lift.rootRowsFrom 0 s.request.target
    let roof := Lift.rootRowsFrom_bracket 0 s.request.target
    ∃ t, t.audit s.request.context.length s.request.target = true ∧
      construct s StockAllTheoryDirect.knownTheory = some ⟨s.request,StockLogicalBase.embed t⟩ ∧
      (prepareStart s StockAllTheoryDirect.knownTheory F roof).isSome = true := by
  obtain ⟨t,audit,provided⟩ := StockNatReflAllSource.prepared s a rule k
  let F := Lift.rootRowsFrom 0 s.request.target
  let B := Lift.rootRowsFrom_bracket 0 s.request.target
  have H := (readyFromProvider s B audit provided).1
  refine ⟨t,audit,H,?_⟩
  rw [prepareStartIff s _ F B,H]
  rfl

end StockNatReflReadyAllSource
