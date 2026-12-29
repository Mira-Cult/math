import SourceProofTransport.Source.StockCompNatReadyAllSource
import SourceProofTransport.Source.StockCompSetHistorical

/-! One actual source-to-Ready theorem, using the historical provider
unchanged, uniformly through all finite source orders. -/
namespace StockCompReadyAllSource
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal
open StockTheoryLeafEnvelope StockPreparedReady
open StockIndexedCutTree.Full

theorem all {R : Root} {path : Site} (s : Sealed R path) (j : SortTy) (a : Fm)
    (rule : s.request.rule = .comp j a) :
    let F := Lift.rootRowsFrom 0 s.request.target
    let roof := Lift.rootRowsFrom_bracket 0 s.request.target
    ∃ t, t.audit s.request.context.length s.request.target = true ∧
      construct s StockAllTheoryDirect.knownTheory = some ⟨s.request,StockLogicalBase.embed t⟩ ∧
      (prepareStart s StockAllTheoryDirect.knownTheory F roof).isSome = true := by
  cases j with
  | nat => exact StockCompNatReadyAllSource.all s a rule
  | set j =>
    obtain ⟨t,audit,provided⟩ := StockCompSetHistorical.exactLiteral s j a rule
    have historical : StockAllTheoryDirect.knownTheory s.request = some ⟨s.request,StockLogicalBase.embed t⟩ := by
      unfold StockAllTheoryDirect.knownTheory
      rwa [rule]
    let F := Lift.rootRowsFrom 0 s.request.target
    let B := Lift.rootRowsFrom_bracket 0 s.request.target
    have H := (readyFromProvider s B audit historical).1
    refine ⟨t,audit,H,?_⟩
    rw [prepareStartIff s _ F B,H]
    rfl

namespace Fixture

def motive : Fm := .all (.set .cls)
  (.imp (.mem .cls (Tm.var0 .cls) (Tm.var0 (.set .cls)))
    (.ex .real (.mem .nat (.num .zero) (Tm.var0 .real))))
def root : Root := ⟨[0,0,1,0],.comp .cls motive⟩
theorem admitted : (reserve root []).isSome = true := by decide
def entry : Sealed root [] := ⟨(reserve root []).get admitted,Option.eq_some_of_isSome admitted⟩
theorem genuine : entry.request.rule = .comp .cls motive := by decide
theorem exactStarts : (prepareStart entry StockAllTheoryDirect.knownTheory
    (Lift.rootRowsFrom 0 entry.request.target) (Lift.rootRowsFrom_bracket 0 entry.request.target)).isSome = true := by
  obtain ⟨_,_,_,h⟩ := all entry .cls motive genuine
  exact h

end Fixture
end StockCompReadyAllSource
