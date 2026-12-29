import SourceProofTransport.Source.StockNatReflReadyAllSource
import SourceProofTransport.Source.StockEqReflHigherSource

namespace StockEqReflReadyAllSource
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal
open StockTheoryLeafEnvelope StockPreparedReady StockIndexedCutTree.Full

theorem all {R : Root} {path : Site} (s : Sealed R path) (j : SortTy) (u : Tm)
    (rule : s.request.rule = .eqRefl j u) (hk : 1 < s.request.context.length) :
    let F := Lift.rootRowsFrom 0 s.request.target
    let roof := Lift.rootRowsFrom_bracket 0 s.request.target
    ∃ t, t.audit s.request.context.length s.request.target = true ∧
      construct s StockAllTheoryDirect.knownTheory = some ⟨s.request,StockLogicalBase.embed t⟩ ∧
      (prepareStart s StockAllTheoryDirect.knownTheory F roof).isSome = true := by
  cases j with
  | nat =>
    have own := StockEqReflHigherSource.original s .nat u rule
    obtain ⟨z,rfl,_⟩ := StockNatCovOfFrame.natTerm own.2.1
    exact StockNatReflReadyAllSource.all s z rule hk
  | set j =>
    obtain ⟨t,audit,exact⟩ := StockEqReflHigherSource.historical s j u rule
    let F := Lift.rootRowsFrom 0 s.request.target
    let B := Lift.rootRowsFrom_bracket 0 s.request.target
    have H := (readyFromProvider s B audit exact).1
    refine ⟨t,audit,H,?_⟩
    rw [prepareStartIff s _ F B,H]
    rfl

namespace Fixture
def root : Root := ⟨[0,0,0,2],.eqRefl (.set .cls) (.setVar .cls 1)⟩
theorem admitted : (reserve root []).isSome = true := by decide
def entry : Sealed root [] := ⟨(reserve root []).get admitted,Option.eq_some_of_isSome admitted⟩
theorem genuine : entry.request.rule = .eqRefl (.set .cls) (.setVar .cls 1) := by decide
theorem exactStarts : (prepareStart entry StockAllTheoryDirect.knownTheory
    (Lift.rootRowsFrom 0 entry.request.target) (Lift.rootRowsFrom_bracket 0 entry.request.target)).isSome = true := by
  obtain ⟨_,_,_,h⟩ := all entry (.set .cls) (.setVar .cls 1) genuine (by decide)
  exact h
end Fixture
end StockEqReflReadyAllSource
