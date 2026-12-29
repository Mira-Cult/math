import SourceProofTransport.Source.StockNatEqSubstReadyAllSource
import SourceProofTransport.Source.StockEqSubstHigherHistorical

namespace StockEqSubstReadyAllSource
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal
open StockTheoryLeafEnvelope StockPreparedReady StockIndexedCutTree.Full

theorem all {R : Root} {path : Site} (s : Sealed R path) (j : SortTy) (x y : Tm) (a : Fm)
    (rule : s.request.rule = .eqSubst j x y a) (hk : 1 < s.request.context.length) :
    let F := Lift.rootRowsFrom 0 s.request.target
    let roof := Lift.rootRowsFrom_bracket 0 s.request.target
    ∃ t, t.audit s.request.context.length s.request.target = true ∧
      construct s StockAllTheoryDirect.knownTheory = some ⟨s.request,StockLogicalBase.embed t⟩ ∧
      (prepareStart s StockAllTheoryDirect.knownTheory F roof).isSome = true := by
  cases j with
  | nat =>
    have own := StockEqSubstSourcePorts.source s .nat x y a rule
    obtain ⟨nx,rfl,_⟩ := StockNatCovOfFrame.natTerm own.left
    obtain ⟨ny,rfl,_⟩ := StockNatCovOfFrame.natTerm own.right
    exact StockNatEqSubstReadyAllSource.all s nx ny a rule hk
  | set j =>
    obtain ⟨t,audit,exact⟩ := StockEqSubstHigherHistorical.exactLiteral s j x y a rule
    let F := Lift.rootRowsFrom 0 s.request.target
    let B := Lift.rootRowsFrom_bracket 0 s.request.target
    have H := (readyFromProvider s B audit exact).1
    refine ⟨t,audit,H,?_⟩
    rw [prepareStartIff s _ F B,H]
    rfl

namespace Fixture

def root : Root := StockSetMatrixCov.Smoke.original
theorem admitted : (reserve root []).isSome = true := by decide
def entry : Sealed root [] := ⟨(reserve root []).get admitted,Option.eq_some_of_isSome admitted⟩
theorem genuine : entry.request.rule = .eqSubst .real (.setVar .nat 0) (.setVar .nat 1) (.memR 0 0) := by decide
theorem exactStarts : (prepareStart entry StockAllTheoryDirect.knownTheory
    (Lift.rootRowsFrom 0 entry.request.target) (Lift.rootRowsFrom_bracket 0 entry.request.target)).isSome = true := by
  obtain ⟨_,_,_,h⟩ := all entry .real (.setVar .nat 0) (.setVar .nat 1) (.memR 0 0) genuine (by decide)
  exact h

end Fixture
end StockEqSubstReadyAllSource
