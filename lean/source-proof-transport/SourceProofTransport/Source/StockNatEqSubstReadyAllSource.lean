import SourceProofTransport.Source.StockPreparedReady
import SourceProofTransport.Source.StockEqSubstNatSourceReady

namespace StockNatEqSubstReadyAllSource
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal
open StockTheoryLeafEnvelope StockPreparedReady StockIndexedCutTree.Full

theorem all {R : Root} {path : Site} (s : Sealed R path) (x y : NumTm) (a : Fm)
    (rule : s.request.rule = .eqSubst .nat (.num x) (.num y) a) (k : 1 < s.request.context.length) :
    let F := Lift.rootRowsFrom 0 s.request.target
    let roof := Lift.rootRowsFrom_bracket 0 s.request.target
    ∃ t, t.audit s.request.context.length s.request.target = true ∧
      construct s StockAllTheoryDirect.knownTheory = some ⟨s.request,StockLogicalBase.embed t⟩ ∧
      (prepareStart s StockAllTheoryDirect.knownTheory F roof).isSome = true := by
  obtain ⟨t,audit,provided⟩ := StockEqSubstNatSourceReady.complete s x y a rule k
  let F := Lift.rootRowsFrom 0 s.request.target
  let B := Lift.rootRowsFrom_bracket 0 s.request.target
  have H := (readyFromProvider s B audit provided).1
  refine ⟨t,audit,H,?_⟩
  rw [prepareStartIff s _ F B,H]
  rfl

namespace Fixture

def x : NumTm := .add (.var 0) .zero
def y : NumTm := .succ (.var 0)
def motive : Fm := .all .real (.imp (.memN (.var 0) 0) (.memN (.var 1) 0))
def root : Root := ⟨[1,0,0],.eqSubst .nat (.num x) (.num y) motive⟩

theorem admitted : (reserve root []).isSome = true := by decide
def entry : Sealed root [] := ⟨(reserve root []).get admitted,Option.eq_some_of_isSome admitted⟩
theorem genuine : entry.request.rule = .eqSubst .nat (.num x) (.num y) motive := by decide
theorem exactStarts : (prepareStart entry StockAllTheoryDirect.knownTheory
    (Lift.rootRowsFrom 0 entry.request.target) (Lift.rootRowsFrom_bracket 0 entry.request.target)).isSome = true := by
  obtain ⟨_,_,_,h⟩ := all entry x y motive genuine (by decide)
  exact h

end Fixture
end StockNatEqSubstReadyAllSource
