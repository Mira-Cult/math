import SourceProofTransport.Source.StockPreparedReady
import SourceProofTransport.Source.StockCompNatRender

/-! Exact original finite-order Nat Comp strict provider and all14 Ready.
Only original source seal supplied; no Native authorization. -/
namespace StockCompNatReadyAllSource
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal
open StockTheoryLeafEnvelope StockPreparedReady
open StockIndexedCutTree.Full

theorem all {R : Root} {path : Site} (s : Sealed R path) (a : Fm)
    (rule : s.request.rule = .comp .nat a) :
    let F := Lift.rootRowsFrom 0 s.request.target
    let roof := Lift.rootRowsFrom_bracket 0 s.request.target
    ∃ t, t.audit s.request.context.length s.request.target = true ∧
      construct s StockAllTheoryDirect.knownTheory = some ⟨s.request,StockLogicalBase.embed t⟩ ∧
      (prepareStart s StockAllTheoryDirect.knownTheory F roof).isSome = true := by
  obtain ⟨t,audit,provided⟩ := StockCompNatRender.complete s a rule
  have exactKit : StockAllTheoryDirect.knownTheory s.request = some ⟨s.request,StockLogicalBase.embed t⟩ := by
    unfold StockAllTheoryDirect.knownTheory
    rwa [rule]
  let F := Lift.rootRowsFrom 0 s.request.target
  let B := Lift.rootRowsFrom_bracket 0 s.request.target
  have H := (readyFromProvider s B audit exactKit).1
  refine ⟨t,audit,H,?_⟩
  rw [prepareStartIff s _ F B,H]
  rfl

namespace Fixture
def motive : Fm :=
  .all .real (.imp
    (.mem .nat (.num (.add (.var 0) (.var 1))) (.setVar .nat 0))
    (.ex .cls (.mem .real (.setVar .nat 0) (.setVar .real 0))))

def root : Root := ⟨[1,0,0,0],.comp .nat motive⟩
theorem admitted : (reserve root []).isSome = true := by decide
def entry : Sealed root [] := ⟨(reserve root []).get admitted,Option.eq_some_of_isSome admitted⟩
theorem owned : entry.request.rule = .comp .nat motive := by decide

theorem exactStarts :
    (prepareStart entry StockAllTheoryDirect.knownTheory
      (Lift.rootRowsFrom 0 entry.request.target) (Lift.rootRowsFrom_bracket 0 entry.request.target)).isSome = true := by
  obtain ⟨_,_,_,q⟩ := StockCompNatReadyAllSource.all entry motive owned
  exact q

end Fixture
end StockCompNatReadyAllSource
