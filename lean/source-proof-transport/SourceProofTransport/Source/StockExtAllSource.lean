import SourceProofTransport.Source.StockExtUniformReady
import SourceProofTransport.Source.StockSourceRoofWell

/-! Every genuinely issued original Ext leaf at any finite sort; no
external literal well-typing assumption or supplied material. -/
namespace StockExtAllSource
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal
open StockTheoryLeafEnvelope StockPreparedReady
open StockIndexedCutTree (Frame bracket)
open StockIndexedCutTree.Full

theorem minimum {R : Root} {path : Site} (s : Sealed R path) (t : SortTy)
    (rule : s.request.rule = .ext t) : 1 < s.request.context.length := by
  obtain ⟨N,q,_,infer',a⟩ := StockTheorySourceView.ownView s
  have e : N.proof = .ext t := StockTheorySourceView.extOrigin (a.sourceRule.trans (congrArg some rule))
  rw [e,← a.context] at infer'
  unfold infer at infer'
  split at infer'
  · rename_i port
    have go : t.level+1 < s.request.context.length := of_decide_eq_true port
    omega
  · contradiction

theorem all {R : Root} {path : Site} (s : Sealed R path) (t : SortTy)
    (rule : s.request.rule = .ext t) :
    let F := Lift.rootRowsFrom 0 s.request.target
    let roof := Lift.rootRowsFrom_bracket 0 s.request.target
    ∃ p : Tree, p.audit s.request.context.length s.request.target = true ∧
      construct s StockExtUniformReady.provider = some ⟨s.request,StockLogicalBase.embed p⟩ ∧
      (prepareStart s StockExtUniformReady.provider F roof).isSome = true :=
  StockExtUniformReady.original s t rule (StockSourceRoofWell.issued s (minimum s t rule)) _ _

end StockExtAllSource
