import SourceProofTransport.Source.StockIndLocalGeneric
import SourceProofTransport.Source.StockNatCovInduction

/-! Exact source join for arbitrary authored matrices whose source
preparation yields two syntactically licensed matrix frames. Existing
Ind proof-only provider is unchanged, with no clock/debit assumptions. -/
namespace StockIndAuthoredReady
open Z3Source RichGentzen RichGentzen.Signed
open StockTheoryLeafEnvelope (Sealed Root nominal)
open StockNatCovInduction StockIndMatrixEnvelope StockIndOuterShell StockIndInvShell
open StockIndLocalGeneric StockIndPreparedReady StockPreparedReady
open StockIndexedCutTree (Frame bracket)

structure Work (r : Cov) : Prop where
  kpos : 1 < r.owner.context.length
  well : well r.owner.context.length r.roof = true
  entry : ∃ H, StockNatMatrixCov.initial r = some H ∧
    Cap r.owner.context.length H r.matrix r.roof ∧ Ports H r.matrix r.roof 3 0

theorem actualWork {r : Cov} (S : Work r) :
    ∃ u, StockNatMatrixCov.serveCov r = some u ∧ u.audit r.owner.context.length r.roof = true := by
  obtain ⟨H,chosen,licensed,ports⟩ := S.entry
  obtain ⟨p,u,e,solve,audit⟩ := serves S.kpos S.well licensed ports
  exact ⟨u,by simp [StockNatMatrixCov.serveCov,chosen,e,solve,bind,Option.bind],audit⟩

theorem finishes {R : Root} {path : Site} (s : Sealed R path) (φ : Fm)
    (rule : s.request.rule = .ind φ) (P S Z : E) (T : Tree) (p : Prepared s.request)
    (skeleton : p.plan = StockIndPrepareTotal.blueprint s.request φ P S Z T)
    (hk : 1 < s.request.context.length)
    (w : OK s.request.context.length [] (W P) (.obj 1))
    (head : neg (.arr Z (.arr (Step P S) (Goal P))) ∈ s.request.target)
    (yes : (StockIndOuterShell.yes s.request P S Z).check s.request.context.length
      (StockPALeavesSymbolicSix.rightT (Guard P) (callA s.request P S Z) (StockIndOuterShell.V s.request P S Z)) = true)
    (step : T.check s.request.context.length (neg (.induct (W P))::StockIndPrepareTotal.invRoof s.request P S Z) = true)
    (first : Work (AJob s.request φ P S Z).work)
    (second : Work (BJob s.request φ P S Z).work)
    (countA : (AJob s.request φ P S Z).work.owner.context = s.request.context)
    (countB : (BJob s.request φ P S Z).work.owner.context = s.request.context)
    (wf : well s.request.context.length s.request.target = true)
    (F : Frame) (roof : bracket F = s.request.target) :
    ∃ u : Tree, u.audit s.request.context.length s.request.target = true ∧
      StockTheoryLeafEnvelope.construct s StockAllTheoryDirect.knownTheory =
        some ⟨s.request,StockLogicalBase.embed u⟩ ∧
      (prepareStart s StockAllTheoryDirect.knownTheory F roof).isSome = true := by
  have Q := localOfBlueprint s.request φ P S Z T p skeleton hk w head yes step
  obtain ⟨l,pl,la⟩ := actualWork first
  obtain ⟨r,pr,ra⟩ := actualWork second
  rw [countA] at la
  rw [countB] at ra
  exact ⟨_,completes s φ rule Q pl pr la ra wf F roof⟩

end StockIndAuthoredReady
