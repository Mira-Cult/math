import SourceProofTransport.Source.StockIndCheckedShell
import SourceProofTransport.Source.StockExtPreparedReady
import SourceProofTransport.Source.StockNatMatrixCov

/-! Assemble the actual original-source Ind provider from both live
directional covariance proofs and constructor-local scope checks.
No assembled output or root audit supplied by the premises. -/
namespace StockIndPreparedReady
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal
open StockTheoryLeafEnvelope
open StockIndCheckedShell StockIndPlugRoute StockPreparedReady
open StockIndexedCutTree (Frame bracket)

theorem samePrepared {r : Request} (p : StockIndMatrixEnvelope.Prepared r) :
    StockIndMatrixEnvelope.sealPlan r = some p := by
  unfold StockIndMatrixEnvelope.sealPlan
  split
  · rename_i e
    have h := p.issued
    rw [e] at h
    contradiction
  · rename_i q e
    have h := p.issued
    rw [e] at h
    have eq : q = p.plan := Option.some.inj h
    cases p
    cases eq
    rfl

/-- Head conditions and two ordered slots for the actual prepared
compiler skeleton. The geometry does not depend on the material
returned by an unrelated or swapped branch. -/
structure Local {r : Request} (p : StockIndMatrixEnvelope.Prepared r)
    (a b : StockIndMatrixEnvelope.SiteHole)
    (C : Br) (A B : E) (outer left right f : Tree → Tree) : Prop where
  roster : p.plan.holes = [a,b]
  outerCheck : Shell r.context.length r.target C outer
  principal : neg (.conj A B) ∈ C
  leftCheck : Shell r.context.length (neg A::C) a.work.roof left
  rightCheck : Shell r.context.length (neg B::C) b.work.roof right
  first : Route r.target a.work.roof p.plan.draft a.path f
  second : ∀ x, Route r.target b.work.roof (f x) b.path
    (fun y => outer (.andF A B (left x) (right y)))

theorem completes {R : Root} {path : Site} (s : Sealed R path) (φ : Fm)
    (rule : s.request.rule = .ind φ)
    {p : StockIndMatrixEnvelope.Prepared s.request} {a b : StockIndMatrixEnvelope.SiteHole}
    {C : Br} {A B : E} {outer left right f : Tree → Tree}
    (localCert : Local p a b C A B outer left right f)
    {u v : Tree}
    (ownForward : StockNatMatrixCov.serveCov a.work = some u)
    (ownReverse : StockNatMatrixCov.serveCov b.work = some v)
    (uAudit : u.audit s.request.context.length a.work.roof = true)
    (vAudit : v.audit s.request.context.length b.work.roof = true)
    (wellRoot : well s.request.context.length s.request.target = true)
    (F : Frame) (roof : bracket F = s.request.target) :
    let out := outer (.andF A B (left u) (right v))
    out.audit s.request.context.length s.request.target = true ∧
    construct s StockAllTheoryDirect.knownTheory =
      some ⟨s.request,StockLogicalBase.embed out⟩ ∧
    (prepareStart s StockAllTheoryDirect.knownTheory F roof).isSome = true := by
  let out := outer (.andF A B (left u) (right v))
  have done := finishExact p localCert.roster uAudit vAudit localCert.outerCheck localCert.principal
    localCert.leftCheck localCert.rightCheck localCert.first localCert.second wellRoot
  have finished : StockIndMatrixEnvelope.finish s.request p u v = some out := done.1
  have audit : out.audit s.request.context.length s.request.target = true := done.2
  obtain ⟨sealed,requestEq,reseal⟩ := StockExtPreparedReady.exactDispatchSeal s
  have served : StockNatMatrixCov.serveInd sealed = some out := by
    unfold StockNatMatrixCov.serveInd
    rw [requestEq,samePrepared p]
    simp [localCert.roster,ownForward,ownReverse,finished]
  have known : StockAllTheoryDirect.knownTheory s.request =
      some ⟨s.request,StockLogicalBase.embed out⟩ := by
    simp [StockAllTheoryDirect.knownTheory,StockTheoryNatCovKits.knownTheory,
      StockTheoryNatCovKits.knownInd,rule,reseal,requestEq,served]
  have install := (readyFromProvider s roof audit known).1
  exact ⟨audit,install,by rw [prepareStartIff,install]; rfl⟩

end StockIndPreparedReady
