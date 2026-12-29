import SourceProofTransport.Lazy.StockLazyUnifiedFrontBad
import SourceProofTransport.Source.StockAllTheoryReadyUnified

set_option warningAsError true

namespace StockLazyUnifiedFront
open RichGentzen StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCommand

theorem Pending.originalPolicyTotal {R : Root} {k : Nat} {C : Frame} (hk : 1 < k)
    (p : Pending R k C) :
    ∃ q : Cmd (Code R k) k C, p.attempt StockAllTheoryReadyUnified.policy = some q := by
  have sz : 1 < p.leaf.request.context.length := p.leaf.exactHeight.symm ▸ hk
  obtain ⟨_,_,constructed,_⟩ := StockAllTheoryReadyUnified.all p.leaf.seal sz
  have h := StockPreparedReady.prepareStartIff p.leaf.seal StockAllTheoryReadyUnified.policy
    p.original p.leaf.exactRoof
  rw [constructed] at h
  cases orig : StockPreparedReady.prepareStart p.leaf.seal StockAllTheoryReadyUnified.policy
    p.original p.leaf.exactRoof with
  | none => rw [orig] at h; contradiction
  | some t => exact ⟨p.resume t,p.attempt_exact _ _ orig⟩

#print axioms Pending.originalPolicyTotal
end StockLazyUnifiedFront
