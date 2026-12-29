import SourceProofTransport.Lazy.StockLazyUnifiedGlobal

set_option warningAsError true

namespace StockLazyUnifiedFront
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCommand StockLazyUnifiedCell StockLazyUnifiedSafe
open StockArithmeticTerminal (badRoof)

theorem Pending.installedStrong {R : Root} {k : Nat} {C : Frame}
    (p : Pending R k C) (safe : Captured p.env) (q : Cmd (Code R k) k C)
    (published : p.attempt StockAllTheoryReadyUnified.policy = some q) : Strong q := by
  unfold Pending.attempt at published
  cases before : StockPreparedReady.prepareStart p.leaf.seal StockAllTheoryReadyUnified.policy
      p.original p.leaf.exactRoof with
  | none => simp [before] at published
  | some answer =>
    have eq : p.resume answer = q := by simpa [before] using published
    cases eq
    exact safe

inductive ActualWithMaterial {R : Root} {k : Nat} (hk : 1 < k) :
    {C : Frame} → Cmd (Code R k) k C → Prop where
  | seed {F : Frame} (r : StockLazyShellLocal.Handle R k F) : ActualWithMaterial hk (StockLazyUnifiedFront.seed r)
  | step {C D : Frame} {p : Cmd (Code R k) k C} {q : Cmd (Code R k) k D}
      (pre : ActualWithMaterial hk p) (a : StockLazyUnifiedPlay.Action (Code R k) k C)
      (actual : next hk p = .act a) (picked : ⟨D,q⟩ ∈ children a) : ActualWithMaterial hk q
  | material {C : Frame} {p q : Cmd (Code R k) k C}
      (pre : ActualWithMaterial hk p) (held : Pending R k C)
      (actual : next hk p = .pending held)
      (published : held.attempt StockAllTheoryReadyUnified.policy = some q) : ActualWithMaterial hk q

theorem materialReachedStrong {R : Root} {k : Nat} {C : Frame} {hk : 1 < k}
    {p : Cmd (Code R k) k C} (h : ActualWithMaterial hk p) : Strong p := by
  induction h with
  | seed p => exact StockLazyUnifiedSafe.seed _
  | step _ a step chosen ih =>
    have inv := enginePreserve hk _ ih
    rw [step] at inv
    exact keepsMember a _ inv chosen
  | material _ p actual published ih =>
    have safe := enginePreserve hk _ ih
    rw [actual] at safe
    exact p.installedStrong safe _ published

theorem materialSourceBadAdvance {R : Root} {k : Nat} {C : Frame} (hk : 1 < k)
    (q : Cmd (Code R k) k C) (run : ActualWithMaterial hk q) (old : badRoof (bracket C) = true) :
    Strong q ∧ BadOutcome R k C (nextBad hk q old) :=
  ⟨materialReachedStrong run,allSourceBadAdvance hk q old⟩

#print axioms materialSourceBadAdvance
end StockLazyUnifiedFront
