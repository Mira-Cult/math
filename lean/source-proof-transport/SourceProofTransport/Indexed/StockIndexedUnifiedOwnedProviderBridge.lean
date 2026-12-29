import SourceProofTransport.Indexed.StockIndexedUnifiedBadTotal
import SourceProofTransport.Lazy.StockLazyUnifiedGuardResume

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedOwnedProviderBridge
open RichGentzen StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedGuardPublish (GuardBody)
open StockLazyUnifiedFront (Code Guard Mount Pending nextBad)
open StockLazyUnifiedCell (Env)
open StockIndexedUnifiedBoundaries (MatKey MatReply guardKey)
open StockIndexedUnifiedBadPrefix (Cursor leafKey resumeLeaf resumeGuard driveBad)
open StockIndexedUnifiedBadObservation (Challenge Exit)
open TypedPartialObservation

def theoryBody {R : Root} {k : Nat} {C : Frame} (p : Pending R k C)
    (answer : StockPreparedReady.Installed p.leaf.seal StockAllTheoryReadyUnified.policy p.original) :
    MatReply (leafKey p) :=
  Eq.mp (congrArg (fun n => StockReadyAll.SourceTree n p.original) p.leaf.exactHeight) answer.machine.typed

/-- Source-owned reply evidence, not an arbitrary valuation. For a
theory result the verified policy actually constructed that exact body;
for a guard the checked source aperture supplies the typed GuardBody. -/
inductive Supplied {R : Root} {k : Nat} (hk : 1 < k) (s : Cursor R k) :
    (q : MatKey R k) → MatReply q → Prop where
  | theory (p : Pending R k s.ambient)
      (answer : StockPreparedReady.Installed p.leaf.seal StockAllTheoryReadyUnified.policy p.original) :
      nextBad hk s.cmd s.badHere = .pending p →
      StockPreparedReady.prepareStart p.leaf.seal StockAllTheoryReadyUnified.policy
        p.original p.leaf.exactRoof = some answer →
      Supplied hk s (leafKey p) (theoryBody p answer)
  | guard {F D : Frame} (g : Guard R k F) (m : Mount k F D)
      (e : Env (Code R k) k s.ambient D) (answer : GuardBody g) :
      nextBad hk s.cmd s.badHere = .guard g m e → Supplied hk s (guardKey g) answer.body

theorem supplySelected {R : Root} {k : Nat} (hk : 1 < k) (s : Cursor R k) {q : MatKey R k}
    {f : MatReply q → Cursor R k} (wait : Challenge hk s q f) : ∃ b, Supplied hk s q b := by
  cases wait with
  | leaf p active =>
    obtain ⟨out,possible⟩ := p.originalPolicyTotal hk
    unfold Pending.attempt at possible
    cases chosen : StockPreparedReady.prepareStart p.leaf.seal StockAllTheoryReadyUnified.policy
        p.original p.leaf.exactRoof with
    | none => simp [chosen] at possible
    | some b => exact ⟨theoryBody p b,.theory p b active chosen⟩
  | guard g m e active =>
    obtain ⟨b⟩ := StockLazyUnifiedGuardPublish.ready hk g
    exact ⟨b.body,.guard g m e b active⟩

theorem exactTheoryInternal {R : Root} {k : Nat} (s : Cursor R k) (p : Pending R k s.ambient)
    (answer : StockPreparedReady.Installed p.leaf.seal StockAllTheoryReadyUnified.policy p.original)
    (issued : StockPreparedReady.prepareStart p.leaf.seal StockAllTheoryReadyUnified.policy
      p.original p.leaf.exactRoof = some answer) :
    p.attempt StockAllTheoryReadyUnified.policy = some (resumeLeaf s p (theoryBody p answer)).cmd :=
  p.attempt_exact _ _ issued

theorem exactGuardInternal {R : Root} {k : Nat} (s : Cursor R k) {F D : Frame}
    (g : Guard R k F) (m : Mount k F D)
    (e : Env (Code R k) k s.ambient D) (b : GuardBody g) :
    (resumeGuard s g m e b.body).cmd = b.resume m e := rfl

/-- The exact unresolved partial observation can always be discharged
from the declared source policy, retaining its selected continuation.
No total valuation is chosen. -/
theorem resolveObservedWait {R : Root} {k : Nat} (hk : 1 < k)
    (v : Valuation (MatReply (R:=R) (k:=k))) (fuel : Nat) (s : Cursor R k)
    {q : MatKey R k} {tail : MatReply q → Script (MatReply (R:=R) (k:=k)) (StockIndexedUnifiedBadPrefix.Stop R k)}
    (observed : (run v (driveBad hk fuel s)).out = .pending q tail) :
    ∃ (n rem : Nat) (t : Cursor R k) (f : MatReply q → Cursor R k) (b : MatReply q),
      n+(rem+1) = fuel ∧ StockIndexedUnifiedBadPrefix.Reached hk v n s t ∧
      Supplied hk t q b ∧ tail b = driveBad hk rem (f b) := by
  have verdict := StockIndexedUnifiedBadTotal.actualBoundedExit hk v fuel s
  rw [observed] at verdict
  cases verdict with
  | waiting n rem t q f len rooted wait missing =>
    obtain ⟨b,supplied⟩ := supplySelected hk t wait
    exact ⟨n,rem,t,f,b,len,rooted,supplied,rfl⟩

#print axioms supplySelected
#print axioms resolveObservedWait
end StockIndexedUnifiedOwnedProviderBridge
