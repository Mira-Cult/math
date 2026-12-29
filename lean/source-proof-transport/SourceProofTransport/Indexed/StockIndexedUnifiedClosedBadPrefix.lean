import SourceProofTransport.Indexed.StockIndexedUnifiedOwnedProviderBridge
import SourceProofTransport.Lazy.StockLazyUnifiedClosedBadStep

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedClosedBadPrefix
open Z3Source RichGentzen StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle)
open StockLazyUnifiedFront (Code next nextBad ClosedBadStep SelectedReached)
open StockIndexedUnifiedBoundaries (MatKey MatReply guardKey)
open StockIndexedUnifiedBadPrefix (Cursor Stop driveBad leafKey resumeLeaf resumeGuard)
open StockIndexedUnifiedBadTotal (root01 source01 contradiction)
open StockIndexedUnifiedBadObservation (Challenge)
open StockIndexedUnifiedOwnedProviderBridge (Supplied theoryBody exactTheoryInternal exactGuardInternal)
open TypedPartialObservation

/-- A source-owned publication supplies the very callback of the earlier
observer, and is an internal genuine closed-machine step. -/
theorem internalForChallenge {R : Root} {k : Nat} (hk : 1 < k) (s : Cursor R k)
    {q : MatKey R k} {f : MatReply q → Cursor R k} (need : Challenge hk s q f) :
    ∃ b, Supplied hk s q b ∧ ClosedBadStep hk s.cmd s.badHere (f b).cmd (f b).badHere := by
  cases need with
  | leaf p waiting =>
    obtain ⟨out,run⟩ := p.originalPolicyTotal hk
    unfold StockLazyUnifiedFront.Pending.attempt at run
    cases picked : StockPreparedReady.prepareStart p.leaf.seal StockAllTheoryReadyUnified.policy
        p.original p.leaf.exactRoof with
    | none => simp [picked] at run
    | some answer =>
      have actual : next hk s.cmd = .pending p := by
        cases hit : next hk s.cmd <;> simp only [nextBad,hit] at waiting
        all_goals try contradiction
        cases waiting
        rfl
      exact ⟨theoryBody p answer,.theory p answer waiting picked,.theory p actual (exactTheoryInternal s p answer picked)⟩
  | guard g m e waiting =>
    obtain ⟨answer⟩ := StockLazyUnifiedGuardPublish.ready hk g
    have actual : next hk s.cmd = .guard g m e := by
      cases hit : next hk s.cmd <;> simp only [nextBad,hit] at waiting
      all_goals try contradiction
      cases waiting
      rfl
    exact ⟨answer.body,.guard g m e answer waiting,.guard actual answer⟩

theorem closeObservedWait {R : Root} {k : Nat} (hk : 1 < k)
    (v : Valuation (MatReply (R:=R) (k:=k))) (fuel : Nat) (s : Cursor R k)
    {q : MatKey R k} {tail : MatReply q → Script (MatReply (R:=R) (k:=k)) (Stop R k)}
    (observed : (run v (driveBad hk fuel s)).out = .pending q tail) :
    ∃ (n rem : Nat) (t : Cursor R k) (f : MatReply q → Cursor R k) (b : MatReply q),
      n+(rem+1) = fuel ∧ StockIndexedUnifiedBadPrefix.Reached hk v n s t ∧
      Supplied hk t q b ∧ ClosedBadStep hk t.cmd t.badHere (f b).cmd (f b).badHere ∧
      tail b = driveBad hk rem (f b) := by
  have verdict := StockIndexedUnifiedBadTotal.actualBoundedExit hk v fuel s
  rw [observed] at verdict
  cases verdict with
  | waiting n rem t q f len rooted wait missing =>
    obtain ⟨b,supplied,paid⟩ := internalForChallenge hk t wait
    exact ⟨n,rem,t,f,b,len,rooted,supplied,paid,rfl⟩

inductive Prefix {R : Root} {k : Nat} (hk : 1 < k) : Nat → Cursor R k → Cursor R k → Prop where
  | start (s : Cursor R k) : Prefix hk 0 s s
  | extend {n : Nat} {s t u : Cursor R k} : Prefix hk n s t →
      ClosedBadStep hk t.cmd t.badHere u.cmd u.badHere → Prefix hk (n+1) s u

theorem rootedFinitePrefix {R : Root} {k : Nat} (hk : 1 < k) (s : Cursor R k)
    (start : SelectedReached hk s.cmd s.badHere) (n : Nat) :
    ∃ t, Prefix hk n s t ∧ SelectedReached hk t.cmd t.badHere := by
  induction n with
  | zero => exact ⟨s,.start s,start⟩
  | succ n ih =>
    obtain ⟨t,path,reached⟩ := ih
    obtain ⟨_,D,q,good,step,live⟩ := StockLazyUnifiedFront.rootedClosedBadAdvance reached
    exact ⟨⟨D,q,good⟩,.extend path step,live⟩

theorem root01Reached {k : Nat} (hk : 1 < k) (p : Pf)
    (checked : infer (Ctx.empty k) p = some contradiction) :
    SelectedReached hk (root01 hk p checked).cmd (root01 hk p checked).badHere := by
  unfold root01 StockIndexedUnifiedBadPrefix.seed
  exact .seed _ _

/-- Every requested finite length is witnessed by genuine selected
machine steps from the original translated contradiction; actual owned
material is internal, so neither pending nor audit-success is an
endpoint. This is existence of finite source paths, not a PR algorithm,
and says nothing yet about a well-founded global budget. -/
theorem contradiction01ClosedPrefix {k : Nat} (hk : 1 < k) (p : Pf)
    (checked : infer (Ctx.empty k) p = some contradiction) (n : Nat) :
    ∃ t, Prefix hk n (root01 hk p checked) t ∧ SelectedReached hk t.cmd t.badHere :=
  rootedFinitePrefix hk _ (root01Reached hk p checked) n

#print axioms internalForChallenge
#print axioms closeObservedWait
#print axioms contradiction01ClosedPrefix
end StockIndexedUnifiedClosedBadPrefix
