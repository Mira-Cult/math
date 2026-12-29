import SourceProofTransport.Indexed.StockIndexedUnifiedBadPublication
import SourceProofTransport.Lazy.StockLazyUnifiedGlobal

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedBadTotal
open RichGentzen StockIndexedCutTree Z3Source
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle rootHandle)
open StockLazyUnifiedFront (Code next nextBad)
open StockArithmeticTerminal (badRoof)
open StockIndexedUnifiedBoundaries (MatReply)
open StockIndexedUnifiedBadPrefix (Cursor driveBad seed)
open StockIndexedUnifiedBadObservation (NoPlanError Exit)
open TypedPartialObservation

theorem actualNoPlan {R : Root} {k : Nat} (hk : 1 < k) : NoPlanError R k hk :=
  StockIndexedUnifiedBadObservation.noPlanFromHeads hk (by
    intro C F D c h m e invalid
    have proper := StockLazyUnifiedFront.nextTotal hk c
    rw [invalid] at proper
    exact proper)

theorem actualBoundedExit {R : Root} {k : Nat} (hk : 1 < k)
    (v : Valuation (MatReply (R:=R) (k:=k))) (fuel : Nat) (s : Cursor R k) :
    Exit hk v fuel s (run v (driveBad hk fuel s)).out :=
  StockIndexedUnifiedBadObservation.exitSound hk (actualNoPlan hk) v fuel s

theorem authoredBadExit {R : Root} {k : Nat} {F : Frame} (hk : 1 < k)
    (h : Handle R k F) (bad : badRoof (bracket F) = true)
    (v : Valuation (MatReply (R:=R) (k:=k))) (fuel : Nat) :
    Exit hk v fuel (seed h bad) (run v (driveBad hk fuel (seed h bad))).out :=
  actualBoundedExit hk v fuel (seed h bad)

def contradiction : Seq := ⟨[],[Fm.eq .nat (.num .zero) (.num (.succ .zero))]⟩

def source01 (k : Nat) (p : Pf) : Root := ⟨Ctx.empty k,p⟩

def root01 {k : Nat} (hk : 1 < k) (p : Pf)
    (checked : infer (Ctx.empty k) p = some contradiction) : Cursor (source01 k p) k := by
  have size : (source01 k p).context.length = k := by simp [source01,Ctx.empty]
  let raw := rootHandle (source01 k p) contradiction checked (size.symm ▸ hk)
  let h := Eq.mp (congrArg (fun j => Handle (source01 k p) j
    (StockLazyShellLocal.canonicalRoot (source01 k p) contradiction)) size) raw
  have roof : bracket (StockLazyShellLocal.canonicalRoot (source01 k p) contradiction) =
      translate (.empty k) contradiction := raw.frame
  exact seed h (roof.symm ▸ StockReadyAll.exactBadRoof01 k)

/-- Starting from the original translation of a checked derivation of
0=1, the bounded observer can only expose a genuine current selected
material wait with its remaining continuation, or an exact bad cutoff.
Every consumed step is the real bad-preserving child or typed reply;
no proof or source error is disguised as a completed observation. -/
theorem contradiction01Bounded {k : Nat} (hk : 1 < k) (p : Pf)
    (checked : infer (Ctx.empty k) p = some contradiction)
    (v : Valuation (MatReply (R:=source01 k p) (k:=k))) (fuel : Nat) :
    Exit hk v fuel (root01 hk p checked) (run v (driveBad hk fuel (root01 hk p checked))).out :=
  actualBoundedExit hk v fuel (root01 hk p checked)

theorem actualFollowKeeps {R : Root} {k : Nat} {C : Frame}
    (a : StockLazyUnifiedPlay.Action (Code R k) k C) (safe : StockLazyUnifiedSafe.Keeps a)
    (turns : List Bool) (t : StockIndexedUnifiedPrefix.State R k)
    (hit : StockIndexedUnifiedPrefix.follow a turns = some t) : StockLazyUnifiedSafe.Strong t.cmd := by
  cases a <;> simp only [StockIndexedUnifiedPrefix.follow] at hit
  case andF a b l r focus L K =>
    cases turns with
    | nil => contradiction
    | cons pick more =>
      cases pick
      · cases Option.some.inj hit
        exact safe.1
      · cases Option.some.inj hit
        exact safe.2
  all_goals first | contradiction | cases Option.some.inj hit; exact safe

theorem actualEdgeKeeps {R : Root} {k : Nat} (hk : 1 < k)
    (v : Valuation (MatReply (R:=R) (k:=k))) {s t : StockIndexedUnifiedPrefix.State R k}
    (move : StockIndexedUnifiedPrefix.Edge hk v s t) (safe : StockLazyUnifiedSafe.Strong s.cmd) :
    StockLazyUnifiedSafe.Strong t.cmd := by
  have selected := StockLazyUnifiedSafe.enginePreserve hk s.cmd safe
  cases move with
  | action a direct atPort =>
    exact actualFollowKeeps a (by simpa only [direct,StockLazyUnifiedSafe.ResultKeeps] using selected) s.turns t atPort
  | leaf p b direct seen =>
    exact (by simpa only [direct,StockLazyUnifiedSafe.ResultKeeps] using selected : StockLazyUnifiedSafe.Captured p.env)
  | guard g m e b direct seen =>
    exact (by simpa only [direct,StockLazyUnifiedSafe.ResultKeeps] using selected : StockLazyUnifiedSafe.Captured e)

theorem actualTraceKeeps {R : Root} {k : Nat} (hk : 1 < k)
    (v : Valuation (MatReply (R:=R) (k:=k))) {n : Nat} {s t : StockIndexedUnifiedPrefix.State R k}
    (path : StockIndexedUnifiedPrefix.Reached hk v n s t) (safe : StockLazyUnifiedSafe.Strong s.cmd) :
    StockLazyUnifiedSafe.Strong t.cmd := by
  induction path with
  | here => exact safe
  | step edge _ ih => exact ih (actualEdgeKeeps hk v edge safe)

theorem sourceSeededAfterPublications {R : Root} {k : Nat} {F : Frame} (hk : 1 < k)
    (h : Handle R k F) (bad : badRoof (bracket F) = true)
    (v : Valuation (MatReply (R:=R) (k:=k))) {n : Nat} {t : Cursor R k}
    (path : StockIndexedUnifiedBadPrefix.Reached hk v n (seed h bad) t) :
    StockLazyUnifiedSafe.Strong t.cmd ∧
      StockLazyUnifiedFront.BadOutcome R k t.ambient (nextBad hk t.cmd t.badHere) := by
  have start := (StockLazyUnifiedFront.sourceSeededBadAdvance hk (StockLazyUnifiedFront.seed h) (.seed h) bad).1
  obtain ⟨turns,actual⟩ := StockIndexedUnifiedBadPrefix.reachedToActual hk v path []
  exact ⟨actualTraceKeeps hk v actual start,StockLazyUnifiedFront.allSourceBadAdvance hk t.cmd t.badHere⟩

#print axioms sourceSeededAfterPublications
#print axioms actualNoPlan
#print axioms contradiction01Bounded
end StockIndexedUnifiedBadTotal
