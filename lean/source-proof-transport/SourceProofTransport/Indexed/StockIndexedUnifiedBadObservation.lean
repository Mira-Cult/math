import SourceProofTransport.Indexed.StockIndexedUnifiedBadPrefix

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedBadObservation
open Z3Source RichGentzen StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockArithmeticTerminal (badRoof noTree)
open StockLazyUnifiedFront (Code Pending Guard Mount next nextBad)
open StockLazyUnifiedCell (Env)
open StockIndexedUnifiedBoundaries (MatKey MatReply guardKey)
open StockIndexedUnifiedBadPrefix
open TypedPartialObservation

abbrev NoPlanError (R : Root) (k : Nat) (hk : 1 < k) : Prop :=
  ∀ (s : Cursor R k) {F D : Frame} (h : StockLazyShellLocal.Handle R k F)
    (m : Mount k F D) (e : Env (Code R k) k s.ambient D),
    nextBad hk s.cmd s.badHere ≠ .planError h m e

theorem noPlanFromHeads {R : Root} {k : Nat} (hk : 1 < k)
    (head : StockIndexedUnifiedPrefixBridge.HeadTotal R k hk) : NoPlanError R k hk := by
  intro s F D h m e error
  cases read : next hk s.cmd with
  | act a => simp [nextBad,read] at error
  | pending p => simp [nextBad,read] at error
  | guard g m e => simp [nextBad,read] at error
  | uncompiled h' m' e' => exact head s.cmd h' m' e' read

inductive Challenge {R : Root} {k : Nat} (hk : 1 < k) (s : Cursor R k) :
    (q : MatKey R k) → (MatReply q → Cursor R k) → Prop where
  | leaf (p : Pending R k s.ambient) :
      nextBad hk s.cmd s.badHere = .pending p → Challenge hk s (leafKey p) (resumeLeaf s p)
  | guard {F D : Frame} (g : Guard R k F) (m : Mount k F D) (e : Env (Code R k) k s.ambient D) :
      nextBad hk s.cmd s.badHere = .guard g m e → Challenge hk s (guardKey g) (resumeGuard s g m e)

theorem Challenge.request {R : Root} {k : Nat} {hk : 1 < k} {s : Cursor R k} {q : MatKey R k}
    {f : MatReply q → Cursor R k} (h : Challenge hk s q f) : Requested hk s q := by
  cases h with
  | leaf p hit => exact .leaf p hit
  | guard g m e hit => exact .guard g m e hit

theorem Challenge.onMaterial {R : Root} {k : Nat} {hk : 1 < k} {s : Cursor R k} {q : MatKey R k}
    {f : MatReply q → Cursor R k} (h : Challenge hk s q f)
    (v : Valuation (MatReply (R:=R) (k:=k))) (b : MatReply q) (supplied : v q = some b) :
    Edge hk v s (f b) ∧ (f b).ambient = s.ambient := by
  cases h with
  | leaf p hit => exact ⟨.leaf p b hit supplied,rfl⟩
  | guard g m e hit => exact ⟨.guard g m e b hit supplied,rfl⟩

inductive Exit {R : Root} {k : Nat} (hk : 1 < k) (v : Valuation (MatReply (R:=R) (k:=k)))
    (fuel : Nat) (s : Cursor R k) : Outcome (MatReply (R:=R) (k:=k)) (Stop R k) → Prop where
  | cutoff (t : Cursor R k) : Reached hk v fuel s t → Exit hk v fuel s (.complete (.cutoff t))
  | waiting (n rem : Nat) (t : Cursor R k) (q : MatKey R k) (f : MatReply q → Cursor R k) :
      n+(rem+1) = fuel → Reached hk v n s t → Challenge hk t q f → v q = none →
        Exit hk v fuel s (.pending q (fun b => driveBad hk rem (f b)))

theorem extendExit {R : Root} {k : Nat} {hk : 1 < k}
    {v : Valuation (MatReply (R:=R) (k:=k))} {fuel : Nat} {s t : Cursor R k}
    {r : Outcome (MatReply (R:=R) (k:=k)) (Stop R k)} (e : Edge hk v s t)
    (suffix : Exit hk v fuel t r) : Exit hk v (fuel+1) s r := by
  cases suffix with
  | cutoff final reach => exact .cutoff final (.step e reach)
  | waiting n rem final q f count reach selected missing =>
    exact .waiting (n+1) rem final q f (by omega) (.step e reach) selected missing

theorem exitSound {R : Root} {k : Nat} (hk : 1 < k) (total : NoPlanError R k hk)
    (v : Valuation (MatReply (R:=R) (k:=k))) (fuel : Nat) (s : Cursor R k) :
    Exit hk v fuel s (run v (driveBad hk fuel s)).out := by
  induction fuel generalizing s with
  | zero => exact .cutoff s (.here s)
  | succ fuel ih =>
    cases hit : nextBad hk s.cmd s.badHere with
    | step D c w =>
      simp only [driveBad,hit]
      exact extendExit (.advance hit) (ih ⟨D,c,w⟩)
    | pending p =>
      cases pick : v (leafKey p) with
      | none =>
        simp only [driveBad,hit,run,pick]
        exact .waiting 0 fuel s (leafKey p) (resumeLeaf s p) (by omega) (.here s) (.leaf p hit) pick
      | some b =>
        simp only [driveBad,hit,run,pick,push]
        exact extendExit (.leaf p b hit pick) (ih (resumeLeaf s p b))
    | guard g m e =>
      cases pick : v (guardKey g) with
      | none =>
        simp only [driveBad,hit,run,pick]
        exact .waiting 0 fuel s (guardKey g) (resumeGuard s g m e) (by omega) (.here s) (.guard g m e hit) pick
      | some b =>
        simp only [driveBad,hit,run,pick,push]
        exact extendExit (.guard g m e b hit pick) (ih (resumeGuard s g m e b))
    | planError h m e => exact False.elim (total s h m e hit)

theorem noTerminal {R : Root} {k : Nat} (hk : 1 < k) (s : Cursor R k)
    (t : Tree) (checked : t.check k (bracket s.ambient) = true) :
    next hk s.cmd ≠ .act (.done t checked) := by
  intro _
  exact noTree t s.badHere checked

theorem materialAtExactPort {R : Root} {k : Nat} (hk : 1 < k) (s : Cursor R k) {q : MatKey R k}
    {f : MatReply q → Cursor R k} (h : Challenge hk s q f) :
    StockIndexedUnifiedPrefix.Selected hk (s.asState []) q :=
  selectedActual hk s h.request

#print axioms noPlanFromHeads
#print axioms exitSound
#print axioms noTerminal
#print axioms materialAtExactPort
end StockIndexedUnifiedBadObservation
