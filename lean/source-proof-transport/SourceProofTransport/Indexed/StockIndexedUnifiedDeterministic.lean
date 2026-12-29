import SourceProofTransport.Indexed.StockIndexedUnifiedClosedBadPrefix
import SourceProofTransport.Indexed.StockIndexedUnifiedGuardSelector

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedDeterministic
open Z3Source RichGentzen StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedFront (next ClosedBadStep SelectedReached)
open StockIndexedUnifiedBadPrefix (Cursor)
open StockIndexedUnifiedBadTotal (root01 source01 contradiction)
open StockIndexedUnifiedClosedBadPrefix (Prefix)
open StockIndexedUnifiedGuardSelector (chooseGuardBody)

/-- One deterministic machine transition. The typed evidence is erased;
the branch choices and both publication paths are actual constructors.
No arbitrary provider valuation or proof-choice operation is used. -/
def tryStep {R : Root} {k : Nat} (hk : 1 < k) (s : Cursor R k) :
    Option {t : Cursor R k // ClosedBadStep hk s.cmd s.badHere t.cmd t.badHere} :=
  match act : next hk s.cmd with
  | .act a =>
    let pe := a.badSuccessor s.badHere
    some ⟨⟨pe.1,pe.2.1,pe.2.2⟩,.action a act⟩
  | .pending p =>
    match pub : p.attempt StockAllTheoryReadyUnified.policy with
    | none => none
    | some q => some ⟨⟨s.ambient,q,s.badHere⟩,.theory p act pub⟩
  | .guard g m e =>
    (chooseGuardBody g).map fun b => ⟨⟨s.ambient,b.resume m e,s.badHere⟩,.guard act b⟩
  | .uncompiled _ _ _ => none

theorem tryStepTotal {R : Root} {k : Nat} (hk : 1 < k) (s : Cursor R k) :
    (tryStep hk s).isSome = true := by
  unfold tryStep
  split
  · rfl
  · rename_i p actual
    obtain ⟨q,issued⟩ := p.originalPolicyTotal hk
    split
    · rename_i declined
      rw [issued] at declined
      contradiction
    · rfl
  · rename_i g m e actual
    obtain ⟨body,issued⟩ := StockIndexedUnifiedGuardSelector.chooseGuardTotal hk g
    rw [issued]
    rfl
  · rename_i h m e actual
    have good := StockLazyUnifiedFront.nextTotal hk s.cmd
    rw [actual] at good
    contradiction

def one {R : Root} {k : Nat} (hk : 1 < k) (s : Cursor R k) :
    {t : Cursor R k // ClosedBadStep hk s.cmd s.badHere t.cmd t.badHere} :=
  (tryStep hk s).get (tryStepTotal hk s)

def iterate {R : Root} {k : Nat} (hk : 1 < k) (s : Cursor R k) : Nat → Cursor R k
  | 0 => s
  | n+1 => (one hk (iterate hk s n)).val

theorem iteratePrefix {R : Root} {k : Nat} (hk : 1 < k) (s : Cursor R k) (n : Nat) :
    Prefix hk n s (iterate hk s n) := by
  induction n with
  | zero => exact .start s
  | succ n ih => exact .extend ih (one hk (iterate hk s n)).property

theorem iterateSelected {R : Root} {k : Nat} (hk : 1 < k) (s : Cursor R k)
    (base : SelectedReached hk s.cmd s.badHere) (n : Nat) :
    SelectedReached hk (iterate hk s n).cmd (iterate hk s n).badHere := by
  induction n with
  | zero => exact base
  | succ n ih => exact .step ih (one hk (iterate hk s n)).property

def contradiction01 {k : Nat} (hk : 1 < k) (p : Pf)
    (checked : infer (Ctx.empty k) p = some contradiction) (n : Nat) : Cursor (source01 k p) k :=
  iterate hk (root01 hk p checked) n

theorem exactContradiction01 {k : Nat} (hk : 1 < k) (p : Pf)
    (checked : infer (Ctx.empty k) p = some contradiction) (n : Nat) :
    Prefix hk n (root01 hk p checked) (contradiction01 hk p checked n) ∧
      SelectedReached hk (contradiction01 hk p checked n).cmd (contradiction01 hk p checked n).badHere ∧
      ClosedBadStep hk (contradiction01 hk p checked n).cmd (contradiction01 hk p checked n).badHere
        (contradiction01 hk p checked (n+1)).cmd (contradiction01 hk p checked (n+1)).badHere := by
  let s := root01 hk p checked
  exact ⟨iteratePrefix hk s n,
    iterateSelected hk s (StockIndexedUnifiedClosedBadPrefix.root01Reached hk p checked) n,
    (one hk (iterate hk s n)).property⟩

#print axioms tryStep
#print axioms tryStepTotal
#print axioms exactContradiction01
end StockIndexedUnifiedDeterministic
