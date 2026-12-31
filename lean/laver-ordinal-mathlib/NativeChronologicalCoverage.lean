import NativeCalibration

/-! From finite chronological observer correctness to actual native
reader coverage. The trace is of the same selected quiet-to-quiet
source graph used by the chart compiler, not a numerical replacement. -/
namespace NativeCalibration
open NativeLazyReceipt.Semantic
noncomputable section

structure ChronologicalObserver {S : Type} (G : SourceGraph S) where
  queryAt : S → Nat → S
  edge : ∀ q n, G.active q = true → G.edge (queryAt q n) q

def badReply (r : Nat→Nat→Prop) [DecidableRel r] (last : Option Nat) (n : Nat) : Bool :=
  match last with
  | none => false
  | some x => decide (¬r n x)

/-- The actual finite dialogue tracks its complete chronological list,
last committed numeral, and whether any adjacent comparison failed. -/
inductive ObservedTrace {S : Type} {G : SourceGraph S} (O : ChronologicalObserver G)
    (r : Nat→Nat→Prop) [DecidableRel r] (start : S) :
    List Nat → Option Nat → Bool → S → Prop where
  | root : ObservedTrace O r start [] none false start
  | reply {xs last bad q} (h : ObservedTrace O r start xs last bad q)
      (a : G.active q = true) (n : Nat) :
      ObservedTrace O r start (xs ++ [n]) (some n) (bad || badReply r last n) (O.queryAt q n)


def scan (r : Nat→Nat→Prop) [DecidableRel r] (xs : List Nat) : Option Nat × Bool :=
  xs.foldl (fun t n => (some n,t.2 || badReply r t.1 n)) (none,false)

theorem traceScan {S : Type} {G : SourceGraph S} {O : ChronologicalObserver G}
    {r : Nat→Nat→Prop} [DecidableRel r] {start : S}
    {xs last bad q} (h : ObservedTrace O r start xs last bad q) :
    scan r xs = (last,bad) := by
  induction h with
  | root => rfl
  | reply h a n ih =>
    unfold scan at *
    rw [List.foldl_append,ih]
    rfl

/-- Every terminal dialogue has a failed adjacent comparison. This
formulation is finite and is enough for the lower bound independently
of how the observer was obtained. -/
def TerminalFailure {S : Type} {G : SourceGraph S} (O : ChronologicalObserver G)
    (r : Nat→Nat→Prop) [DecidableRel r] (start : S) : Prop :=
  ∀ xs last bad q, ObservedTrace O r start xs last bad q → G.active q = false → bad = true

theorem noGoodReturn {S : Type} {G : SourceGraph S} {O : ChronologicalObserver G}
    {r : Nat→Nat→Prop} [DecidableRel r] {start : S}
    (ok : TerminalFailure O r start) {xs last q}
    (h : ObservedTrace O r start xs last false q) : G.active q = true := by
  cases e : G.active q
  · have k := ok xs last false q h e
    contradiction
  · rfl

/-- This extracts precisely the all-descending-prefix lower coverage
used in the ordinal argument from a finite terminal-correctness
theorem for the actual source observer. -/
def coverageOfTerminalFailure {S : Type} {G : SourceGraph S} (O : ChronologicalObserver G)
    (r : Nat→Nat→Prop) [DecidableRel r] (start : S) (ok : TerminalFailure O r start) :
    DescendingCoverage G r where
  holds q last := ∃ xs, ObservedTrace O r start xs last false q
  start := by
    intro q y h
    obtain ⟨xs,h⟩ := h
    have a := noGoodReturn ok h
    refine ⟨O.queryAt q y,O.edge q y a,xs ++ [y],?_⟩
    simpa [badReply] using ObservedTrace.reply h a y
  step := by
    intro q x y h e
    obtain ⟨xs,h⟩ := h
    have a := noGoodReturn ok h
    refine ⟨O.queryAt q y,O.edge q y a,xs ++ [y],?_⟩
    simpa [badReply,e] using ObservedTrace.reply h a y

theorem terminalFailureCoversOrder {S : Type} {G : SourceGraph S} (O : ChronologicalObserver G)
    (r : Nat→Nat→Prop) [DecidableRel r] [IsWellOrder Nat r] (start : S)
    (ok : TerminalFailure O r start) : Ordinal.type r ≤ rootRank G start :=
  coversOrder G r (coverageOfTerminalFailure O r start ok) start
    ⟨[],ObservedTrace.root⟩

#print axioms traceScan
#print axioms noGoodReturn
#print axioms coverageOfTerminalFailure
#print axioms terminalFailureCoversOrder
end
end NativeCalibration
