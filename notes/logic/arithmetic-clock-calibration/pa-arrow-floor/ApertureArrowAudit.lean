import ApertureArrowSafe

/-! Small checks exercise the actual step, not a second evaluator. -/
namespace Aperture.Arrow
open Graded

-- Both missing Build modes consume exactly one last digit.
theorem rejects (d n a b : Nat) (e : a % 5 = 3 ∨ a % 5 = 4) :
    play (board d) start [n+1,a] = some .blocked ∧
    play (board d) start [n+1,a,b] = none := by
  let y := step (board d) .dot [.observe] a (.build (n+1) [wrap d .dot])
  change play (board d) y [] = some .blocked ∧ play (board d) y [b] = none
  have hy : y = .blocked := breach d n a _ _ _ e
  rw [hy]
  exact ⟨rfl,rfl⟩

-- With allowance zero, *every* digit is a pick of the unique dot.
theorem low (d a b : Nat) :
    play (board d) start [0,a,b] = some (.run (wrap d .dot) []) := by
  change play (board d) (pick [wrap d .dot] (a%1) [.observe]) [b] = _
  rw [Nat.mod_one]
  rfl

-- The Ask response is not erased, including zero.
theorem reply (d n : Nat) (x f : V) (k : List I) :
    step (board d) x k n (.ask f) =
      .run (wrap d (.num n true)) (.call (wrap d f) :: .observe :: k) := rfl

-- All first digits of actual Feed(dot, lambda n. done) up to Ask.
def receiver (d : Nat) : V := wrap d (.clos 0 [wrap d .dot])
def before (d : Nat) : V := .guard (d-1) (.shift 0) true
    (.guard (d-1) (.shift 0) true (receiver d))

theorem actualAsk :
    ∃ x, play (board 2) start [2,2,0,0,1,0,0,0,0,0,0] =
      some (.run x [.ask (before 2)]) := by
  exact ⟨_,rfl⟩

-- Answer any n; choose the oldest captured dot when the receiver runs.
theorem actualTerminal (n : Nat) :
    ∃ x, play (board 2) start
      [2,2,0,0,1,0,0,0,0,0,0,n,0,0,0,0,0,1,0,0,0,0,0] =
      some (.run x []) := by
  exact ⟨_,rfl⟩

-- At guard 0 the same application blocks before a question can occur.
theorem thin :
    play (board 0) start [2,2,0,0,1,0] = some .blocked := rfl

end Aperture.Arrow
#print axioms Aperture.Arrow.reachable
#print axioms Aperture.Arrow.shadow
#print axioms Aperture.Arrow.launch
#print axioms Aperture.Arrow.stops
#print axioms Aperture.Arrow.rejects
#print axioms Aperture.Arrow.low
#print axioms Aperture.Arrow.reply
#print axioms Aperture.Arrow.actualAsk
#print axioms Aperture.Arrow.thin
#print axioms Aperture.Arrow.actualTerminal
