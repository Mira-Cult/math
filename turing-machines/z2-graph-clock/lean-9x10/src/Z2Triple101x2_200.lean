import Z2Triple101x2_200Core
import Z2EightInk92Final

namespace Z2Triple101x2_200
open TMLib.Sparse TMLib.Stream Z2BinaryBlock

/-- The stand-alone compiler witness uses the exact inherited 92 source rows. -/
theorem parent_exact : parent = Z2EightInk92Bridge.targetRows := rfl

theorem tiled : Checks Z2EightInk92Bridge.targetRows raw layout := by
  rw [←parent_exact]
  exact folded

theorem aligned (n : Nat) : ∃ t, 3*n ≤ t ∧ t ≤ 11*n ∧
    Aligned layout (Z2EightInk92Final.V.run n) (V.run t) ∧
    V.emittedPrefix t = Z2EightInk92Final.V.emittedPrefix n :=
  simulation coding tiled Z2EightInk92Final.recurrenceAndPaid.2 n

theorem recurrenceAndPaid : PRE0Recurs V ∧ ∀ n, Paid raw (V.run n) :=
  recurrence coding tiled Z2EightInk92Final.recurrenceAndPaid

end Z2Triple101x2_200
#print axioms Z2Triple101x2_200.chart
#print axioms Z2Triple101x2_200.tiled
#print axioms Z2Triple101x2_200.aligned
#print axioms Z2Triple101x2_200.recurrenceAndPaid
