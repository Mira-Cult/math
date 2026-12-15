import Z2Quad126x2_250Core
import Z2NineInk83Final

namespace Z2Quad126x2_250
open TMLib.Sparse TMLib.Stream Z2ClearCross

/-- The stand-alone compiler witness uses the exact inherited 83 source rows. -/
theorem parent_exact : parent = Z2NineInk83Bridge.targetRows := rfl

theorem tiled : Checks Z2NineInk83Bridge.targetRows raw layout := by
  rw [←parent_exact]
  exact folded

theorem aligned (n : Nat) : ∃ t, 4*n ≤ t ∧ t ≤ 25*n ∧
    Aligned layout (Z2NineInk83Final.V.run n) (V.run t) ∧
    V.emittedPrefix t = Z2NineInk83Final.V.emittedPrefix n :=
  simulation coding tiled Z2NineInk83Final.recurrenceAndPaid.2 n

theorem recurrenceAndPaid : PRE0Recurs V ∧ ∀ n, Paid raw (V.run n) :=
  recurrence coding tiled Z2NineInk83Final.recurrenceAndPaid

end Z2Quad126x2_250
#print axioms Z2Quad126x2_250.chart
#print axioms Z2Quad126x2_250.tiled
#print axioms Z2Quad126x2_250.aligned
#print axioms Z2Quad126x2_250.recurrenceAndPaid
