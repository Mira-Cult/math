import Stair13.PA

namespace Stair13
open TMLib.Generic
set_option autoImplicit false

/-- Exact finite controls (not the reason the run recurs). -/
example : (native.step (native.run 3)).2.beep = true := by decide
example : (native.step (native.run 29)).2.beep = true := by decide
example : (native.run 3).head = 1 ∧ (native.run 29).head = 3 := by decide

/-- The two authentic retimed source frames really take four moves. -/
example : pickFlight 1 1 5 1 = some 4 := by decide
example : pickFlight 1 1 5 4 = some 4 := by decide

end Stair13
