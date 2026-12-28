import GradedClocks.Replay

open Aperture.Graded.Raw

#check Replay.total
#check Replay.legal
#check Replay.ordered
#check Replay.prefixExact
#print axioms Replay.paid
#print axioms Replay.sound
#print axioms Replay.unique
#print axioms Replay.total
#print axioms Replay.legal
#print axioms Replay.ordered
#print axioms Replay.prefixExact

-- Original executable checked raw-program canary, through the public import.
example : emit Control.tinyBody 32 Aperture.Graded.start [7] =
    some [2,2,0,0,1,0,0,0,0,0,0,7] := by decide +kernel
example : emit Control.tinyBody 11 Aperture.Graded.start [7] = none := by decide +kernel
example : emit Control.tinyBody 32 Aperture.Graded.start [7,11] = none := by decide +kernel
