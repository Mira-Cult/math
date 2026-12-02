# M28: a 28-state PA-independent beeper

The machine starts in state 13 on an all-zero tape. Every transition into
state 27 beeps, including its self-loop. Exiting 27 for a different state
does not itself beep.

[![All 28 states; only the designated beep state 27 is highlighted](../../../atlas/pa28.svg)](../../../atlas/pa28.svg)

[Exact transition table](machine.tm) · [Archived writeup and proof](../../ARCHIVE.md) · [Lean theorem: beeps after every cutoff](../../lean/BeeperPA/NeverStopsBeeping.lean#L22-L26)
