# M27: a 27-state PA-independent beeper

The machine starts in state 13 on an all-zero tape. Only the arm for state
16 reading 0 beeps: it writes 1, moves left, and enters state 10. The arm
for state 16 reading 1 is silent. The mark is in the separate event file.

[![All 27 states; only state 16 reading 0 beeps](../../../atlas/pa27.svg)](../../../atlas/pa27.svg)

[Exact transition table](machine.tm) · [Exact event file](events.tsv) · [Archived writeup and proof](../../ARCHIVE.md) · [Lean theorem: beeps after every cutoff](../../lean/BeeperPA/NeverStopsBeeping.lean#L13-L20)
