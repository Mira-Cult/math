# 9-state, 10-symbol graph-clock beeper: 86 arms

The exact table beeps infinitely often from the all-blank tape. Lean
checks recurrence and that every executed step is defined for this
literal chart. A separate Z₂ nonprovability theorem for this chart
is **not** certified here.

The head starts at position 0 in state 0, with ink 0 everywhere.
One marked transition emits PRE0: **state 6 reads ink 7, writes 7,
moves right, and enters state 1**. Its first two pre-move times
are 21 and 1479.

[Raw table](palette86.raw) · [Loader notation](LOADER.md) · [Written proof](PROOF.md)
· [Lean source](lean/) · [Full atlas](../../atlas/z2-clock86-9x10.svg)

[![Standard transition table preview](../../atlas/z2-clock86-9x10-preview.svg)](../../atlas/z2-clock86-9x10.svg)

Run `python3 replay.py` to check the first 5,317,668 transitions,
both seams, the marks, and paid startup controls. Finite replay does
not prove recurrence. The complete machine-specific checked theorem
is `Z2Divide86Final.recurrenceAndPaid`. See [Lean replay](lean/README.md).
