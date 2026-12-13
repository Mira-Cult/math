# 9-state, 10-symbol graph-clock beeper: 82 arms

This exact machine beeps infinitely often from the all-blank tape.
Lean proves the recurrence and that every executed instruction is defined.
The separate claim that Z₂ cannot prove recurrence is still open.

The machine starts in state 0 at position 0 with ink 0 everywhere.
The sole beep is **state 0 reads ink 7, writes 7, moves right, and enters
state 8**. In Loader notation this is A on 7, `7RI`. The first two marks
occur at pre-move ticks 33 and 1301.

[Raw table](palette82.raw) · [Loader notation](LOADER.md) ·
[Written proof](PROOF.md) · [Lean build](../lean-9x10/README.md) ·
[Full atlas](../../atlas/z2-clock9x10.svg)

[![Standard transition table preview](../../atlas/z2-clock9x10-preview.svg)](../../atlas/z2-clock9x10.svg)

Run `python3 replay.py` to check the first 5,317,668 transitions,
the two authenticated seams, all active rows, and the marked events.
The finite replay is a regression; the unbounded result is
`Z2Orphan82Final.recurrenceAndPaid`.
