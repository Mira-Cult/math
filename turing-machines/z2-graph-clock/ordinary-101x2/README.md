# 101-state, 2-symbol graph-clock beeper

This machine runs from blank on an ordinary two-way tape. Lean checks
that every step is defined and the machine beeps infinitely often.
Each cell of the 12×8/92 clock is represented by a three-bit word.
The [worked example](PROOF.md#first-step-and-first-kind-of-mark)
shows how the machine can use q16 both to finish a repair and to beep,
without ever confusing the two jobs.

**Only beep:** state 16 reading 1, write 1, move right, enter state 1.
The first two marks are at ticks 443 and 6389 before the moves.

[Raw table](palette200.raw) · [Numeric notation](TABLE.md) · [Written proof](PROOF.md) · [Lean build](../lean-9x10/README.md)

[![Standard transition table preview](../../atlas/z2-clock101x2-preview.svg)](../../atlas/z2-clock101x2.svg)
