# 120-state, 2-symbol graph-clock beeper

This 238-arm machine runs from blank on an ordinary two-way tape. Lean
checks that every step is defined and it beeps infinitely often. It
represents one cell of the 10×9/83 clock with four bits. The compiler shortens local paths, then shares helper states. The
[worked example](PROOF.md#how-shortening-one-trip-frees-a-state) shows how
removing a round trip makes two previously conflicting helpers compatible.

**Only beep:** state 102 reading 0, write 0, move right, enter state 19.
The first two marks are at ticks 149 and 8495 before the moves.

[Raw table](palette238.raw) · [Numeric notation](TABLE.md) · [Written proof](PROOF.md) · [Lean build](../lean-9x10/README.md)

[![Standard transition table preview](../../atlas/z2-clock120x2-preview.svg)](../../atlas/z2-clock120x2.svg)
