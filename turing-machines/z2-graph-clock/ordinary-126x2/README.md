# 126-state, 2-symbol graph-clock beeper

This 250-arm machine runs from blank on an ordinary two-way tape. Lean
checks that every step is defined and it beeps infinitely often. It
represents one cell of the 10×9/83 clock with four bits. By checking the
four-bit update directly, the compiler can share controls that a separate
pass over each digit pair would have to keep distinct.

**Only beep:** state 105 reading 0, write 0, move right, enter state 19.
The first two marks are at ticks 159 and 9183 before the moves.

[Raw table](palette250.raw) · [Numeric notation](TABLE.md) · [Written proof](PROOF.md) · [Lean build](../lean-9x10/README.md)

[![Standard transition table preview](../../atlas/z2-clock126x2-preview.svg)](../../atlas/z2-clock126x2.svg)
