# 38-state, 4-symbol graph-clock beeper

This 148-arm machine starts from blank on a single unwrapped tape. Lean checks that every step is defined and that it beeps infinitely often. Two-cell lowering preserves the complete event sequence of the 10×10/81 source, with a variable but bounded number of physical steps per source step. Exact Z₂ nonprovability and size optimality are not claims of this chart.

**Only beep:** state 33 reading 3, write 3, move right, enter state 8. The first two marks occur at ticks 453 and 4501, before the moves.

[Raw table](palette148.raw) · [Numeric notation](TABLE.md) · [Written proof](PROOF.md) · [Lean build](../lean-9x10/README.md)

[![Standard transition table preview](../../atlas/z2-clock38x4-preview.svg)](../../atlas/z2-clock38x4.svg)
