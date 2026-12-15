# 129-state, 2-symbol graph-clock beeper

This 257-arm machine starts from blank on a single unwrapped tape. Lean checks that every step is defined and that it beeps infinitely often. Two-cell lowering preserves the complete event sequence of the 51×3/150 source, with a variable but bounded number of physical steps per source step. Exact Z₂ nonprovability and size optimality are not claims of this chart.

**Only beep:** state 128 reading 0, write 0, move right, enter state 19. The first two marks occur at ticks 159 and 9069, before the moves.

[Raw table](palette257.raw) · [Numeric notation](TABLE.md) · [Written proof](PROOF.md) · [Lean build](../lean-9x10/README.md)

[![Standard transition table preview](../../atlas/z2-clock129x2-preview.svg)](../../atlas/z2-clock129x2.svg)
