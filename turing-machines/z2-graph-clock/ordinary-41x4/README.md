# 41-state, 4-symbol graph-clock beeper

This 162-arm machine starts from blank on a single unwrapped tape. Lean checks that every step is defined and that it beeps infinitely often. Two-cell lowering preserves the complete event sequence of the 9×10/82 source, with a variable but bounded number of physical steps per source step. Exact Z₂ nonprovability and size optimality are not claims of this chart.

**Only beep:** state 12 reading 1, write 1, move right, enter state 19. The first two marks occur at ticks 109 and 3633, before the moves.

[Raw table](palette162.raw) · [Numeric notation](TABLE.md) · [Written proof](PROOF.md) · [Lean build](../lean-9x10/README.md)

[![Standard transition table preview](../../atlas/z2-clock41x4-preview.svg)](../../atlas/z2-clock41x4.svg)
