# 34-state, 5-symbol graph-clock beeper

A 161-arm machine on one unwrapped tape. Lean checks that the blank run beeps infinitely often and every step is defined. This uses fewer symbols than the six-symbol chart, at a higher state and arm count. Exact Z₂ nonprovability remains open.

**Only beep:** state 31 reading symbol 0, write 0, move right, enter state 30. The first two marks are at ticks 14 and 1282, before the moves. The 12-step blank startup reuses existing arms.

[Raw table](palette161.raw) · [Numeric notation](TABLE.md) · [Written proof](PROOF.md) · [Lean build](../lean-9x10/README.md)

[![Standard transition table preview](../../atlas/z2-clock34x5-preview.svg)](../../atlas/z2-clock34x5.svg)
