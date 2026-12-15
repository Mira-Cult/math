# 12-state, 8-symbol graph-clock beeper

This 92-arm machine uses a single unwrapped tape and starts on blank.
Lean checks that it beeps infinitely often and never executes an
undefined transition. The exact Z₂ nonprovability result is open.

The sole mark is **state 11 reading symbol 7**: write 7, move right
and enter state 1 (Loader **L on 7, `7RB`**). The first two marks
occur at ticks 83 and 1351, before their moves.

[Raw table](palette92.raw) · [Loader notation](LOADER.md) ·
[Written proof](PROOF.md) · [Lean build](../lean-9x10/README.md)

[![Standard transition table preview](../../atlas/z2-clock12x8-preview.svg)](../../atlas/z2-clock12x8.svg)
