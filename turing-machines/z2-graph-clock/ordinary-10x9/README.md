# 10-state, 9-symbol graph-clock beeper

This 83-arm table starts from blank tape. Lean proves that the exact
machine beeps infinitely often and never encounters an undefined
transition. It uses nine symbols rather than the ten in the two
smaller-arm ordinary charts. Exact Z₂ nonprovability remains open.

The sole mark is **state 9 reading symbol 4**: write 4, move right and
enter state 6 (Loader **J on 4, `4RG`**). The first two marks occur
at ticks 19 and 1287, before their moves.

[Raw table](palette83.raw) · [Loader notation](LOADER.md) ·
[Written proof](PROOF.md) · [Lean build](../lean-9x10/README.md)

[![Standard transition table preview](../../atlas/z2-clock10x9-preview.svg)](../../atlas/z2-clock10x9.svg)
