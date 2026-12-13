# 10-state, 10-symbol graph-clock beeper: 81 arms

The exact machine uses one head and an ordinary, two-way infinite tape.
From state 0 and head 0 on an all-blank tape, it beeps infinitely often
and never reaches an undefined transition. Lean verifies both facts.
The separate Z₂ nonprovability theorem remains open.

The sole mark is **state 6 reading symbol 3**: write 3, move right, and
enter state 8. Its first two marks occur at pre-move times 148 and 1416.
In Loader notation the marked arm is G on 3, `3RI`.

[Raw table](palette81.raw) · [Loader notation](LOADER.md) ·
[Written proof](PROOF.md) · [Lean build](../lean-9x10/README.md) ·
[Full atlas](../../atlas/z2-clock10x10.svg)

[![Standard transition table preview](../../atlas/z2-clock10x10-preview.svg)](../../atlas/z2-clock10x10.svg)

For a finite regression, run `python3 replay.py`. The unbounded result is
`Z2Entry81Final.recurrenceAndPaid`, checked from the exact table, not
inferred from a finite run.
