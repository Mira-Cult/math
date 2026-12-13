# 10-state, 9-symbol graph-clock beeper

This 90-arm table starts from blank tape and needs no separate startup
state or extra startup transition. Lean proves that the exact machine
beeps infinitely often and never encounters an undefined transition.
Whether Z₂ proves recurrence is a separate, open question for this chart.

The sole mark is **state 0 reading symbol 8**, writing 8, moving right
and entering state 3 (Loader **A on 8, `8RD`**). The first two marks are
at ticks 159 and 1427, before their moves.

[Raw table](palette90.raw) · [Loader notation](LOADER.md) ·
[Written proof](PROOF.md) · [Lean build](../lean-9x10/README.md)

[![Standard transition table preview](../../atlas/z2-clock10x9-preview.svg)](../../atlas/z2-clock10x9.svg)

This is the lower-symbol tradeoff. The 9×10 and 10×10 charts remain
available for their lower arm counts.
