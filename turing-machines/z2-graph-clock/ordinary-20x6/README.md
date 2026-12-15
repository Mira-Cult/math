# 20-state, 6-symbol graph-clock beeper

This 116-arm machine starts on blank on a single unwrapped tape. Lean checks that it beeps infinitely often and never reaches an undefined transition. A proof of exact Z₂ nonprovability for this chart remains open.

The sole mark is **S reading 5**, taking `5RG`. The first two marks occur at ticks 81 and 1349, before the moves. Startup takes 79 paid moves and uses three startup-only arms; no dormant padding cells are needed.

[Raw table](palette116.raw) · [Loader notation](LOADER.md) · [Written proof](PROOF.md) · [Lean build](../lean-9x10/README.md)

[![Standard transition table preview](../../atlas/z2-clock20x6-preview.svg)](../../atlas/z2-clock20x6.svg)
