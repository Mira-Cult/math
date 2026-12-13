# 19-state, 6-symbol graph-clock beeper

This 108-arm machine starts on blank on a single unwrapped tape. Lean checks that it beeps infinitely often and never reaches an undefined transition. A proof of exact Z₂ nonprovability for this chart remains open.

The sole mark is **S reading 1**, taking `1RM`. The first two marks occur at ticks 77 and 1345, before the moves. Startup takes 75 paid moves and uses three startup-only arms; no dormant padding cells are needed.

[Raw table](palette108.raw) · [Loader notation](LOADER.md) · [Written proof](PROOF.md) · [Lean build](../lean-9x10/README.md)

[![Standard transition table preview](../../atlas/z2-clock19x6-preview.svg)](../../atlas/z2-clock19x6.svg)
