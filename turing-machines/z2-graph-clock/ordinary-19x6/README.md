# 19-state, 6-symbol graph-clock beeper

This 107-arm machine starts on blank on a single unwrapped tape. Lean checks that it beeps infinitely often and never reaches an undefined transition. A proof of exact Z₂ nonprovability for this chart remains open.

The sole mark is **E reading 1**, taking `1RC`. The first two marks occur at ticks 51 and 1319, before the moves. Startup takes 49 paid moves and uses two startup-only arms; no dormant padding cells are needed.

[Raw table](palette107.raw) · [Loader notation](LOADER.md) · [Written proof](PROOF.md) · [Lean build](../lean-9x10/README.md)

[![Standard transition table preview](../../atlas/z2-clock19x6-preview.svg)](../../atlas/z2-clock19x6.svg)
