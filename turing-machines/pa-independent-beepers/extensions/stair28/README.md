# Stair-28: a 28-arm PA-independent beeper

**7 states, 7 symbols, 28 defined transition arms.** One head moves left or right on a two-sided line, starting in state 0 on a completely blank tape. The sole beep is **state 1 reading the blank symbol** (encoded as `0`); it writes the settled delimiter (encoded as `4`), moves left, and enters state 5. The machine continues executing. The 21 undefined slots are not counted.

[![Stair-28 transition table; state 1 reading blank is the only beep.](atlas.svg)](atlas.svg)

[Literal table](machine.tm) · [Marked arm](events.tsv) · [Written proof guide](PROOF.md) · [Lean proof and rebuild](lean/README.md)

Lean proves that this exact blank-start machine beeps infinitely often and that first-order Peano arithmetic (PA) proves neither this statement nor its negation. The formal statement is about arbitrarily late **marked transitions**, not designated-state visits or ordinary nonhalting. No arm-minimality claim is made.

Run `sha256sum -c SHA256SUMS` to authenticate the literal files and atlas. The Lean rebuild checks the published table against the one used in the proof and separately replays the first 64,289 moves.
