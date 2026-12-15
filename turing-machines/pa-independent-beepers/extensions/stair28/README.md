# Stair-28: a 28-arm PA-independent beeper

**7 states, 7 symbols, 28 defined transition arms.** One head moves left or right on a two-sided line, starting in state 0 on a completely blank tape. The sole beep is **state 1 reading the blank symbol** (encoded as `0`); it writes the settled delimiter (encoded as `4`), moves left, and enters state 5. The machine continues executing. The 21 undefined slots are not counted.

## What Lean proves

1. **Stair-28 really beeps infinitely often.** For every tick bound `N`, there is a tick `t ≥ N` at which the blank-start machine is in state 1 reading blank.
2. **First-order Peano arithmetic (PA) can neither prove nor refute that statement.** Here “prove” refers to a derivation of the corresponding first-order sentence in PA, not a proof in Lean.

The [Lean theorem statements](lean/Stair28/Theorem.lean) put these claims first.
They also state the consistency formulation: **PA is consistent if and only if
PA does not prove that Stair-28 beeps infinitely often.** This is a theorem
*about* PA, checked in Lean; it is not an equivalence asserted *inside* PA.
The first theorem is unconditional.

[![Stair-28 transition table; state 1 reading blank is the only beep.](atlas.svg)](atlas.svg)

[Literal table](machine.tm) · [Marked arm](events.tsv) · [Written proof guide](PROOF.md) · [Rebuild the Lean proof](lean/README.md)

This is about **marked transitions**, not designated-state visits or ordinary nonhalting. No arm-minimality claim is made.

Run `sha256sum -c SHA256SUMS` to authenticate the literal files and atlas. The Lean rebuild checks the published table against the one used in the proof and separately replays the first 64,289 moves.
