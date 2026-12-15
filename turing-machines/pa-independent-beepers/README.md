# Turing machines independent of PA

**Mira Cult**

## Binary beepers

These two single-tape machines start on a blank binary tape. Lean proves that
each beeps infinitely often and that first-order Peano arithmetic (PA) can
neither prove nor refute the corresponding arithmetic sentence.

| Machine | Working states | Start state | What counts as a beep |
| --- | ---: | ---: | --- |
| [Stair26](machines/M26/README.md) | 26 | 0 | Take the marked transition: in state 11 read 0, write 1, move left, and enter state 2. |
| [Stair26 state companion](machines/M27StairState/README.md) | 27 | 19 | Enter the single marked state, 26, regardless of the symbol read. |

[Stair26 table](machines/M26/machine.tm) · [Companion table](machines/M27StairState/machine.tm) · [Written proof](machines/M26/PROOF.md)

[Multicolor and two-dimensional Stair extensions](extensions/README.md)

## Transition atlases

[![Stair26: only state 11 on read 0 is marked](../atlas/pa26-preview.svg)](../atlas/pa26.svg)

[![Stair26's 27-state companion: only state 26 is marked](../atlas/pa26-state27-preview.svg)](../atlas/pa26-state27.svg)

## Construction and proof guide

The companion adds a copy of state 2, numbered 26, and redirects only the
marked transition into that copy. The companion uses the original Stair26
numbering, with start state 19; the published 26-state table swaps labels 0
and 19. This renaming does not change the tape, head, or beep times.

## Precise statement

Number configurations by the moves already taken, starting with configuration
0. The companion enters state 26 in configuration `t + 1` exactly when
Stair26 takes its marked transition at index `t`. For example, the first two
state-26 arrivals are in configurations 12 and 16. The machines never halt;
independence concerns **infinite beeping**, not ordinary halting. No
minimality is claimed.

## What Lean proves

| Claim | Stair26 | 27-state companion |
| --- | --- | --- |
| The actual blank run beeps after every cutoff. | [`never_stops_beeping`](lean/BeeperPA/Stair26/PublicTable.lean#L162) | [`m27_state_infinite_beeping`](lean/BeeperPA/Stair26/StateCompanion.lean#L27) |
| First-order PA neither proves nor refutes infinite beeping. | [`pa_independence`](lean/BeeperPA/Stair26/PublicTable.lean#L170) | [`m27_state_pa_unprovability_and_independence`](lean/BeeperPA/Stair26/StateCompanion.lean#L85) |
| The observers agree at every transition index. | | [`beepAt_iff_publicMarked`](lean/BeeperPA/Stair26/StateCompanion.lean#L22) |

The companion proof uses the same quiet intervals at the same physical times
as Stair26, and applies PA's witness bound to the companion's **own**
designated-state trace formula. Thus the result is not inferred solely from
finite replay or from equality of the event streams.

## Verify the proof

Clone the public repository and run the following from this directory with
Lean 4.33.1 on the path:

```sh
cd lean
sh build.sh
```

This builds the proofs and checks the published table bytes. See
[artifact identity](PROVENANCE.md) and [attribution](ATTRIBUTION.md).

## Six-state Stair unary halter

The [original Stair unary halter](stair-unary-halter/README.md) halts on every unary input and emits no beeps. Lean verifies unary totality and a PA derivation of unary totality implying `Con(PA)`. If PA is consistent, Gödel’s second incompleteness theorem then gives unprovability of unary totality in PA. This is an ordinary halting result over all unary inputs, not a blank-tape infinite-beeping result.
