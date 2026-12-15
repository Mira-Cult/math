# Stair on other tape models

The canonical binary [Stair-26 and state-marked companion](../README.md)
are unchanged. These blank-start extensions optimize the number of
**defined transition arms** rather than the number of states on a binary
tape. An arm is one defined (state, read-symbol) pair, including the
marked pair and the instructions used to initialize the tape.

| Extension | Tape | Symbols | Working states | Defined arms | Beep |
| --- | --- | ---: | ---: | ---: | --- |
| [Stair-28](stair28/README.md) | Two-sided line, ℤ | 7 | 7 | 28 | State 1 reads blank |
| [Stair-36](stair36/README.md) | Two-sided line, ℤ | 5 | 11 | 36 | State 1 reads blank |
| [Stair-36 (ternary)](stair36-ternary/README.md) | Two-sided line, ℤ | 3 | 13 | 36 | State B (state 1) reads blank |
| [Stair-34](stair34/README.md) | Unwrapped square grid, ℤ² | 7 | 11 | 34 | State 1 reads blank |

Each machine has one head and starts on an entirely blank tape. A beep
is a marked transition, not a halt. Each version's written proof
establishes infinite beeping and states the hypotheses for independence
from first-order PA. [Stair-28](stair28/lean/README.md) and [ternary Stair-36](stair36-ternary/lean/README.md) also have replayable Lean proofs of their exact marked recurrence and PA independence. The finite replay checks do not replace those proofs.

## Transition atlases

### Stair-28 on a line

[![Stair-28 transition table; state 1 reading blank is the only beep.](stair28/atlas.svg)](stair28/atlas.svg)

### Stair-36 on a line

[![Stair-36 transition table. The only marked transition is state 1 reading the blank symbol.](stair36/atlas.svg)](stair36/atlas.svg)

### Ternary Stair-36 on a line

[![Ternary Stair-36 transition table. Only state 1 reading blank beeps.](stair36-ternary/atlas.svg)](stair36-ternary/atlas.svg)

### Stair-34 on an unwrapped square grid

[![Stair-34 transition table with compass moves. The only marked transition is state 1 reading the blank symbol.](stair34/atlas.svg)](stair34/atlas.svg)

The [34-arm trace certificate](stair34/EXACT_PREFIX.md) proves that
reproducing the exact first 737 physical moves of Stair-34, including
its tape writes and beep bits, requires all 34 arms. It does not
rule out another timing, geometry, or encoding. There is no general
minimum claim for any of these machines.

## Earlier versions

The previous [38-arm line machine](stair38/README.md) and
[35-arm grid machine](stair35/README.md) remain available at their original
URLs, including their atlases ([38](stair38/atlas.svg), [35](stair35/atlas.svg))
and readable tables ([38](stair38/TABLE.md), [35](stair35/TABLE.md)).
The [35-arm trace certificate](stair35/EXACT_PREFIX.md) concerns the
first 1,913 physical moves of that earlier grid machine only.
