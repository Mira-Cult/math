# Stair on other tape models

The canonical binary [Stair-26 and state-marked companion](../README.md)
are unchanged. These blank-start extensions minimize the number of **defined
transition arms** rather than the number of states on a binary tape. An arm
is one defined (state, read-symbol) pair, including the marked pair and the
instructions used to initialize the tape.

| Extension | Tape | Symbols | Working states | Defined arms | Beep |
| --- | --- | ---: | ---: | ---: | --- |
| [Stair-38](stair38/README.md) | Two-sided line, ℤ | 5 | 11 | 38 | State 1 reads blank |
| [Stair-35](stair35/README.md) | Unwrapped square grid, ℤ² | 8 | 12 | 35 | State 1 reads blank |

Rendered atlases: [Stair-38](stair38/atlas.svg) · [Stair-35](stair35/atlas.svg).

Readable tables: [Stair-38](stair38/TABLE.md) · [Stair-35](stair35/TABLE.md).

Each machine has one head and starts on an entirely blank tape. A beep is a
marked transition, not a halt. The written proofs give the corresponding
infinite-beeping results and state the hypotheses for independence from
first-order PA. The replay checks are finite and do not replace those proofs.

The 35-arm lower bound applies to the exact first 1,913 physical moves of
the listed grid machine, including its writes and beep bits. It does not
exclude a smaller beeper with different motion, timing, or tape encoding.
There is no general minimum claim for either model.
