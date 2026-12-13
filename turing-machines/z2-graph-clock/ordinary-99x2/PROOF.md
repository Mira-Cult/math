# Three-cell clock: 99 states, 2 symbols, 197 paid arms

**Claim.** On an unwrapped two-way tape, start in q0 at position 0
with all cells 0. Every step has a defined left or right move. The
machine emits infinitely many 0s. Its only marked instruction is
**(16,1) → 1 R 1**, with PRE0 before the move. 197 keys are defined; (43,1) is the only hole.

[Z2Triple99x2_197.recurrenceAndPaid](../lean-9x10/src/Z2Triple99x2_197.lean)
proves `PRE0Recurs V ∧ ∀ n, Paid raw (V.run n)` for this literal chart
in the [sparse semantics](../lean-9x10/src/TMLib/Sparse.lean).
This is the deterministic cap-one graph clock. The theorem does not
assert nonprovability inside Z₂, cover all choices in the original
game, or prove minimality.

## What a block means

Each cell i of the [12×8 source](../lean-9x10/src/Z2EightInk92Bridge.lean)
occupies positions 3i through 3i+2. Read the bits left to right:

| Source symbol | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Bits | 000 | 010 | 101 | 111 | 110 | 011 | 100 | 001 |

At the start of an encoded step the physical state number is the
source state number. Add the following offset to 3i to find the head.
An offset of 0 means scan rightward; 2 means scan leftward.

| State | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Offset | 0 | 0 | 2 | 0 | 2 | 0 | 2 | 0 | 2 | 0 | 0 | 0 |

State 0 starts at offset 0 and symbol 0 is 000. Both machines
therefore start aligned, without a prepared tape, extra track,
external marker or uncharged positioning move.

## First step and first kind of mark

The source starts by reading 0 and writing 2, moving right to q8.
The binary machine must turn 000 into 101 without knowing the whole
input word on the first two reads. On blank it follows this path:

| Head before move | 0 | 1 | 2 | 1 | 0 | 1 | 2 | 3 | 4 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| State | 0 | 12 | 13 | 19 | 18 | 17 | 16 | 15 | 14 |
| Write and move | 0R | 0R | 0L | 0L | 1R | 0R | 1R | 0R | 0R |

At position 2, q16 reads a temporary 0 and **silently** restores 1.
The two rightward passes in q15 and q14 preserve either neighboring
bit. At tick 9 the machine is in q8 at position 5, the right end of
the next block. No other bit was changed.

Now consider the source's unique mark (11,7) → 7 R 1. This time
the word 001 is read in q11, q17, q16. The first two bits stay 0;
on the third read q16 sees 1 and emits PRE0, preserving that 1 and
arriving directly in q1. The machine shares the state but not the
read key. It preserves the **word of events**, not their timestamps.

## Why three bits are enough

This compilation starts from eight letters, so every possible three-bit
word has a meaning. The decoder reads the first two bits, writing a
tentative bit each time. The third bit identifies the source instruction
and determines whether to emit. If the move is against the scan, the
return path normally repairs both earlier bits and exits after five moves. If
the move continues with the scan, the decoder can exit at once, revisit
the middle bit, or revisit both. That costs three, five or seven moves
before the next block. Crossing to its opposite end, when required,
costs two additional silent moves.

## Why two extra moves can save a state

In the previous 100×2 machine the first tentative write was fixed by
the state and the first bit. Now there is a way to change it after
seeing **two** bits. On prefix 00 in source states 7 and 9, the head
backs up one cell before probing the third bit. The visits in order
are 0, 1, 0, 1, 2. State 7 has painted 11 before reading bit 2;
state 9 has painted 10. Neither prefix can emit.

For example, at q7 with input 000, the source wants 100 and a left
move to q8. Here is the whole seven-move implementation.

| Relative position | 0 | 1 | 0 | 1 | 2 | 1 | 0 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| State | 7 | 86 | 84 | 63 | 87 | 89 | 88 |
| Write and move | 0R | 1L | 1R | 1R | 0L | 0L | 1L |

In the first four steps the word changes from 000 to 010 to 110.
The last three restore the middle bit, leave 100 and put q8 at
relative position −1, precisely the right end of the block to the
left. These are paid moves on the original tape.

With these two prefix revisits, eleven scratch adjustments and two
extra return trips on source keys (1,7) and (10,7), the unshared
program has 187 controls and 281 keys. Two obligations sharing a
physical key must agree on write, direction, event and the destination
after packing. The complete result is 99 controls and 197 keys, down
from [100 and 198](../ordinary-100x2/PROOF.md). Among the 92 source
instructions, 40, 28, 19 and 5 take 3, 5, 7 and 9 physical moves
respectively. This is a checked construction, not an optimality claim.

## Why it works on every step

1. **The precise source.** The
   [source theorem](../lean-9x10/src/Z2EightInk92Final.lean) supplies
   recurrence and definedness from blank. It uses the canonical one-copy
   growth and restart argument, including the actual
   [growth computation](../lean-9x10/src/Z2DirectStockCompleteGrow.lean).
   The equality `parent_exact` identifies the literal 92 rows checked here
   with that theorem's table by definitional equality. Neither a translator
   nor a search result is an assumption of the final theorem.

2. **A finite certificate with arbitrary exterior.** The
   [frame checker](../lean-9x10/src/Z2BinaryBlock.lean) stores the state,
   signed relative head, the three current digits and the emitted word.
   Inside the block it performs the actual table instruction. Outside,
   both read 0 and read 1 must be defined, silent, and preserve the
   corresponding bit with the *same* direction and successor. Therefore
   the checker can advance without knowing anything else about the
   infinite exterior. `physicalProbe` proves this case split sound for one
   paid move; `physicalPath` iterates it. A missing key or a halt fails.
   The end test checks all three written digits, the exact next state,
   the signed displacement including the next offset, and the whole
   event word. This guard is stronger than the finite neighboring-letter
   test used to propose the allocation.

3. **All instructions.** The [literal core](../lean-9x10/src/Z2Triple99x2_197Core.lean)
   checks each of the 92 rows using its declared duration. The small
   batches bound replay memory, not the mathematical domain. The proof
   `folded` joins them and `tiled` transfers the result to the source.
   `chart` checks the 197 distinct keys, full state and bit counts,
   legal moving destinations and unique mark. It uses no axioms;
   `folded` and `tiled` use only propext.

4. **All time.** The frame lemma `one` returns a new alignment and the
   correct event word for every paying source step. Induction gives
   `aligned`: for each n there is a t between 3n and 11n with the entire
   tapes aligned and identical emitted prefixes. Applying this to every
   requested event proves recurrence. Aligned cuts are running and
   arbitrarily late; a missing instruction or halt would be permanently
   stopped, so no physical step can have failed. The final dependencies
   are the standard three axioms propext, Classical.choice and Quot.sound.

## Reproduce

From this folder, with [Goucher's development](https://github.com/apgoucher/z2_eq_bm4/tree/9bd7bb00bf9f6f191be45704c38b9f019278765c):

```sh
git clone https://github.com/apgoucher/z2_eq_bm4.git /path/to/z2_eq_bm4
git -C /path/to/z2_eq_bm4 checkout --detach 9bd7bb00bf9f6f191be45704c38b9f019278765c
(cd /path/to/z2_eq_bm4 && lake exe cache get)
CHECK_NATIVE=1 bash ../lean-9x10/check.sh /path/to/z2_eq_bm4 197
```

The script checks the source digests and builds 23 BM4 units and 158 local
units in a fresh object directory with Lean 4.33.0-rc1 (62eed1db4d67),
`--trust=0` and warnings as errors. It uses only the specified package
cache; named legacy modules have tactic-style linter exceptions.
The [serializer](../lean-9x10/src/Z2Triple99x2_197Wire.lean) prints the literal source and binary tables. The endpoint checks that
the source is the inherited table by definitional equality. The build
checks both serializations against these SHA-256 digests:

* Source: `11418c1bb85c8f596fff85efb9562970e81a0103f40f40af8aede25504657192`
* Binary: `9ee68146bafdc1cd98f85436e86e8105f1a1df89a4fe8718b024bf10c1a601ca`

Omit `CHECK_NATIVE=1` to skip the separate [Racket replay](check.rkt).
It checks 92 × 8 neighboring words, exhaustive for this codebook.
Every paid key has a local witness. All 197 single-key deletions,
a reversed move, an extra startup PRE and loss of the mark fail this
local contract. This does not prove every key necessary for the blank
trajectory alone.

In the finite blank comparison, 5,317,668 source moves take 24,212,944
physical moves and end at q5, head 15,102. Zero-based triples
(source tick, physical tick, physical head) are (83,459,−1) and
(1351,6519,−1). It visits all 92 source keys and 195 binary keys.
The other two, (67,0) and (73,0), remain charged. The unbounded
claim follows from the proof above, not from this finite run.
