# Four-cell clock: 120 states, 2 symbols, 238 paid arms

**Claim.** On an unwrapped two-way tape, start in q0 at position 0
with all cells 0. Every step has a defined left or right move. The
machine emits infinitely many 0s. Its only marked instruction is
**(102,0) → 0 R 19**, with PRE0 before the move. The two missing keys,
(81,0) and (94,0), are undefined, not halts.

[Z2Quad120x2_238.recurrenceAndPaid](../lean-9x10/src/Z2Quad120x2_238.lean)
proves `PRE0Recurs V ∧ ∀ n, Paid raw (V.run n)` for this literal chart
in the [sparse semantics](../lean-9x10/src/TMLib/Sparse.lean).
This is the deterministic cap-one graph clock. It does not establish
an internal Z₂ nonprovability theorem, cover all choices in the original
game, or prove that the machine is smallest.

## What a block means

Each cell i of the [10×9 source](../lean-9x10/src/Z2NineInk83Bridge.lean)
occupies positions 4i through 4i+3. The code is read left to right:

| Source symbol | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Bits | 0000 | 1111 | 0011 | 0111 | 0100 | 0001 | 1101 | 0101 | 1100 |

On entry in state q the physical head is at 4i plus the offset below.
At every such boundary the state number is the source state number.

| State | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Offset | 0 | 3 | 3 | 0 | 3 | 0 | 3 | 3 | 3 | 0 |

Both machines therefore start aligned. There is no seed, preprocessing,
initial positioning, extra track or external marker.

**First move.** The source reads 0 in q0 and writes 6, moving right to
q8. The physical machine visits q0, q51, q10, q72 and writes 1101 on
the four blank cells. It then passes through q11, q74, q53, preserving
each bit it crosses. Seven moves later it is at q8 at position 7, the
far end of the next block. This is true for any bits in that block.

**The mark.** The source's (9,4) arm keeps 4 and moves right to q6.
Its code 0100 is scanned by q9, q71, q50, q102. The fourth move emits
PRE0. Then q19, q89, q90 carry the head silently across three cells to
the required offset in q6. The source and target have the same output
word, not the same clock rate.

## How shortening one trip frees a state

The starting layout is the 126-state, 250-arm four-bit implementation.
That construction first emits 220 states and 333 arms for two nested
digit pairs, drops four obligations outside the original source contract,
then coalesces compatible controls. The new step changes the routes
themselves. Here is the first change, using **the old state numbers**.

When the source reads 2 in q9, it preserves 2 and moves right to q5.
The bits at offsets 2 and 3 are 11. In the middle of the old route:

| State, read | Write, move, next | Action |
| --- | --- | --- |
| q39, 1 | 0 R q115 | temporarily clear the first 1 |
| q115, 1 | 1 L q116 | visit the second 1 and return |
| q116, 0 | 1 L q25 | restore the first 1 |

These three moves leave both bits unchanged and finish one cell to the
left in q25, without an event. Replace them with **q39, 1 → 1 L q25**.
Checking every source arm shows this is the only use of that first key
and that no use of q116/read 0 remains. Now q116 needs only read 1,
while q118 needs only read 0. They can share a control. This saves a
state without identifying two incompatible actions. The shortcut is
**not** asserted for an unrestricted intermediate configuration.

The compiler applies 42 checked reroutings and five compatible joins.
For a rerouting it varies the write bit, direction and successor while
keeping the event fixed, keeps only routes satisfying the original block
contract, and rebuilds support. Every exterior crossing charges both
bit cases, regardless of the blank trajectory. One rerouting eliminates
an entire helper; the joins account for the other five retired controls.
Some reroutings change durations without changing the size. The total
of the 83 local durations falls from 611 to 575 moves. These are sums
over the source instruction set, not the time to run any one program.

The proof below checks the final chart directly against the 83 source
instructions. It does not assume the search was correct or that an
arbitrary intermediate machine admits these substitutions.

## Why it works on every step

1. **The precise source.** The
   [source theorem](../lean-9x10/src/Z2NineInk83Final.lean) supplies
   recurrence and definedness from blank. It uses the canonical one-copy
   growth and restart argument, including the actual
   [growth computation](../lean-9x10/src/Z2DirectStockCompleteGrow.lean).
   The equality `parent_exact` identifies the literal 83 rows checked here
   with that theorem's table by definitional equality. Neither a translator
   nor a ternary intermediate is an assumption of the final theorem.

2. **A finite certificate with arbitrary exterior.** The
   [frame checker](../lean-9x10/src/Z2ClearCross.lean) stores the state,
   signed relative head, the four current digits and the emitted word.
   Inside the block it performs the actual table instruction. Outside,
   both read 0 and read 1 must be defined, silent, and preserve the
   corresponding bit with the *same* direction and successor. Therefore
   the checker can advance without knowing anything else about the
   infinite exterior. `physicalProbe` proves this case split sound for one
   paid move; `physicalPath` iterates it. A missing key or a halt fails.
   The end test checks all four written digits, the exact next state,
   the signed displacement including the next offset, and the whole
   event word. This guard is stronger than the finite neighboring-letter
   test used to propose the allocation.

3. **All instructions.** The [literal core](../lean-9x10/src/Z2Quad120x2_238Core.lean)
   checks each of the 83 rows using its declared duration. The small
   batches bound replay memory, not the mathematical domain. The proof
   `folded` joins them and `tiled` transfers the result to the source.
   `chart` checks the 238 distinct keys, full state and bit counts,
   legal moving destinations and unique mark. It uses no axioms;
   `folded` and `tiled` use only propext.

4. **All time.** The frame lemma `one` returns a new alignment and the
   correct event word for every paying source step. Induction gives
   `aligned`: for each n there is a t between 4n and 25n with the entire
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
CHECK_NATIVE=1 bash ../lean-9x10/check.sh /path/to/z2_eq_bm4 238
```

The script checks the source digests and builds 23 BM4 units and 158 local
units in a fresh object directory with Lean 4.33.0-rc1 (62eed1db4d67),
`--trust=0` and warnings as errors. It uses only the specified package
cache; named legacy modules have tactic-style linter exceptions.
The [serializer](../lean-9x10/src/Z2Quad120x2_238Wire.lean) checks
both tables against these SHA-256 digests:

* Source: `ee4b561041f68e90466ee568f5e0d6f49a290abd4d4e26e004bad2034fe219cb`
* Binary: `59e8137e8ae18f2b54013f53b8252f7dca9bddb70faeaea7d78583bc69c61edc`

Omit `CHECK_NATIVE=1` to skip the separate [Racket replay](check.rkt).
It checks 83 × 9 legal contexts, then all 83 × 16 neighboring bitwords.
Every paid key has a witness. All 238 single-key deletions, a reversed
move, an extra startup PRE and loss of the mark fail this local contract.
This is not a claim about all possible reorganizations or deletion on the
blank trajectory alone.

In the finite blank comparison, 5,317,668 source moves take 41,277,125
physical moves and end at q1, head 20,395. Zero-based triples
(source tick, physical tick, physical head) are (19,149,−1) and
(1287,8495,−1). It visits all 83 source keys and 233 physical keys;
the other five, (48,0), (53,1), (115,0), (116,0) and (117,1), remain
charged. The unbounded result is the proof above, not this finite run.
