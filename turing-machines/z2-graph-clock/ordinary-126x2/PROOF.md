# Four-cell clock: 126 states, 2 symbols, 250 paid arms

**Claim.** On an unwrapped two-way tape, start in q0 at position 0
with all cells 0. Every step has a defined left or right move. The
machine emits infinitely many 0s. Its only marked instruction is
**(105,0) → 0 R 19**, with PRE0 before the move. The two missing keys,
(103,1) and (118,1), are undefined, not halts.

[Z2Quad126x2_250.recurrenceAndPaid](../lean-9x10/src/Z2Quad126x2_250.lean)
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
Its code 0100 is scanned by q9, q71, q50, q105. The fourth move emits
PRE0. Then q19, q90, q91 carry the head silently across three cells to
the required offset in q6. The source and target have the same output
word, not the same clock rate.

## Why joining the two encodings saves arms

One way to obtain the codebook is to expand the nine letters to pairs
of ternary digits, then use 00, 11, 01 for ternary 0, 1, 2. A separately
correct second compiler pass would preserve *every* transition of the
intermediate machine under its own entry conditions. That is more than
the original nine-letter program needs. This construction instead starts
and ends each witness at a four-bit boundary of the original program.

The proposed nested implementation has 220 unshared controls and 333
keys. The compiler explores every original row and every legal adjacent
letter on the side of motion. Four obligations to preserve an intermediate
neighbor digit are never presented in those windows. In unshared role
notation they are neighbor 35/read 0, 23/read 1, 46/read 0 and 42/read 1.
After dropping just these obligations, 329 keys remain. Two obligations
may share a physical key only when write, direction, event and destination
after allocation agree. The result is 126 controls and 250 keys. These
are not deletions from the 129-state chart, nor does the argument assume
that an unobserved blank-run instruction can be deleted.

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

3. **All instructions.** The [literal core](../lean-9x10/src/Z2Quad126x2_250Core.lean)
   checks each of the 83 rows using its declared duration. The small
   batches bound replay memory, not the mathematical domain. The proof
   `folded` joins them and `tiled` transfers the result to the source.
   `chart` checks the 250 distinct keys, full state and bit counts,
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
CHECK_NATIVE=1 bash ../lean-9x10/check.sh /path/to/z2_eq_bm4 250
```

The script checks the source digests and builds 23 BM4 units and 158 local
units in a fresh object directory with Lean 4.33.0-rc1 (62eed1db4d67),
`--trust=0` and warnings as errors. It uses only the specified package
cache; named legacy modules have tactic-style linter exceptions.
The [serializer](../lean-9x10/src/Z2Quad126x2_250Wire.lean) checks
both tables against these SHA-256 digests:

* Source: `ee4b561041f68e90466ee568f5e0d6f49a290abd4d4e26e004bad2034fe219cb`
* Binary: `4aa9b4fb67edd2ae6fe9c61a9b93706f1cc45b0b160bbc99e46cdb5729a659e0`

Omit `CHECK_NATIVE=1` to skip the separate [Racket replay](check.rkt).
It checks 83 × 9 legal contexts, then all 83 × 16 neighboring bitwords.
Every paid key has a witness. All 250 single-key deletions, a reversed
move, an extra startup PRE and loss of the mark fail this local contract.
This is not a claim about all possible reorganizations or deletion on the
blank trajectory alone.

In the finite blank comparison, 5,317,668 source moves take 46,719,525
physical moves and end at q1, head 20,395. Zero-based triples
(source tick, physical tick, physical head) are (19,159,−1) and
(1287,9183,−1). It visits all 83 source keys and 245 physical keys;
the other five, (48,0), (53,1), (121,0), (122,0) and (123,1), remain
charged. The unbounded result is the proof above, not this finite run.
