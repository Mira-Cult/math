# Two-cell clock: 129 states, 2 inks, 257 paid arms

**Claim.** On a two-way infinite tape, initially all 0, the head starts
at 0 in q0. At every tick there is an explicit moving L/R instruction.
For every natural k the (k+1)-st emitted event exists and is the number
zero. The only marked key is **(128,0) → 0 R 19**, with PRE0 before the
move. Missing keys are undefined; no stopped or stationary step counts.

[Kernel endpoint](../lean-9x10/src/Z2Pair129x2_257.lean):
`Z2Pair129x2_257.recurrenceAndPaid` proves
`PRE0Recurs V ∧ ∀ n, Paid raw (V.run n)` in the ordinary
[sparse machine semantics](../lean-9x10/src/TMLib/Sparse.lean). This is the deterministic
cap-one clock. It is not a theorem about arbitrary game replies, internal
Z₂ unprovability, or a global lower bound on size. This point trades more
states and arms for a smaller alphabet.

## What is encoded

The [source](../lean-9x10/src/Z2Pair51x3_150.lean) has 51 states, 3 symbols
and 150 paid arms. A logical cell at i occupies exactly physical cells
2i and 2i+1. Codes in source-symbol order 0 through 2 are

```
00 11 01
```

At an instruction boundary the control is the source state. These
orientations, in state order 0 through 50, tell which end of the code
is at the head: R starts on 2i, L on 2i+1.

```
R L L R L R L L L R R R R R R L R R L R R L L L L L R R L R L R R L R L L R L R R R L L L L L L R L R
```

In particular blank maps to 00 and q0 starts on the left digit. No input
formatting, end marker, second track, or initial positioning is free or
needed. The 10×9/83 clock is lowered first to this 51×3/150 intermediate, then to binary. Both layers charge the full blank start. The intermediate here is not the 51×3/152 chart.

## Construction and proof

1. **Source recurrence.** The [source endpoint](../lean-9x10/src/Z2Pair51x3_150.lean)
   already establishes recurrence and definedness from blank. Its logical
   engine follows a canonical one-copy expansion. Each expansion above the
   first width-two fence descends in a generated-matrix well-order, so each
   such fence is reached in finitely many moves. The
   [growth theorem](../lean-9x10/src/Z2DirectStockCompleteGrow.lean) accounts for actual
   moves, and at a fence a register pass emits and establishes the next
   restart. The source endpoint transfers that result through its own
   checked blank initialization and paired-ray representation. The
   present proof imports this precise table theorem, not just the facts
   that an abstract process terminates or that a table has run a long time.

2. **Compiling the block.** First read one digit, temporarily rewrite it,
   and enter a state remembering which probe was used. Read the second
   digit and apply the source decision. When moving forward with a correct
   first digit, the head normally exits immediately. A turn or an
   incorrect first digit requires a return; on a forward move it then
   recrosses the second digit. This compiler can also force such a
   recross to share states. Four source keys use that option:

   | Source key | Second digit on first visit | Second digit on recross |
   | --- | ---: | ---: |
   | (10,2) | 1 | 0 |
   | (31,2) | 0 | 1 |
   | (32,0) | 1 | 0 |
   | (38,2) | 0 | 0 |

   The last case takes the detour even though both digits are already
   correct. No temporary ink remains when the pair is left.
   If the successor wants the far side of its own pair, pay
   one more move preserving the neighbor digit. Before sharing, the
   construction has 221 role states and 334 defined keys. Compatible
   roles can occupy the same physical state only if all coincident
   reads agree on write, move, successor class and event. Sharing gives
   129 states and 257 keys. This is a construction recipe, not the proof's
   trust boundary.

3. **Machine-level certificate.** [TwoCells](../lean-9x10/src/Z2TwoCells.lean) carries
   a frame consisting of control, relative head, both digits and the
   list of emitted events. It executes two, three or four moves on
   those digits. Every step is checked against the literal physical
   table. Missing instructions, halts and early escape fail. The frame
   must end with the entire expected pair and event list. A final
   crossing, when needed, has to work on *every* ink, preserve it,
   emit nothing and land in the exact successor state and position.
   The finite `tiled` theorem reflects these tests on all 150 source rows;
   the table and coverage tests `chart` and `tiled` require no axioms.
   The general `one` theorem proves the certificate sound on arbitrary
   aligned infinite tapes, preserving both exteriors and their positions.
   The partition, counts of hot occurrences and any solver are irrelevant
   to this argument.

4. **Iteration.** The all-zero configuration is aligned at time zero.
   By induction on n there is a physical t with 2n ≤ t ≤ 5n where the
   configurations are aligned and the entire emitted prefixes agree
   (`aligned`). Thus no event can disappear or be invented. Every requested
   position in the source output stream transfers to a physical prefix.
   Aligned endpoints are running and arbitrarily late. Since an undefined
   read or a halt would remain stopped, no earlier physical position can
   have failed. This proves recurrence and definedness. The time relation
   is variable, not equality of tick numbers.

5. **Two levels.** The [ternary stage](../lean-9x10/src/Z2Pair51x3_150.lean) encodes
   the [10×9/83 chart](../lean-9x10/src/Z2NineInk83Bridge.lean) by the same generic
   theorem. In original symbol order its codes are
   `00 11 01 21 20 02 12 22 10`, and its probes are
   `R L L R L R L L L R`. Every original step therefore takes between
   four and 25 binary moves. For every n, `chained` exhibits both the
   intermediate cut u and the binary cut t, with 4n ≤ t ≤ 25n. It
   preserves the two complete tape alignments and the original emitted
   prefix, not only the number of marks seen during a test. The only
   missing binary entry is (121,1); recurrence and definedness show
   that the blank run never attempts to use it.

## Replay

From this directory with [apgoucher/z2_eq_bm4 at
9bd7bb0](https://github.com/apgoucher/z2_eq_bm4/tree/9bd7bb00bf9f6f191be45704c38b9f019278765c)
and its pinned Lake dependencies:

```sh
git clone https://github.com/apgoucher/z2_eq_bm4.git /path/to/z2_eq_bm4
git -C /path/to/z2_eq_bm4 checkout --detach 9bd7bb00bf9f6f191be45704c38b9f019278765c
(cd /path/to/z2_eq_bm4 && lake exe cache get)
CHECK_NATIVE=1 bash ../lean-9x10/check.sh /path/to/z2_eq_bm4 257
```

The verifier starts a fresh machine and BM4 object directory with Lean
4.33.0-rc1 (62eed1db4d67), uses only the external Lake package cache,
and builds 23 BM4 modules plus 158 local units. It passes `--trust=0`
and `-DwarningAsError=true`; only listed legacy tactic-style checks
are disabled for their specific historical modules. The general proof
and final theorem report only propext, Classical.choice and Quot.sound.
The [serializer](../lean-9x10/src/Z2Pair129x2_257Wire.lean) emits all three literal tables.

* Original 83-arm SHA-256: `ee4b561041f68e90466ee568f5e0d6f49a290abd4d4e26e004bad2034fe219cb`
* Ternary source SHA-256: `fc8d0fac88a417158c1d15839b8414b07a359d3c46a676c93e48ce43c0e361ba`
* Physical SHA-256: `7511b81ab280e556289641599d246b1b66160ece79ca78e20cf6b7851065d61e`

Omit `CHECK_NATIVE=1` if Racket is unavailable. The extra
[independent replay](check.rkt) checks 150 × 4 local windows
(both neighboring digits are free). Counts by duration 2/3/4/5:
72, 58, 19, 1. Removing any single key breaks this local contract, **not**
necessarily the blank run. PRE deletion, an extra startup PRE and a
reversed move also fail. In this construction a source PRE occurs on
the second move of its physical block. This timing is checked separately
from the Lean equality of complete event words.

The native replay of 15,702,073 ternary ticks takes 45,014,599 physical
moves and ends in q1 at 20,395. The observed triples are
(source tick, physical tick, physical head), zero-based:
(59,159,−1), (3457,9069,−1). It visits 145 of 150 source keys and 247 of 257 physical keys.
Unvisited but still charged: (48,0), (53,1), (72,1), (95,1), (110,1), (114,0), (116,1), (124,0), (125,0), (126,1). The finite replay is not the
unbounded proof.
