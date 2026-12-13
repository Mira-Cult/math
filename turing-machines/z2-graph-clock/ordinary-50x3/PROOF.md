# Two-cell clock: 50 states, 3 inks, 149 paid arms

**Claim.** On a two-way infinite tape, initially all 0, the head starts
at 0 in q0. At every tick there is an explicit moving L/R instruction.
For every natural k the (k+1)-st emitted event exists and is the number
zero. The only marked key is **(32,1) → 1 R 16**, with PRE0 before the
move. Missing keys are undefined; no stopped or stationary step counts.

[Kernel endpoint](../lean-9x10/src/Z2Pair50x3_149.lean):
`Z2Pair50x3_149.recurrenceAndPaid` proves
`PRE0Recurs V ∧ ∀ n, Paid raw (V.run n)` in the ordinary
[sparse machine semantics](../lean-9x10/src/TMLib/Sparse.lean). This is the deterministic
cap-one clock. It is not a theorem about arbitrary game replies, internal
Z₂ unprovability, or a global lower bound on size. This point trades more
states and arms for a smaller alphabet.

## What is encoded

The [source](../lean-9x10/src/Z2NineInk83Bridge.lean) has 10 states, 9 symbols
and 83 paid arms. A logical cell at i occupies exactly physical cells
2i and 2i+1. Codes in source-symbol order 0 through 8 are

```
00 12 01 22 21 02 11 20 10
```

At an instruction boundary the control is the source state. These
orientations, in state order 0 through 9, tell which end of the code
is at the head: R starts on 2i, L on 2i+1.

```
R R R R L R L R L R
```

In particular blank maps to 00 and q0 starts on the left digit. No input
formatting, end marker, second track, or initial positioning is free or
needed. The three paid source startup keys are included in the same local checks as all continuing arms.

## Construction and proof

1. **Source recurrence.** The [source endpoint](../lean-9x10/src/Z2NineInk83Final.lean)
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
   digit and apply the source decision. If the first digit was already
   correct and the move goes forward, the head can exit now. Otherwise
   return to store the final first digit; if necessary, recross the
   second. If the successor wants the far side of its own pair, pay
   one more move preserving the neighbor digit. Before sharing, the
   construction has 94 role states and 183 defined keys. Compatible
   roles can occupy the same physical state only if all coincident
   reads agree on write, move, successor class and event. Sharing gives
   50 states and 149 keys. This is a construction recipe, not the proof's
   trust boundary.

3. **Machine-level certificate.** [TwoCells](../lean-9x10/src/Z2TwoCells.lean) carries
   a frame consisting of control, relative head, both digits and the
   list of emitted events. It executes two, three or four moves on
   those digits. Every step is checked against the literal physical
   table. Missing instructions, halts and early escape fail. The frame
   must end with the entire expected pair and event list. A final
   crossing, when needed, has to work on *every* ink, preserve it,
   emit nothing and land in the exact successor state and position.
   The finite `tiled` theorem reflects these tests on all 83 source rows;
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

## Replay

From this directory with [apgoucher/z2_eq_bm4 at
9bd7bb0](https://github.com/apgoucher/z2_eq_bm4/tree/9bd7bb00bf9f6f191be45704c38b9f019278765c)
and its pinned Lake dependencies:

```sh
git clone https://github.com/apgoucher/z2_eq_bm4.git /path/to/z2_eq_bm4
git -C /path/to/z2_eq_bm4 checkout --detach 9bd7bb00bf9f6f191be45704c38b9f019278765c
(cd /path/to/z2_eq_bm4 && lake exe cache get)
CHECK_NATIVE=1 bash ../lean-9x10/check.sh /path/to/z2_eq_bm4 149
```

The verifier starts a fresh machine and BM4 object directory with Lean
4.33.0-rc1 (62eed1db4d67), uses only the external Lake package cache,
and builds 23 BM4 modules plus 157 local units. It passes `--trust=0`
and `-DwarningAsError=true`; only listed legacy tactic-style checks
are disabled for their specific historical modules. The general proof
and final theorem report only propext, Classical.choice and Quot.sound.
The [serializer](../lean-9x10/src/Z2Pair50x3_149Wire.lean) emits both literal tables.

* Source SHA-256: `ee4b561041f68e90466ee568f5e0d6f49a290abd4d4e26e004bad2034fe219cb`
* Physical SHA-256: `ad761ccad8398573298d9a5b5e76d1ed05d0c1d1ee32f24330d59b54260ce7a3`

Omit `CHECK_NATIVE=1` if Racket is unavailable. The extra
[independent replay](check.rkt) checks 83 × 9 local windows
(both neighboring digits are free). Counts by duration 2/3/4/5:
32, 21, 28, 2. Removing any single key breaks this local contract, **not**
necessarily the blank run. PRE deletion, an extra startup PRE and a
reversed move also fail. In this construction a source PRE occurs on
the second move of its physical block. This timing is checked separately
from the Lean equality of complete event words.

The native replay of 5,317,668 source ticks takes 15,356,016 physical
moves and ends in q1 at 10,196. The observed triples are
(source tick, physical tick, physical head), zero-based:
(19,57,−1), (1287,3529,−1). It visits all 83 source keys and 146 of 149 physical keys.
Unvisited but still charged: (11,2), (17,2), (22,1). The finite replay is not the
unbounded proof.
