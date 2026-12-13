# The 95-arm 14-state, 7-symbol beeper: blank-start theorem

The chart uses a single two-way infinite tape initially filled with 0,
starts in state 0 at position 0, and moves left or right at every paid step.
A transition with PRE0 emits the number zero **before** moving; an absent
transition is undefined. In particular, an absent transition is neither a
silent self-loop nor a paid halt.

**Theorem.** From blank, the chart always has a defined moving transition,
and for every natural number k it emits a (k+1)-st event, whose value is zero.

| Paid arms | Sole marked transition (read → write, move, next) | Exact Lean endpoint | Extra startup arms |
| ---: | --- | --- | --- |
| 95 | (13,6) → 6 R 6 | [Z2SevenInk95Final.recurrenceAndPaid](../lean-9x10/src/Z2SevenInk95Final.lean) | 1 |

The statement is `PRE0Recurs V ∧ ∀ n, Paid target (V.run n)`.
[Paid and PRE0Recurs](../lean-9x10/src/TMLib/Sparse.lean) refer to actual events and
actual defined keys of the stated machine. There are no outstanding growth,
scheduler or recurrence hypotheses in the final theorem. This is
an ambient Lean theorem about a deterministic, **cap-one** clock. It does
**not** derive internal unprovability in Z₂, implement arbitrary game replies,
or prove that these sizes are minimal.

## Proof

**1. A descent to the next output.** At height h start from the designated
restart matrix. Consider the walk expanding by one at each live pivot. Above
width two, an expansion is a strict change by
[NearOneStrict](../lean-9x10/src/NearOneStrict.lean). The bridge sends a tracked expansion
to a strict descent in the generated-matrix relation. Induction on
accessibility in Goucher's well-order therefore reaches width at most two
in finitely many steps; otherwise another related smaller array would
always exist. See [NearCapOneTermination.allNear](../lean-9x10/src/NearCapOneTermination.lean)
and [NearFirstFence](../lean-9x10/src/NearFirstFence.lean). Only the matrix well-order
slice is imported from the external development.

**2. Every logical step is implemented.** A graph cut records the ordered
column positions, the encoded matrix and the head at the live boundary.
Group together a finite run of terminal drops. If it ends above width two
at a live pivot, the growth lemma must produce a nonempty silent segment
ending at the cut for the one-copy expansion. The proof locates the actual
last live column and its predecessor, then
[the source schedule](../lean-9x10/src/Z2SourceScheduledProducer.lean) supplies the donor
word. [Ingress](../lean-9x10/src/Z2DirectStockIngress.lean) consumes the stock,
[the schedule](../lean-9x10/src/Z2DirectStockSchedule.lean) executes copies and credits,
and the final commit restores a canonical cut.
[CompleteGrow.grow](../lean-9x10/src/Z2DirectStockCompleteGrow.lean) proves the new
matrix encoding, boundary and all intervening moves, rather than assuming
a high-level operation takes place. This discharges the `Grow` premise of
[the epoch argument](../lean-9x10/src/Z2DirectStockConditionalEpoch.lean).

At the two-column fence the register segment emits exactly one zero and
establishes the restart for h+1. Induction on the distance to the first
fence proves a silent trace to that fence; induction on the requested
number of further epochs concatenates these traces and register segments.
Each epoch contains at least one move, so the resulting defined prefixes
are arbitrarily long. Compose with the checked logical startup. This proves
both recurrence and absence of an undefined logical step.

**3. Why the 95-arm chart can skip a round trip.** Here state numbers are
logical roles, not the physical row numbers in the table. The end cell E carries a reservation 9. A direct way to distinguish
refund from burn would be to write 10 temporarily at E, return to pivot p,
change 7 there to 8, cross the stock eastward again and clear the
reservation. That would cost 1 + 2(E−p) silent moves.

Instead split the leftward scans by **control**. Burn uses the freed role
112 on the stock interior and turns on 7 by writing 2; refund uses role
10 and can turn on 7 or 6 without changing either. Now the pivot already
has the right form for refund. On 9, role 13 clears E and goes left to
17 in one step. If the underlying tape t has t(E)=0 and t(p)=7,
clearing the overlay at E restores t exactly, which is also t with 7
written at p. This is [redeemSafe](../lean-9x10/src/Z2DirectStockStock.lean).
[The stock caller](../lean-9x10/src/Z2DirectStockStockCaller.lean) proves these
conditions for actual cuts after all burns; [refund](../lean-9x10/src/Z2DirectStockRefundCaller.lean)
and the ensuing pivot turn accept the new representation. The warm leg
still has its original 8. The shorter silent program has a 29-module logical proof.

**4. How more logical roles fit onto fourteen shared states and seven inks.**
Pair the logical tape with the issued tape after translating logical positions by +3. At their aligned heads,
read one infinite ray starting at the head in the current direction and
the opposite ray starting one cell behind. A role gives the two machine
states, a direction and a finite grammar state for each ray. Acceptance
means that *every* cell of that infinite ray follows its grammar; it is
not a finite window. For instance, inside the designated right suffix,
a divider is painted 4 and forces the next pair to be (X,2). A LAST,
even one using physical ink 2, is forbidden there. The statement holds
at every offset, not on arbitrary body tape:
[dividerThenX](../lean-9x10/src/Z2SevenInk95Suffix.lean).

For each role and accepted leading pair with a defined logical arm, the
finite [closure check](../lean-9x10/src/Z2SevenInk95Bridge.lean) exhibits a defined
physical arm with identical move and event, and
supplies the next role. A straight move pops the active ray and
pushes the written pair on the other; a reversal swaps their roles.
The grammar inclusion and push conditions suffice to re-establish
acceptance of the entire two rays. This is the generic
[forward lemma](../lean-9x10/src/Z2RegularTransport.lean). A missing logical arm
imposes no such condition; step 2 proves why this case is never used.

**5. Only one extra instruction to start.** The 66 ribbon roles have
276 enabled logical read obligations. They share 94 physical keys;
[owners](../lean-9x10/src/Z2SevenInk95Bridge.lean) checks that each has a logical owner.
The 95th key, (6,4) → 5 R 8, is an extra paid instruction. The full table
has three undefined slots, (1,1), (11,3) and (11,4). The physical
initializer executes the extra instruction at tick 31; all its other
steps use continuing keys. [exactNursery](../lean-9x10/src/Z2SevenInk95Final.lean)
proves that tick 31 is the **only** use over the entire blank execution.

The silent logical prefix ends at tick 83 with role 111, head 1, and
7719 at positions −1 through 2. Translate these positions by +3. The
physical silent prefix ends at tick 64 with state 10 and head 4:

| Physical position | −3 | −2 | −1 | 0 | 1 | 2 | 3 | 4 | 5 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Logical (translated) | 0 | 0 | 0 | 0 | 0 | 7 | 7 | 1 | 9 |
| Physical | 1 | 5 | 6 | 5 | 1 | 6 | 6 | 5 | 1 |

All other cells are blank. The base role looks left from cell 4.
The other ray sees the pair (9,1) followed by blank pairs. The first five
physical cells in the table are left exactly as written, not erased.
The base ray admits (0,1), (0,5), (0,6), but for any *paid* logical read
of zero, [zeroCheck and noDirtyRead](../lean-9x10/src/Z2SevenInk95Bridge.lean)
force the physical read to be zero as well. A first visit to any of those
five cells is impossible: neither machine has yet changed the corresponding
cell since the junction, so its logical letter would still be zero and its
physical ink nonzero. Thus the five cells remain dormant and, since every
move is by one cell, the head never moves back to position 1 or farther
left. See [dormantCells and rightOfPadding](../lean-9x10/src/Z2SevenInk95Final.lean).

**6. Transfer of all outputs.** Induction with the forward lemma
gives [shared and aligned](../lean-9x10/src/Z2SevenInk95Final.lean): at every logical
tick 83+n and physical tick 64+n the paired-tape invariant holds,
the two heads remain separated by the same offset of three cells and the accumulated
event words are equal. The 19-tick saving is a one-time startup
advantage, not a delay per event. Every logical event follows the silent
prefix and therefore has a physical counterpart. The resulting live
prefixes are arbitrarily long. Since a missing transition or a halt
cannot recover a live state, every physical step is paid.

## Verification from source

Use [apgoucher/z2_eq_bm4 at 9bd7bb0](https://github.com/apgoucher/z2_eq_bm4/tree/9bd7bb00bf9f6f191be45704c38b9f019278765c)
with its checked-in `lean-toolchain`, Lake manifest and mathlib package
cache. Toolchain: Lean 4.33.0-rc1 (62eed1db4d67), Lake 5.0.0-src+62eed1d,
mathlib eba3d887fc52c98627f4b81507c0efc3096e91b9. An example setup with
Git, elan, Bash and GNU coreutils:

```sh
git clone https://github.com/apgoucher/z2_eq_bm4.git /path/to/z2_eq_bm4
git -C /path/to/z2_eq_bm4 checkout --detach 9bd7bb00bf9f6f191be45704c38b9f019278765c
(cd /path/to/z2_eq_bm4 && lake exe cache get)
bash ../lean-9x10/check.sh /path/to/z2_eq_bm4 95
```

Run the last line from this directory. Set `LEAN_RC1` for an explicit
Lean executable. The verifier checks source digests, starts in a fresh
output directory, uses external package artifacts only from that
checkout's `.lake/packages`, and rebuilds the 23 upstream BM4 modules
and 156 local modules from source. No prior machine or BM4 objects are
used. It uses `--trust=0 -DwarningAsError=true`; three weak tactic-style
linter options are disabled only on the units in `legacy-style.order`.
The final theorems report only `propext`, `Classical.choice`, and
`Quot.sound`. The Wire module serializes the actual Lean table, and the verifier
checks the resulting raw bytes against the expected digest.

The order file is an explicit import closure: 123 common local units,
29 direct-stock units and four chart/transport units. External BM4 and mathlib
source is not vendored. The shared matrix bridge is the stated
well-order slice, not an assertion that this build checks the entire
external ordinal comparison or every ancillary development.

For an optional independent finite replay, set `CHECK_NATIVE=1` when
running `check.sh` with Racket available. This extra check executes the
two tables serialized from Lean, not a separate model. In 5,317,668
physical steps it exercises all 95 paid rows and all 196 logical rows,
including both startups. Physical marks at ticks 66 and 1334 correspond
to logical marks at ticks 85 and 1353. Deleting the extra instruction
leaves a hole at tick 31; marking it introduces an early beep without
changing the junction. Deleting the tag at +2 removes the first beep;
suppressing PRE alone preserves motion but changes the event word. A
paired execution erasing just the five dormant cells at the junction
agrees on every subsequent head and action in this test. None of these
finite comparisons replaces the proof.
