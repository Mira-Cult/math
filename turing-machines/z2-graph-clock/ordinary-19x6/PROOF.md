# The 108-arm 19-state, 6-symbol beeper: blank-start theorem

The chart uses a single two-way infinite tape initially filled with 0,
starts in state 0 at position 0, and moves left or right at every paid step.
A transition with PRE0 emits the number zero **before** moving; an absent
transition is undefined. In particular, an absent transition is neither a
silent self-loop nor a paid halt.

**Theorem.** From blank, the chart always has a defined moving transition,
and for every natural number k it emits a (k+1)-st event, whose value is zero.

| Paid arms | Sole marked transition (read → write, move, next) | Exact Lean endpoint | Extra startup arms |
| ---: | --- | --- | --- |
| 108 | (18,1) → 1 R 12 | [Z2CreditSix108Final.recurrenceAndPaid](../lean-9x10/src/Z2CreditSix108Final.lean) | 3 |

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

**3. Why the 108-arm chart can skip a round trip.** Here state numbers are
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

**4. Why six inks suffice.** Pair the two tapes at equal coordinates.
An oriented role records a logical control, a physical control and two
grammar types. The front ray includes the current head; the back ray
starts one cell behind. Grammar edges are triples (logical letter,
physical ink, tail type). An accepted ray must admit an infinite path:
every letter at every offset is certified, not merely a finite window.

Credit uses logical control 16, which cannot cross a 6 or 12 on a paid
step. Giving its return the *general* body grammar would reintroduce
letters the credit traversal could not have copied. Instead, types
30, 31 and 32 are credit-only copies of B, H and J (10, 11 and 9).
They exclude 6 and 12 and point recursively to one another when the
ordinary types would refer to B, H or J. The credit strip also drops 6
in type 21. The finite transition check, not a bare claim about
control 16, validates these restrictions on every enabled case.
The refinement is used only at roles 42, 43, 46 and 47 (zero-based).

At the turn of role 46, logical 3 reading 8 and physical 1 reading
2 turn right into role 20. This exposes type 30 where type 10 is
required. The literal edge sets need not be subsets: their tails
use different labels. Define P to send 30, 31, 32 to 10, 11, 9
respectively and to fix every other type. [creditLaw](../lean-9x10/src/Z2CreditSix108Bridge.lean)
checks every grammar edge: an edge (x,y,t) out of i gives the edge
(x,y,P(t)) out of P(i). Thus if s witnesses an infinite accepted ray,
the sequence P(s(n)) witnesses the **same paired ray** with its credit
annotation erased. [erase](../lean-9x10/src/Z2RibbonProjection.lean) proves this
for arbitrary rays; no physical check of a neighboring cell or unbounded
search is added.

The [closure theorem](../lean-9x10/src/Z2CreditSix108Bridge.lean) matches all 270
paid logical cases of the 66 roles to moving physical instructions,
with the same direction and event. A forward motion exposes the tail
of the front ray; a turn exposes the back ray. The overwritten cell is
pushed onto the new back ray with both exact written letters.
[projectedForward](../lean-9x10/src/Z2RibbonProjection.lean) proves preservation of
the infinite invariant, equality of events and exclusion of all
startup-only keys. A missing logical instruction is not predicted;
the separate logical definedness theorem supplies its existence at
every reachable step. The chart has 105 continuing arms on 19 states
plus the three initializer arms below. Each continuing key has at
least one checked logical owner. This is not a global minimization result.

**5. Exact blank initialization.** All nonzero initial tape assumptions
are eliminated. The physical machine starts at q0 and position 0 on
all zeros. It uses exactly these extra silent instructions:

| Exact use ticks | Read key | Write, move, next |
| ---: | --- | --- |
| 0, 3 | (0,0) | 1 R 11 |
| 2 | (11,1) | 2 L 0 |
| 4 | (11,2) | 3 R 5 |

They cost no fresh state and three arms. Slots (0,5), (11,5), (13,2), (13,3), (13,5), (17,3)
are genuinely absent. The other 71 startup moves already use continuing
keys. [exactNursery](../lean-9x10/src/Z2CreditSix108Final.lean) proves the listed
ticks are the only uses, even in the unbounded future.

The silent logical prefix ends at tick 83 in state 111. The physical one
ends at tick 75 in q13. Both heads are at cell 1; both tapes are blank
outside the displayed interval, with no dormant cells or translation:

| Position | −1 | 0 | 1 | 2 |
| --- | ---: | ---: | ---: | ---: |
| Logical | 7 | 7 | 1 | 9 |
| Physical | 1 | 1 | 0 | 4 |

The zero at cell 1 encodes logical 1 in its role. The front ray looks
left from cell 1 with type 0. The other ray has type 2, consumes the
pair (9,4) and continues forever as type 1 with blank pairs. This is
the [seam](../lean-9x10/src/Z2CreditSix108Final.lean).

**6. All later outputs.** Induction gives [shared and aligned](../lean-9x10/src/Z2CreditSix108Final.lean):
at ticks 83+n and 75+n the heads coincide and the entire event words
are equal. All logical events follow the silent prefix and so have
physical counterparts. The eight-tick saving is a one-time offset, not
a repeated speedup per event. Arbitrarily long physical prefixes end
in a live state, so no earlier missing instruction or halt is possible.
This proves the claimed recurrence and definedness from blank.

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
bash ../lean-9x10/check.sh /path/to/z2_eq_bm4 108
```

Run the last line from this directory. Set `LEAN_RC1` for an explicit
Lean executable. The verifier checks source digests, starts in a fresh
output directory, uses external package artifacts only from that
checkout's `.lake/packages`, and rebuilds the 23 upstream BM4 modules
and 157 local modules from source. No prior machine or BM4 objects are
used. It uses `--trust=0 -DwarningAsError=true`; three weak tactic-style
linter options are disabled only on the units in `legacy-style.order`.
The final theorems report only `propext`, `Classical.choice`, and
`Quot.sound`. The Wire module serializes the actual Lean table, and the verifier
checks the resulting raw bytes against the expected digest.

The order file is an explicit import closure: 123 common local units,
29 direct-stock units and five chart/transport units. External BM4 and mathlib
source is not vendored. The shared matrix bridge is the stated
well-order slice, not an assertion that this build checks the entire
external ordinal comparison or every ancillary development.

For an optional independent finite replay, set `CHECK_NATIVE=1` when
running `check.sh` with Racket available. This extra check executes the
two tables serialized from Lean, not a separate model. In 5,317,668
physical steps it exercises all 108 paid rows and all 196 logical rows,
including both startups. Physical marks at ticks 77 and 1345 correspond
to logical marks at ticks 85 and 1353. Deleting each extra instruction
separately produces a hole at its first listed tick. Marking all three instead
produces early output without changing the seam. Deleting the tag at
cell −1 removes the first mark. Suppressing PRE alone preserves the
motion but changes the event word. None of these finite observations
substitutes for the proof.
