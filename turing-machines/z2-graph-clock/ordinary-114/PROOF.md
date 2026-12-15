# Written proof of the 114-arm refinement

## Statement and input

Let O be the exact [116-arm reference](reference116.raw), N the
[114-arm target](trial114.raw), and M the [unprojected reference](reference-unprojected.raw).
The initial configuration is (q42,0,all-zero). A **paid** step is a
lookup that has a literal defined transition; missing rows are not
halting instructions. The output word of a block is the concatenation
of its marked-transition events in chronological order.

The all-time inputs for O are these three checked statements, not
conclusions drawn from the finite replay:

1. Every blank-run step of O is paid and PRE0 recurs
   (Lean: `Seven116Simple24.recurrenceAndPaid`).
2. At every visit of O to q57 reading 4, the cell immediately to its
   right is ink 2. At every visit to q58 reading 14, the cell immediately
   to its left is ink 4 (the two caller invariants reexported as
   `Seven115.rightEveryTick` and `Seven115.stockEveryTick`).
3. The paid M trajectory projects tick for tick to O by changing state
   59 to 2 and changing no other state, tape cell, head position or event
   (`Seven116Simple24.runs`, using the paid unprojected trajectory).

These are proof inputs from the preceding exact-machine developments.
The partial substitution proof below does not require arbitrary
prepared runs to satisfy the caller invariants. The finite table
checker independently verifies the projection wherever M is paid.

## Removed lookup is internal, never a source boundary

Partition the actual O run into blocks: take two steps from a q57/4
or q58/14 configuration, one step otherwise. Write (s_k) for the
number of O steps at the start of block (k), with (s_0=0).

The deleted q2/4 lookup can occur on the O run. It cannot occur at
(s_k). To see this, consider the M configuration projecting to a
q2/4 configuration of O. M is paid and has no q2/4 arm, so the
unprojected state must be 59. The sole incoming row to M's q59 is
q58/14, from the literal table. Consequently an O q2/4 visit occurs
only one step after a stock q58/14 visit. The initial state is not
q2. At a subsequent boundary a preceding one-step block cannot end
on q2/4, since its start was not stock. A preceding two-step block
cannot end there either: its intermediate state is q25 (refund) or
q2 (stock), not q58. The q2/4 lookup thus belongs inside the stock
block, never at the start of a block. This is the distinction that
makes the deletion sound.

## Exact local replacements

Apply the state map (p(23)=58), (p(q)=q) otherwise. At a boundary
relate configurations by applying (p) to the control only. Across
any ordinary one-step block, the projected O row is the literal N row.
This can be checked directly for every other defined key in O. Both
machines write the same ink, move in the same direction, and have the
same event word; their resulting configurations are again related.

There are two exceptions. In the following, (h) is the original head;
all the listed steps are silent.

| O block entry | O path | N path | Common exit |
| --- | --- | --- | --- |
| q57 at (h), reading 4 | Preserve 4, right to q25 at (h+1); preserve 2, right | Preserve 4, right to q6 at (h+1); preserve 2, right to q25 | q25 at (h+2), original tape |
| q58 at (h), reading 14 | Preserve 14, left to q2 at (h-1); preserve 4, left to q43 | Write 32 at (h), left to q57; preserve 4, right to q6; restore 14 at (h), left to q6; preserve 4, left to q43 | q43 at (h-2), original tape |

In the refund row, ink 2 at (h+1) is guaranteed by the right caller
invariant. In the stock row, ink 4 at (h-1) is guaranteed by the left
caller invariant. The only temporary change is the stock scratch 32;
the third step rewrites the original 14 before the exit. Thus both
blocks preserve the **whole** tape, not only the two cells shown.
Every intermediate N step is a listed defined row. A state merge
without these two block cases would not justify the rewrite.

## Induction and observer

Let (t_0=0); increase (t_k) by 4 at stock, 2 at refund, and 1
otherwise. Initial configurations are related. Inductively, the
local block calculation proves that N at time (t_k) is the
projected configuration of O at (s_k), and their output words up
to those boundaries agree. The boundary exclusion just proved
ensures that this induction never calls the removed row. The
increments are positive, so both boundary sequences are unbounded;
every target tick lies in one of its paid blocks and every source
mark lies in one of the matching blocks. It follows that every
target step is paid and N emits infinitely many PRE0 events, with
the same ordered marked word, not necessarily the same tick times.

The intermediate [115 table](parent115.raw) uses a dedicated probe
state q60 after the refund pivot. The final table borrows the existing
q6 refund state instead. Its two resulting arms replace the probe
rows and the now-internal q2/4 restore. The 115 and 114 variants use
the same block lengths; the 116 reference has the shorter stock
block. The Racket emitter replays both exact construction steps.

This written argument explains the checked Lean execution result
(`Seven114.fenceMatched`, `allPaidFrom`, `recurrenceAndPaid`,
and `markedAtSharedClock`). Identifying the exact graph stages and
connecting Z₂ proofs to the clock bound are separate from this
machine simulation. Neither the local table calculation nor the
finite blank replay by itself proves a Z₂ independence theorem.
