# Blank-start recurrence for the 83-arm nine-symbol table

The running core is a paired-ray implementation of the fixed-copy-one
graph clock and its direct-stock logical table. The source iteration
preserves the canonical graph encoding and is silent until its first
width-two fence. Near-seed termination makes each such fence finite.
The finite, paid fence block marks one transition and installs the
next height. Inducting on the number of requested marks gives recurrence
and defined execution of the logical table, included as
`logical-reference.raw`.

The physical run starts in state 0 with no tape prewritten. Its three
startup-only arms are (0,0) → (6,R,8), (8,6) → (6,L,0), and
(6,6) → (6,R,3). They execute respectively at ticks {0,3}, {2,4,10},
and {6}. These slots are not available to the running core. The checked
predicate `exactNursery` proves that these are their only occurrences.

At physical tick 17 the run is silent so far, with state 7, head at 1,
and tape `4473` in cells −1 through 2. At logical tick 83 it is likewise
silent so far, with state 111, head at 1, and tape `7719` in the same
cells. Both tapes are blank elsewhere. This is a relational alignment,
not equality of the symbol numbers; it needs no translation or padding.

The paired-ray invariant checks the paid action and emitted event of
each admitted head pair and role. Moving transfers the next pair from
one ray to the head and prepends the written pair to the other.
Reversals exchange the rays' roles. A suffix guard tracks the required
neighbors of a divider. The checked seam establishes the invariant
and the checked closure preserves it for each paid logical step.
Thus physical tick `17+n` and logical tick `83+n` agree in head position
and emitted event sequence. The recurrence of the logical table gives
infinitely many PRE0 events on the physical blank run.

Lean names these conclusions `Z2NineInk83Final.aligned` and
`Z2NineInk83Final.recurrenceAndPaid`. Select profile 83 in the
[shared build](../lean-9x10/README.md). This is a recurrence proof,
not a claim of a Z₂ nonprovability theorem or of optimality.
