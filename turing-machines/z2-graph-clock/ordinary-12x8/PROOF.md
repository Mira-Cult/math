# Blank-start recurrence for the eight-symbol table

The same fixed-copy-one graph clock underlies the compact ordinary tape
charts. The source graph rules preserve the canonical encoding and
use near-seed termination to reach a first width-two fence. The finite
paid fence block emits one mark and installs the next height. The
induction on the requested number of marks supplies recurrence and
defined execution for the direct-stock logical reference.

The physical run starts from blank. Its one startup-only transition is
state 4 reading 2, writing 2, moving right and entering state 2. It
occurs exactly at tick 10; Lean checks `exactNursery`. At tick 81 the
physical run is still silent and is in state 4 with head 1 and
`737737` in cells −3 through 2. At logical tick 83 the reference is
also still silent, in state 111 with head 1 and `7719` in cells −1
through 2. Both tapes are blank elsewhere. There is no translation:
the two rays encode corresponding ink pairs, not equal ink numbers.

The paired-ray invariant matches actions, roles and marks on paid
logical steps. A move consumes one paired cell from the arrival ray and
prepends the written pair to the departure ray; a turn switches their
roles. A suffix guard records that ink 1 on its guarded ray is followed
by the appropriate ink 4. The seam establishes the invariant; the
checked closure propagates it. The physical cells −3 and −2 are
paired with blank logical cells and preserve their contents, 7 and 3.
The physical head is always strictly to their right after the seam.
Thus the two leftover cells are never read or written again, rather
than erased for free by the refinement argument.

In `Z2EightInk92Final`, `aligned` matches physical tick `81+n` with
logical tick `83+n` and preserves the head and the full emitted word.
`dormantCells` and `rightOfPadding` check the exterior claim for every
suffix position. `recurrenceAndPaid` applies the logical recurrence to
the exact physical blank run. Select profile 92 in the
[shared Lean build](../lean-9x10/README.md). The finite replay exercises
all 92 physical instructions, but is not the recurrence proof. None
of these theorems asserts Z₂ nonprovability or machine minimality.
