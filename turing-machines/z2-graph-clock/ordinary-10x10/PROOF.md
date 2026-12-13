# One paid entry into the 80-arm hot program

The 10-state chart uses the same [fixed-copy-one graph clock and
direct-stock logical proof](../lean-9x10/README.md) as the 9-state chart,
but a different state assignment and paired tape encoding. It trades
one more state for one fewer defined arm. The starting control is real:
it pays the single silent transition (0,0) → (3,R,8). No tape is prepared
outside the run, and the start state is never reentered.

## Source proof

The source clock fixes two protected root columns, and uses the exact
one-copy growth rule until the first width-two fence. Source near-seed
termination supplies that finite fence. Logical growth keeps the
canonical graph encoding and is silent; the paid fence block emits one
mark and installs the next height. The logical stock block distinguishes
burn and refund by their controls, so it can erase the final reservation
directly rather than scan back and forth. The finite macro proofs compose
by decreasing source steps remaining to the fence, then induction over
the number of requested marks. Logical execution is defined throughout.

## Paid startup and refinement

At physical tick 146, the run has emitted no marks, is in state 2 with
head 2, and has exactly `3312` in cells 0 through 3. At logical tick 83
the silent logical run is in state 111 with head 1 and `7719` in cells
−1 through 2. Everywhere else both tapes are blank. A one-cell translation
aligns the heads. The paired grammar relates the symbols on both infinite
rays; the written strings need not be equal.

For a paid logical step, the finite closure check takes the current paired
read and role, checks the corresponding physical action and mark, and
supplies a successor role. Moving consumes the first edge of one ray and
prepends the written pair to the other. When the head reverses, the roles
of the two rays switch. This preserves the whole tape relation, not just
the portion covered by the finite regression. The suffix guard ensures
that every divider on the designated ray is followed by its required X
and keeps an unrelated LAST out. No check assumes a paid action after
an undefined read.

The exact Lean proof `Z2Entry81Final.aligned` matches logical `83+n`
and physical `146+n`: heads differ by one and the emitted words are
identical. The recurrence of the direct-stock logical clock then gives
arbitrarily many physical marks on the same blank run. The induction
also proves `recurrenceAndPaid`, and `exactNursery` proves control 0
occurs only at step zero. The separate Z₂ nonprovability claim would
need an object-theory transfer; it is not asserted here.
