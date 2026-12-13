# Blank-start recurrence for the nine-symbol chart

The machine uses the same fixed-copy-one graph clock and direct-stock
logical table as the 81-arm chart. The source iteration preserves the
canonical graph encoding and is silent up to its first width-two fence.
Near-seed termination makes this fence finite. Its finite paid block
emits a mark and installs the next height. Inducting on the number of
requested marks gives recurrence and defined execution of the logical
table. The reference is included as `logical-reference.raw`.

The physical table is not initialized off tape. From state 0 on blank
tape, its first 157 transitions are silent. The exact configuration at
tick 157 is state 3, head at 1, tape `8822` at cells −1 through 2 and
blank elsewhere. At logical tick 83 the configuration is state 111, head
at 1, tape `7719` in the same cells and blank elsewhere. No head
translation or ignored tape padding is needed. The two tapes are related
by a position-sensitive symbol relation, not by equality of ink numbers.

The paired-ray invariant checks the action and emitted event at the
current head for each reachable pair of logical and physical roles and
symbols. Moving takes the next pair from one ray and adds the written pair
to the other; reversals swap the roles of the rays. A suffix condition
tracks required divider neighbors. The checked startup trace establishes
this invariant, and the checked successor rules preserve it on each paid
step. Thus physical step `157+n` and logical step `83+n` agree on head
position and the emitted event word. The logical recurrence gives
infinitely many PRE0 events on the actual blank-start physical run.

Lean checks these statements as `Z2NineInk90Final.aligned` and
`Z2NineInk90Final.recurrenceAndPaid`. Compile the 90 profile in the
[shared Lean package](../lean-9x10/README.md). The finite native replay
is a regression, not the unbounded proof. No Z₂ nonprovability theorem
is asserted here.
