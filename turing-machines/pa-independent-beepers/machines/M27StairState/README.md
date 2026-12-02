# Stair26's 27-state designated-state companion

**Mira Cult**

This binary, single-tape machine starts on a blank tape in **state 19** with
its head at cell 0. A beep is an **entry into state 26**, the only marked
state. Lean proves infinitely many such entries and that first-order Peano
arithmetic neither proves nor refutes their infinitude.

[Exact table](machine.tm) · [Stair26 written proof](../M26/PROOF.md) · [Build instructions](../../README.md#verify-the-proof)

## Transition atlas

[![Exact 27-state table, start state 19 and designated beep state 26](../../../atlas/pa26-state27.svg)](../../../atlas/pa26-state27.svg)

## Construction

Use Stair26 in its original numbering. Copy the two arms of state 2 into
state 26. In state 11, the read-0 arm writes 1 and moves left as before, but
now enters 26 instead of 2. Leave every other arm unchanged. This is the
companion of [Stair26](../M26/README.md); the public 26-state table swaps
labels 0 and 19 relative to the original numbering.

Erasing the distinction between states 26 and 2 recovers the original
configuration at every time, including the tape and head. State 26 is entered
precisely by the redirected arm, so the original transition event at index
`t` becomes a visit to state 26 in configuration `t + 1`. In particular,
the first two such configurations are 12 and 16.

## What Lean proves

- [`parse_machine` and `project_run`](../../lean/BeeperPA/Machine27StairState.lean)
  bind the literal table and identify its projected run with the original
  Stair26 run. The same file proves equality of the event counts at every cutoff.
- [`beepAt_iff_publicMarked`](../../lean/BeeperPA/Stair26/StateCompanion.lean#L22)
  checks the event relation against the **published** entry-0 Stair26 table.
- [`m27_state_infinite_beeping`](../../lean/BeeperPA/Stair26/StateCompanion.lean#L27)
  proves true infinite state beeping. [`m27_state_pa_unprovability_and_independence`](../../lean/BeeperPA/Stair26/StateCompanion.lean#L85)
  proves non-derivability in both directions for the companion's first-order
  PA sentences: an entry after every cutoff, not eventually silent, and an
  unbounded entry count.

The ordinal argument uses the unchanged quiet and renewal times from Stair26.
This is a designated-state recurrence assertion, not an independence result
about ordinary halting.
