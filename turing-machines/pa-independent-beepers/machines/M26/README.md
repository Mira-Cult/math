# Stair26: a 26-state PA-independent beeper

**Mira Cult**

This binary, single-tape Turing machine beeps infinitely often from an all-zero tape.
Peano arithmetic (PA) can neither prove nor refute that it beeps infinitely often.
Both statements are formalized in Lean for the literal public table.

[Exact table](machine.tm) · [Written proof](PROOF.md) · [Lean source](../../lean/BeeperPA/Stair26/PublicTable.lean) · [Event definition](events.tsv) · [Finite replay](REPLAY.txt)

## Transition atlas

[![Full Stair26 transition table, starting at state 0 and highlighting only state 11 on read 0](../../../atlas/pa26.svg)](../../../atlas/pa26.svg)

The machine starts in **state 0**, with its head at cell 0. A beep occurs exactly
when **state 11 reads 0**, writes 1, moves left and enters state 2. Reading 1 in
state 11 is silent. Each restart takes the marked transition twice, four moves
apart. With time 0 the initial configuration and times measured before each
transition, the first four events are at 11, 15, 55 and 59.

## What Lean proves

- [`never_stops_beeping`](../../lean/BeeperPA/Stair26/PublicTable.lean#L162):
  for every time cutoff, the actual blank-tape run fires the marked transition
  at a later time.
- [`pa_independence`](../../lean/BeeperPA/Stair26/PublicTable.lean#L170):
  for the first-order arithmetic sentence expressing infinitely many beeps
  on this table, PA derives neither the sentence nor its negation.

The first theorem is about the run in the standard natural numbers. The second
is about what the formal proof system PA can derive. Lean checks both, with no
extra axioms beyond its standard foundations. The original simulation numbers
its entry state 19; [the public-table proof](../../lean/BeeperPA/Stair26/PublicTable.lean)
checks the swap of state labels 0 and 19 at every step and proves the two
results for the entry-0 table itself. The marked arm stays (11, read 0).

To reproduce the checks with Lean 4.33.1, run `cd lean && sh build.sh` from the
[beeper family directory](../../README.md#verify-the-proof). This also checks
the public machine and event files byte for byte against the Lean literals.

## Why the machine keeps beeping

Each battle decreases a worm ordinal below ε₀ until the tape represents an
all-zero worm. The restart uses the real remaining tape stock to produce a
staircase of increasing height. The copy scan restores a temporarily cleared
tag, so the machine does not need a separate restoration state. The proof
shows that the actual event times eventually exceed every PA-provably total
function of the event index. A PA proof of infinite beeping would instead make
the search for the *n*th event PA-provably total.

This is a marked-transition result, not an ordinary halting or designated-state
result, and it is not a minimality claim. [Family overview](../../README.md) ·
[Attribution](../../ATTRIBUTION.md)
