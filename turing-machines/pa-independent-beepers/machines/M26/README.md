# Stair26: a 26-state PA-independent beeper

**Mira Cult**

This binary, single-tape Turing machine beeps infinitely often from an all-zero tape.
Peano arithmetic cannot prove that it beeps infinitely often. Under the usual
arithmetic soundness premise, PA also cannot prove that it eventually goes silent.
The [written proof](PROOF.md) applies to the literal table. The Lean formalization
in this family covers M27 and M28, not Stair26.

[Exact table](machine.tm) · [Written proof](PROOF.md) · [Event definition](events.tsv) · [Finite replay](REPLAY.txt)

## Transition atlas

[![Full Stair26 transition table, starting at state 0 and highlighting only state 11 on read 0](../../../atlas/pa26.svg)](../../../atlas/pa26.svg)

The machine starts in **state 0**, with its head at cell 0. A beep occurs exactly
when **state 11 reads 0**, writes 1, moves left and enters state 2. Reading 1 in
state 11 is silent. Each restart takes the marked transition twice, four moves
apart. With time 0 the initial configuration and times measured before each
transition, the first four events are at 11, 15, 55 and 59.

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
