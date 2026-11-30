# Small binary beepers whose infinite beeping is independent of PA

**Mira Cult**

**[Stair26](machines/M26/README.md)** is a 26-state binary machine that beeps
infinitely often from blank tape, but PA cannot prove it. It starts in state 0
and marks exactly one transition, taken twice per restart.
[Table](machines/M26/machine.tm) · [Written proof](machines/M26/PROOF.md) · [Lean theorem guide](machines/M26/README.md#what-lean-proves) · [Full atlas](../atlas/pa26.svg)

Lean 4.33.1 verifies the infinite beeping and PA independence of all three
blank-tape machines.

| Machine | Working states | Initial state | What counts as a beep | Evidence |
| --- | ---: | ---: | --- | --- |
| [Stair26](machines/M26/README.md) | 26 | 0 | State 11 reads 0: write 1, move left, enter state 2. | [Lean](lean/BeeperPA/Stair26/PublicTable.lean) and [written proof](machines/M26/PROOF.md) |
| [M27](machines/M27/README.md) | 27 | 13 | State 16 reads 0: write 1, move left, enter state 10. | Lean |
| [M28](machines/M28/README.md) | 28 | 13 | Enter state 27, regardless of the scanned symbol. | Lean |

Stair26 and M27 mark **transitions**. M28 is the separate **designated-state**
witness; counting exits instead of entrances gives the same infinitude assertion
because it never halts and does not start in state 27. These are results about
eventual silence, not ordinary halting. No minimal state count is claimed.

## Transition atlases

[![Stair26: start at 0; state 11 reading 0 is the only marked arm](../atlas/pa26-preview.svg)](../atlas/pa26.svg)

[![M27: state 16 read 0 alone beeps](../atlas/pa27-preview.svg)](../atlas/pa27.svg)

[![M28: state 27 is the only highlighted state](../atlas/pa28-preview.svg)](../atlas/pa28.svg)

## Precise statement

Let the configuration at time `t` be the one after exactly `t` moves, so time
zero is the blank initial configuration with head at cell 0. Let `E26(t)` say
that this configuration has state 11 and reads 0 at the head. Let `E27(t)` say
that this configuration has state 16 and reads 0 at the head. Let `E28(t)` say
that the configuration at time `t+1` has state 27. Thus all three predicates refer
to the event on move `t+1`.

For each event predicate `E`, let `Inf(E)` be the closed first-order arithmetic
sentence `∀ N ∃ t (N ≤ t ∧ E(t))`, using the checked Gödel β encoding of the
finite blank-tape trace to express `E(t)`. The theorem is:

1. `Inf(E)` is true in the standard natural numbers.
2. `PA ⊬ Inf(E)` and `PA ⊬ ¬Inf(E)`.

For M27 and M28 the Lean development also proves independence for the formulation “not
eventually silent” and for the formulation “the event count is unbounded.”
Truth is tied to the actual event stream, not just to properties of the
arithmetic encoding. As a small convention check, M27's first two beeps occur
on moves 14 and 107; at time 413 it is in state 16 reading 1 and does not beep
on the next move. M28's first three beeps are on moves 14, 15 and 16.

## Construction and proof guide

For Stair26’s distinct staircase restart, see [its written proof](machines/M26/PROOF.md).
M27 and M28 implement a version of the Beklemishev–Kapila worm process, not
proof enumeration. There are two scales: a **dispatch** is one update of a finite
list of natural numbers, while a **battle** is the succession of dispatches
from a positive seed until the list becomes all zero. Inside a battle the
observer is silent. An all-zero dispatch emits a beep and constructs the next
seed. M28 can enter the beep state more than once during this restart.

**Dispatch arithmetic.** A mature dispatch stores a worm as a finite list on
the binary tape. For a list with positive part ending in a nonzero letter,
write it as `Y ++ 0^z` by removing the maximal suffix of zeros. If `c` is the
last letter of `Y`, lower that letter by one to get `Y⁻`. The donor block
`B(Y)` is the suffix of `Y⁻` strictly after the rightmost earlier letter of
`Y` less than `c`; if there is no such letter, use all of `Y⁻`. To form
`C_n(Y)`, append to `Y⁻` a prefix of the infinite repetition of `B(Y)`.
Start with remaining index `b = n`. For each next offered donor letter `a`,
append `b` and stop if `b ≤ a`; otherwise append `a`, subtract `a+1`
from `b`, and continue cycling. The appended part has total cost `n+1`
when a letter `a` costs `a+1`. The positive dispatch replaces the worm by
`C_(z+1)(Y) ++ 0^(r+1)`, where `r` is the sum of the letters in the donor.
A mature all-zero worm of length `z` instead restarts at
`[z+1] ++ 0^(z+3)`. See [the process definitions](lean/BeeperPA/Worm/Process.lean).

**The literal implementation.** Both tables use packed state 14 at settled
dispatches. The physical proof follows the tape through comparison, borrowing,
copying and settlement; the shared positive phase checks that no event occurs
between consecutive positive dispatches. M27 uses one extra real separator in
its settled layout. Marking the restart arm itself lets it remove the dedicated
observer row: that arm re-enters existing control instead, and the restart
proof accounts for the resulting shift of the pair boundary. The cold-start
proof for M27 reaches the mature worm `[4] ++ 0^6` after 374 moves. The M28
proof starts from its actual four-move blank-tape bootstrap. Neither machine
requires a prepared input. These facts are proved in the
[M27 simulation](lean/BeeperPA/Machine27Marked.lean),
[M28 simulation](lean/BeeperPA/Machine28State.lean) and
[shared tape lemmas](lean/BeeperPA/Machine28_27/PosCycle.lean).

**Why there are infinitely many events.** Within a battle the worm ordinal
strictly decreases below ε₀. External well-foundedness gives a terminal
all-zero dispatch for each battle; the restart produces a positive seed again.
The verified simulation transfers this to the actual runs and places an event
in each restart. There is no infinite descending ordinal sequence within a
single battle, even though the lengths of successive battles grow very fast.

**Why PA cannot prove it.** The arithmetic trace formulas and the formalized
ordinal analysis have separate jobs. Trace exactness identifies the PA formula
for each finite event with the actual move. Witness bounding says that a PA
derivation of the infinite-beeping sentence would supply some ordinal
`α < ε₀`: for every positive `N`, there would be an event at a time between
`N` and `F_α(N)`, where `F_α` is the corresponding fast-growing function.
The worm growth proof and physical time bounds give, for each such `α`, a
silent battle interval `[N,T)` with `N ≥ 1` and `F_α(N) < T`. The machine
therefore has no event in the whole interval required by the hypothetical
derivation. The physical lower bound uses the number of written ones at a
terminal dispatch: one machine move can increase that count by at most one.
The argument also controls elapsed time before the silent interval; growth in
the abstract dispatch count alone would not suffice. Finally, the Lean proof
of PA soundness excludes a derivation of the false negation. See the
[marked-event arithmetic trace](lean/BeeperPA/MarkedPA.lean) and the
[PA witness-bounding theorem](lean/BeeperPA/PAOrdinalAnalysis.lean).

## Verify the proof

| Machine | Lean proves the actual run beeps forever | Lean proves PA cannot prove it (or its negation) |
| --- | --- | --- |
| Stair26 | [`never_stops_beeping`](lean/BeeperPA/Stair26/PublicTable.lean#L162) | [`pa_independence`](lean/BeeperPA/Stair26/PublicTable.lean#L170) |
| M27 | [`m27_never_stops_beeping`](lean/BeeperPA/NeverStopsBeeping.lean#L15) | [`m27_true_closed_pa_independent`](lean/BeeperPA/Main.lean#L288) |
| M28 | [`m28_never_stops_beeping`](lean/BeeperPA/NeverStopsBeeping.lean#L23) | [`m28_true_closed_pa_independent`](lean/BeeperPA/Main.lean#L298) |

The entry points also print their axiom dependencies.
Only Lean’s standard `propext`, `Classical.choice` and `Quot.sound` are needed. The package contains the ordinal and witness-bounding
proofs; it does not ask the reader to assume a simulation theorem or an
ordinal-bounding postulate. The in-repository [tmlib](../../lean/tmlib)
supplies the shared observer interface via a local Lake dependency. Clone
this repository rather than downloading just this directory.

From this directory, with Lean 4.33.1 on the path:

```sh
cd lean
sh build.sh
```

This builds the proofs and checks the exact table and event bytes against the
published files. Plain `lake build` checks the Lean theorems but does not
compare those external files. See [artifact identity](PROVENANCE.md) and
[attribution and references](ATTRIBUTION.md).
