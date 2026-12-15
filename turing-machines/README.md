# Turing machines

A machine package includes its writeup, exact transition table, proof material,
provenance, attribution, and verification instructions. Related machines are
grouped into families.


[Browse the transition atlas gallery](atlas/README.md) for every featured machine
and its distinct proof companions. Each full SVG is zoomable and shows both
read choices for all states.

[Machine catalogue v1](catalogue-v1/README.md) indexes published weight classes and adds exact Laver and Z₂-design charts, with their evidence limits.

## Ordinary halting and consistency

These machines start on a blank binary tape. Their claims concern **ordinary
halting**, not a beep or a condition on an infinite output stream.

| Machine | Halting claim | Verification |
| --- | --- | --- |
| **ZFC254** (254 working states) | Halts if and only if the specified formalization of ZFC derives a contradiction. | Mira-Cult's [exact transition table](https://github.com/jeff87654/busy-beaver/blob/c132d7eae8158cd3a9850ea3eb7251158c3dd821/ZF/m254/machine/zfc_254.tm), verified end to end by Jeff in [Coq](https://github.com/jeff87654/busy-beaver/blob/c132d7eae8158cd3a9850ea3eb7251158c3dd821/ZF/m254/coq/e2e/E2E254.v). The source also states a separate equivalence for the library's closed-schema ZF. See the [proof guide](https://github.com/jeff87654/busy-beaver/blob/c132d7eae8158cd3a9850ea3eb7251158c3dd821/ZF/m254/README.md) for the exact axiom sets and verification instructions. |
| **PA238** (238 working states) | Halts if and only if ordinary classical PA has a finite refutation. | [Exact transition table](https://github.com/jeff87654/busy-beaver/blob/830ef24141c48b7e779e4d8a024440ea6e36c26f/PA/m238/machine/pa_238.tm) and [end-to-end Coq theorem `pa238_iff_ordinary_proved`](https://github.com/jeff87654/busy-beaver/blob/830ef24141c48b7e779e4d8a024440ea6e36c26f/PA/m238/coq/e2e/Targets238.v). The [proof guide](https://github.com/jeff87654/busy-beaver/blob/830ef24141c48b7e779e4d8a024440ea6e36c26f/PA/m238/README.md) specifies the PA axioms and reproduction checks. This is distinct from the [236-state PA soundness machine](pa-soundness-236/README.md), which uses ω-acceptance. |

## Unary halting and PA consistency

The [original Stair unary halter](pa-independent-beepers/stair-unary-halter/README.md) has six states,
six symbols, and 30 defined transitions. Lean proves that it halts on every
unary input, including empty, and verifies a PA derivation of “unary totality
implies Con(PA).” This is a different claim from blank-tape nonhalting or
infinite beeping.

## PA-independent beeping

[Stair26](pa-independent-beepers/machines/M26/README.md) marks one transition
in 26 states. Its [27-state companion](pa-independent-beepers/machines/M27StairState/README.md)
instead marks state 26 and beeps at the same times. Both start from blank tape,
and Lean proves that first-order PA neither proves nor refutes their infinite
beeping. See the [proof and exact tables](pa-independent-beepers/README.md).

## Beeping beyond full second-order arithmetic

The [Z₂ graph-clock beepers](z2-graph-clock/README.md) run the same deterministic BM4 near-seed clock in **93 arms / 18 states / 13 symbols** and **94 arms / 18 states / 12 symbols**. Their written proofs separate exact physical recurrence, Z₂ nonprovability, and a full Z₃ upper bound. Selected lemmas are Lean-checked, not the full table theorem.


The [82-arm beeper](z2-graph-clock/ordinary-9x10/README.md) uses **nine states and ten symbols**, with Lean-checked blank-start recurrence.

The [92-arm 12×8 variant](z2-graph-clock/ordinary-12x8/README.md) uses eight tape symbols. Lean verifies its exact blank-start recurrence and that it never revisits the two leftover startup cells.

The [83-arm 10×9 variant](z2-graph-clock/ordinary-10x9/README.md) uses one fewer tape symbol. Lean checks recurrence directly from the blank start.

The [81-arm 10×10 variant](z2-graph-clock/ordinary-10x10/README.md) uses 10 states and 10 symbols. Its exact blank-start recurrence passes Lean; the Z₂ nonprovability formalization is open.

The [114-arm ordinary variant](z2-graph-clock/ordinary-114/README.md) uses 23 states and seven symbols, with a checked Lean recurrence and a written refinement. The [15×7 variant](z2-graph-clock/ordinary-15x7/README.md) uses 100 arms, with exact Lean-checked recurrence and no startup-only arms. The [14×7 variant](z2-graph-clock/ordinary-14x7/README.md) brings seven symbols down to 95 arms, with Lean-checked recurrence.

The [116-arm 20×6 variant](z2-graph-clock/ordinary-20x6/README.md) uses six symbols on an ordinary tape and has Lean-checked recurrence. The [107-arm 19×6 variant](z2-graph-clock/ordinary-19x6/README.md) uses one fewer state. The [161-arm 34×5 variant](z2-graph-clock/ordinary-34x5/README.md) uses one fewer tape symbol, with Lean-checked recurrence. The [ordinary alphabet frontier](z2-graph-clock/README.md) also includes verified two-, three-, and four-symbol variants.

The [six-symbol wrapped variant](z2-graph-clock/wrapped-six-symbol/README.md) has **139 arms and 32 states**. Its second tape lane stores a tag in place of one symbol. This is a separate tape geometry.

## Buchholz Hydra beeping

The [59-state Buchholz Hydra beeper](buchholz-hydra-beeper/README.md) beeps
infinitely often from blank tape, and the corresponding arithmetic sentence
is independent of Π¹₁-CA + BI. The package includes both literal tables, an
end-to-end Lean proof, and [reusable Lean libraries](../lean/README.md).

## PA soundness

The [236-state PA soundness package](pa-soundness-236/README.md) includes the
literal blank-tape binary machine, precise guarded ω-acceptance definition,
construction and proof guide, full pinned Lean source, original producer and
reproducible finite checks. The observer asks for a separate winning strategy
for every positive-rank natural-number game. Its equivalence to ordinary PA
soundness is a theorem of the ambient formalization, not PA proving itself
sound or a finite decision procedure.

## P versus NP

The [285-state beeper package](p-equals-np-285/README.md) contains a literal
blank-tape binary machine with finitely many designated transition events iff
P = NP, equivalently infinitely many iff P ≠ NP. It includes the table,
proof guide, skeptic-facing interface map, pinned Lean dependency closure,
provenance, and certificate generators. Execution never halts in either case.
The [verification receipt](p-equals-np-285/VERIFICATION.md) distinguishes source
checks, kernel-build evidence, and independent mathematical review.

## NP versus coNP

The [NP versus coNP family](np-equals-conp/README.md) contains the 284-state
marked-table machine and its Lean guide, alongside the smaller 266-state
machine and its conventional proof. Each package records its own verification
limits; neither machine resolves NP versus coNP.

## Collatz family

[Browse the Collatz machines](collatz/README.md), including their shared
certified proof infrastructure and source-identity checks.

### 12-state input evaluator

The [12-state evaluator package](collatz/evaluator12/README.md) proves that
on every encoded positive input the machine halts exactly when the ordinary
Collatz orbit reaches 1. Universal positive-input termination is equivalent
to the ordinary Collatz conjecture. Lean-certified.

### 16-state blank-tape cycle detector

The [16-state cycle-detector package](collatz/cycle16/README.md) proves that
the blank-tape machine halts exactly when a nontrivial positive ordinary
Collatz cycle exists. It does not detect nonperiodic divergence. Lean-certified.

### 17-state blank-tape beeping machine

The [17-state beeper package](collatz/beeping17/README.md) has infinitely
many blank-tape beeps exactly when every positive ordinary Collatz orbit
reaches 1. It includes an ordinary mathematical proof and finite checks,
not a Lean or Rocq certificate.

## Verification, provenance and attribution

Each package carries its own provenance and attribution. The certified Collatz
packages share [one byte-preserving build recipe](collatz/README.md#verify-locally).
See [attribution](ATTRIBUTION.md) and [migration notes](collatz/MIGRATION.md).
No minimality, record, or proof of the Collatz conjecture is claimed.

[Back to the mathematical research index](../README.md).
