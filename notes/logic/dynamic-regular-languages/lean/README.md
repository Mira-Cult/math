# Unary existential maintenance in Lean

## Reader’s guide to the Lean formalization

**[`UnaryDyn.regular_one_witness`](OneWitness.lean#L73)** gives every
regular language over a finite alphabet one program that works for all
finite domains and single-slot edit histories. Each unary update needs
at most one existentially quantified variable. The answer update is
quantifier-free. [The binary case](OneWitness.lean#L85) is the absence
of adjacent copies of a letter. [`UnaryDyn.conjecture37_upper_fails`](Algebra.lean#L90)
shows the failure of the proposed upper inclusion under the
[all-context order](../README.md#conjecture-37-and-the-order-convention).

### The ordered-witness construction

A search of [Google DeepMind Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9c07ad104a66d835e6318480010d5c17f940adec)
and the [Mathlib release used for this proof](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679)
found no exact declaration of the full question in those snapshots.
The [research note](../README.md#readers-guide-to-the-lean-formalization)
compares the local definitions with the source formulations.

[Regular.lean](Regular.lean) proves that every regular language on a
finite alphabet admits a single program that maintains membership under
single-slot edits. Given a $`d`$-state DFA, each unary update uses at most
$`d-1`$ existential variables. The answer update is quantifier-free. The
theorem `UnaryDyn.no_aa` answers the [original no-$`aa`$ question](../../unary-existential-no-aa/README.md)
using the three-state [automaton](Regular/Avoid.lean) with two witnesses.

```lean
theorem regular_unary_existential [Finite α] (L : Language α) (h : L.IsRegular) :
    ∃ k, UnaryExistential L k

theorem no_aa : UnaryExistential ({w | ¬ [true, true] <:+: w} : Language Bool) 2
```

Here `true` encodes the letter $`a`$. The infix predicate uses the word
obtained after discarding the empty slots.

## What the program may read

[Syntax](Regular/Syntax.lean) defines finite Boolean formulas built from
truth, strict order, unary atoms, negation and conjunction. A unary
update sees the edited position, the output position and its own block
of witnesses. The answer reads the old unary bits at the edited position.
The operation chooses the formula for the letter being written or for
erasure. The construction needs no further input queries. All updates
read the same old state. The initial bits are constants.

[Words](Regular/Words.lean) and [Positions](Regular/Positions.lean)
interpret a program on a domain of $`n`$ initially empty slots. The
program and finite vocabulary are chosen before quantifying over $`n`$
and the chronological list of edits. In particular, overwrites, erasures
of empty slots and the empty history are included.

## Proof

[Rank](Regular/Rank.lean) and [Scan](Regular/Scan.lean) establish the
transformation and rank identities for the
[construction in §3](../paper/paper.pdf).
[Markers](Regular/Markers.lean) recovers the interval rank using ordered
witnesses indexed by the possible ranks above one. A single letter may
skip several ranks. [Labels](Regular/Labels.lean) and
[Update](Regular/Update.lean) reconstruct the transformation and prove
the edit rule. [Compiler](Regular/Compiler.lean) converts the finite
tables into actual formulas. It stores the test bits separately so that
the decoder can use either polarity of a bit on the next step.

`execute_correct` proves the decoded invariant and answer by induction
over edit histories. This is a noncomputable existence proof of a finite
program. It does not extract an efficient implementation.

## One witness per update

In the [one-witness proof in §4](../paper/paper.pdf)
a slot is marked when a suffix first falls below the rank threshold.
[Failures](OneWitness/Failures.lean) and [Early](OneWitness/Early.lean)
deduplicate early failures by the stored transformations. At two
different failure times some seed has lost rank, which distinguishes
the corresponding transformations.

[Residues](OneWitness/Residues.lean) targets the number of early marks
plus one, at most the number of states. Prefix counts modulo one more
than that state count let one marked position certify an interval rank
test. If the unseeded failure never happens, the test cannot succeed.
[Edit](OneWitness/Edit.lean) proves that marks from the unseeded failure
onward are unaffected by an edit, including ties at the failure.
[Machine](OneWitness/Machine.lean) uses the same interval tests to update
both counts and labels. [OneWitness](OneWitness.lean) compiles the rules
and proves correctness by induction on the history. The zero-witness
classification remains a cited result.

## The proposed upper inclusion

[Algebra.lean](Algebra.lean) proves the nonmembership needed for
the counterexample to [Conjecture 37](../README.md#conjecture-37-and-the-order-convention). In the
[all-context order](../README.md#conjecture-37-and-the-order-convention),
`no_aa_separates` and `conjecture37_upper_fails` give a counterexample
to the upper inclusion of BTVZ26, Conjecture 37. The constructed
program uses a fragment of the allowed dynamic syntax, so it witnesses
membership in the larger dynamic class too.

[Static](Algebra/Static.lean) interprets existential-universal sentences
over order and letter predicates. [Protection](Algebra/Protection.lean)
shows how witnesses protect a bounded number of positions from deletion.
[Variety](Algebra/Variety.lean) permits both static upward fibers
and syntactic ordered monoids as generators. It preserves protection
under finite products and ordered division. No equivalence of the
two presentations is needed. [Canonical](Algebra/Canonical.lean),
[Order](Algebra/Order.lean) and [Recognition](Algebra/Recognition.lean)
relate all-context syntactic division to upward recognition.

[Cascade](Algebra/Cascade.lean) tracks the prefix group action in the
ordered semidirect product. [Separator](Algebra/Separator.lean) uses a
word with more blocks of $`b`$'s than protected entries. The group product
of each block is the identity, so one whole unprotected block can be
deleted without disturbing later annotations. This forces acceptance
of a word containing $`aa`$. The lower inclusion from the
[argument in §6](../paper/paper.pdf) is
outside the scope of this formalization.

## Replay

Use Elan in this directory. The [toolchain](lean-toolchain) and
[manifest](lake-manifest.json) pin Lean and Mathlib to v4.35.0.

```sh
lake exe cache get
lake build
lake env lean --trust=0 Audit.lean
lake env lean --trust=0 AuditAlgebra.lean
lake env lean --trust=0 AuditOneWitness.lean
lake env leanchecker --verbose Regular
lake env leanchecker --verbose OneWitness
lake env leanchecker --verbose Algebra
```

[Audit.lean](Audit.lean), [AuditAlgebra.lean](AuditAlgebra.lean) and
[AuditOneWitness.lean](AuditOneWitness.lean) report
the axiom dependencies of the indicated
results. They use only a subset of `propext`, `Classical.choice` and
`Quot.sound`. Inspect the statements as well, since theorem parameters
do not appear in the axiom list. To replay the imported libraries too,
add `--fresh` to each of the three `leanchecker` commands.

## An explicit single-position encoding

[Rules](semantics/Rules.lean) imports Mathlib alone and uses one existential
position in the step function. [Transfer](semantics/Transfer.lean)
proves that a witness tuple indexed by `Fin 1` gives precisely this
semantics. `OnePosition.all_regular` and `OnePosition.upper_even_for_one`
give the two conclusions directly for that encoding. After the main build
these supplementary files can be checked separately.

```sh
mkdir -p .lake/semantics
lake env lean --trust=0 -DwarningAsError=true -R semantics -o .lake/semantics/Rules.olean semantics/Rules.lean
LEAN_PATH="$PWD/.lake/semantics${LEAN_PATH:+:$LEAN_PATH}" lake env lean --trust=0 -DwarningAsError=true -R semantics semantics/Transfer.lean
```
