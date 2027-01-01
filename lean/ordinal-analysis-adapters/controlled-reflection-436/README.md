# Controlled graded-clock reflection adapter

Thin, independently checked instances of the existing neutral capability
contracts. This adapter does not extend the intrinsic clock package, and
does not add aggregate capabilities. The exact checker D3 bridge now
supplies the same-sort nonderivability result under source consistency.

| Capability | Exact checked declaration |
|---|---|
| Literal nonderivability at sort g+2 and next-sort derivability, under source consistency | `controlledStrictThreshold` |
| Unconditional ambient exact threshold (source standard consistency proved) | `controlledAbsoluteThreshold` |
| Literal same-sort derivation of the exact width restriction | `controlledFixedWidth` |
| Existential family of exact width-restricted accepted proof data | `widthProofFamily` |
| Full IndependenceSpec for each grade and recursive union | `gradeIndependence`, `unionIndependence` |
| Literal PR-expanded Π₂ meaning in the standard full structure | `numericalPi2Meaning` |
| Literal object derivation in sort g+3 | `controlledNextSort` |
| Literal object derivation of controlled termination → exact checker consistency in sort g+2 | `controlledConsistencyImplication` |
| Existential family of accepted proofs, varying g, in sort g+3 | `nextProofFamily` |
| Existential family of accepted implication proofs, varying g, in sort g+2 | `implicationProofFamily` |
| Literal plain object-PRA arithmetic descent, with independently stated original checker, raw marked word program and comparator | `NativePRA.arithmeticDescent` |

The last witness proves the exact FormulaMeaning biconditional over
standard natural-number assignments using the original readBare theorem.
It attaches the actual native levelContradiction object derivation, not
a host-level assumption or a serialized proof printer. Likewise the
Stock family witnesses are existential, not executable proof-data
production contracts. All twelve declarations passed strict Lean 4.36.0
kernel replay, using actual library objects and only standard axioms.

## Literal bounded-matrix arithmetic formula

The original witnesses above retain their least-relation PR formula. The additive
`Arithmetical` namespace uses the exact normalized source arithmetic formula
(one universal seed, existential stage and shared witness bound, then a bounded
matrix) proved equivalent at every allowed source sort. The actual same-driver
witnesses are `Arithmetical.formulaMeaning`, `fixedWidth`, `nextSort`,
`widthProofFamily`, `nextProofFamily`, `gradeIndependence` and `unionIndependence`.
These instantiate existing contracts without adding another capability ID or
asserting any executable accepted-proof printer. They passed strict Lean replay
with standard axioms only, together with all original witness declarations.

## Intrinsic finite-grade numerical Pi1 reflection progression

The independent fragment consists of the universal PR nonacceptance
sentences, one for each unary PR program q, with meaning
`∀ n, q(n) ≠ 1`. The literal source consistency sentence uses precisely
the original native contradiction checker for the given Stock grade.
Its equivalence to uniform reflection on this fragment is a host theorem:
a numerical counterexample to a represented sentence is witnessed in
every source Henkin model, so a proof of that false sentence yields an
actual Stock contradiction; conversely a contradiction proves the
false constant-one nonacceptance sentence.

`GradedClockReflection.Pi1Progression.progression` uses the actual
controlled next-sort derivation and native consistency implication to
promote this reflection at every later grade. `strictInclusion` combines
this with the checked source-specific Gödel-II theorem and ordinary
standard-model consistency, proving proper derivability inclusion at
each pair of distinct ordered grades.

`GradedClockReflection.Pi1Progression.Literal.progression` has the same
contract for an arithmetic-only formula in the literal 0,S,+,× syntax:
two universal binders (input and graph-witness bound), followed by the
negation of the verified bounded graph matrix. Its equivalence to the
original represented nonacceptance formula is checked in every source
Henkin model and yields actual original-calculus derivability in both
directions. The literal version has its own strictInclusion theorem.

Both have exact scoped `progressionWitness` capability dictionaries,
with no claimed weak base for the host-level contract. This is the
independently specified generated numerical Pi1 fragment, not a claim
of literal uniform reflection for arbitrary higher-order, all raw
syntactic Pi1, or Pi2 formulas.
