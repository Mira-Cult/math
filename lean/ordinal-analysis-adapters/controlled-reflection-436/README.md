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
