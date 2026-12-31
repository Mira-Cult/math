# Literal PRA to second-order arithmetic interpretation

This library interprets the original free-variable, quantifier-free PRA deduction
system into the original L2Logic ACA0 Hilbert calculus with its arithmetic
induction rule. It uses the existing PA primitive-recursive beta graph compiler,
not a new arithmetic signature. Equality translation uses an existential common
graph value. Substitution is capture-safe; induction reuses canonical numeric
alpha normalization and respects the source's eigenvariable guard.

The principal theorem is `L2Logic.ACA0.Context.praLiteralTransfer`, quantifying
over every original `Aperture.PRA.Object.Derives plain Δ p`, arbitrary free-variable
PA term environment, and arbitrary extra L2 theory. Its empty-context specialization
is `praLiteralTheorem`. `translateOpEqValues` and `praGraphTheorem` expose the
original PA graph formula directly when argument and output values are available.

This is a literal object derivation transfer, not a semantic-truth-to-derivability
principle, a materialized numerical proof-code producer, or an interpretation of
arbitrary additional PRA axioms. The underlying source and target libraries remain
separate; this package depends on both.

`OrderSuccessorProof.addTopPreservesWF` is the literal ACA0 Hilbert theorem that the PR greatest-point extension preserves the standard transfinite-induction well-foundedness formula. It uses the actual arithmetic graph-transfer laws and the arithmetical comprehension instance for the positive part of a progressive set. The formula and its standard semantic meaning are provided independently by `L2Logic.PRWellFoundedness`. No additional axiom or semantic-completeness shortcut is used.
