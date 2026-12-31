# Literal arithmetic syntax and truth rules in arbitrary models

The original raw term evaluator, packed assignment lookup and term/formula
height programs of L2LogicMathlib436 satisfy their constructor equations
in arbitrary PRA models. The literal PRA proof interpretation yields
object-level graph equations and validity transfer for those same programs.

The main endpoints are `termEvalSucc`, `termEvalAdd`, `termEvalMul`,
`lookupPush`, `formImpValid`, `formNegValid`, `formAllValid`,
`modelFormImpValid`, `modelTermEvalSuccGraph`, `formValidValue`,
`computedMP`. The latter gives a literal contextual ACA0 truth derivation
for arbitrary computed codes, from the coded model's actual compositional
clause and the specified validity and truth premises.

This is an optional mathlib extension of the literal PRA/L2 interpretation;
the base calculus and its lightweight bridge remain independent of mathlib.
This is not yet internal soundness of the entire raw certificate verifier.

The actual three propositional Hilbert axiom schemes (arbitrary computed
valid formula and assignment codes) are checked as `computedK1`,
`computedK2`, and `computedK3`. These use the same SAT code relation
as the source model sentence, with no extra semantic oracle.
