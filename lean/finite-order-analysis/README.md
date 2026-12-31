# Finite-order arithmetic analysis

This release contains the exact source dependency closure used by the [automatic operational proof controller](../operational-controller/README.md). Its default root is `FiniteOrderAnalysis.ControllerSupport`. The selected modules retain their canonical names; the support root only imports the maximal selected modules. No unrelated experiments or binary proof artifacts are included. See the repository license for original Lean source and contributor attribution.

`FiniteOrderAnalysis.HenkinOrders` also exposes source-visible internal order closure. `HenkinDefinableOrders` uses actual coded pruning sets and arbitrary model comprehension. `HenkinOrderConstructors` proves dependent sums, products and nonincreasing exponent-word closure from their local comparison laws. `HenkinReachability` treats arbitrary internally coded finite paths. These are ordinary source model proofs, not extra well-foundedness axioms.

`HenkinOrderSuccessor` adjoins a greatest point to a literal all-N
primitive-recursive comparator. Its exact successor closure is proved
in arbitrary finite-order Henkin diagrams and returned to the actual
Stock checker: `successorImpStock` and `successorStock`. The semantic
proof uses a projected descending tail, not the standardness of model
numbers or an additional order-type axiom.
