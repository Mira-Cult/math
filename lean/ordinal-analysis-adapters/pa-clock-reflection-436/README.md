# Literal finite-input fast-growing stack theorem

The explicit original primitive-recursive stack code is fixed in
`LiteralDiagonal`. `StackRankModel.rankMove` proves strict decrease and
cut preservation in every PRA model on the original raw CNF comparator,
with no standard-code assumption. `CNFFiniteTI.finiteTI` proves finite
external cut induction using actual first-order predicate syntax and
full arithmetic induction. `StackFiniteTermination.fixedInputHalts`
combines them in every full-induction model at each external numeral.
`StackReflectionBody.reflectedFiniteDerives` supplies the actual PA
Hilbert sentence with the original syntactic Sigma1 body and witness slot.

These theorems are **not** a uniform internal finite-cut well-order
claim, a uniform checker-accepted primitive-recursive PA proof-index
family, or either quantified PRA reflection reduction.
