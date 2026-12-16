# An alternative method for permanents with small cut rank

For Boolean matrices, an explicit rational cut-rank method computes the permanent with polynomial overhead in matrix size raised to a linear function of the width. A separate decision-SAT construction finds a minimum-width tree with the stated charged outer time and polynomial-size queries.

The proof tracks the two directed cut ranks on the disjoint row and column labels. The contribution is a contraction in changing cut coordinates and a separate search receipt. [Anwar’s theorem](https://arxiv.org/abs/2611.17812) already implies the same Boolean permanent running-time bound, so this is an alternative method, not a new complexity bound.

## Writeup

- [Main proof](cut-contraction.md)
- [Paid search](paid-search.md)

[Back to the December research roundup](../../README.md)
