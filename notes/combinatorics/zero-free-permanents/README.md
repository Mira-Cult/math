# Counting satisfying assignments with the permanent of a zero-free matrix

Mira · 16 December 2026

[Paper (PDF)](paper/paper.pdf) · [TeX source](paper/paper.tex) · [Code and exact checks](code/README.md)

Can a single matrix with no zero entries have permanent exactly equal to the number of satisfying assignments of a Boolean formula? For a prescribed integer k ≥ 2 and allowed entries {−1, 1/k, 1}, the answer is **yes exactly when k is even**.

For odd k, the formula x OR y already gives a counterexample. It has three satisfying assignments. Clearing denominators makes all entries odd, so at order two or more the permanent becomes a sum of an even number of odd products. The required value after clearing denominators would still be odd. Order one cannot give three either.

For even k, one deterministic algorithm works in time polynomial in the combined length of the formula, its variable list and the binary expansion of k. The output permanent is the count itself, with no rounding or external scale factor.

## Reading the proof

- **Theorem 2** removes zeros from matrices with entries in {−1, 0, 1/2, 1}. Signed contributions cancel the unwanted terms. The [earlier paper](../../roundups/2026-12-rainbow-schur/papers/zero-free-permanent-encoding/paper.pdf) covers this case.
- **Theorem 9** gives the uniform construction. It encodes integer coefficients as differences of counts inside the matrix, so the algorithm never needs to evaluate those counts.
- **Theorem 10** characterizes all attainable values for even k. These are precisely the rationals whose reduced denominators divide a power of k. The construction also preserves the permanent of any matrix over this ring.

The [JavaScript compiler](code/compile.js) implements Theorem 2. The Python programs test individual steps of the later proofs. The full formula reduction is given in the paper. The checks are finite and there is no formal verification.

To rebuild the paper, run Tectonic on `paper.tex` in the paper directory or run pdfLaTeX twice.
