# Rainbow Schur and a math research roundup

The [announcement](ANNOUNCEMENT.md) lists solved questions, scoped advances, earlier public work, and abstract machine constructions. It begins with the previously published [exact ordered rainbow Schur maximum](../../combinatorics/rainbow-schur-triples/README.md). This release includes fifteen companion papers and ten additional proof writeups.

## Papers

The papers below are conventional mathematical proofs except for the stated finite computation in the spectral-tiling paper and the four-query certificate. Companion programs for other results check examples or algebraic controls, not the general theorems. None of these fifteen papers claims an end-to-end Lean proof, external referee acceptance, or historical priority.

| Result | Scope | Files |
| --- | --- | --- |
| Spectral tiling at low subset-sum coincidence rank | Every spectral union of at most six bounded intervals tiles. For seven intervals a rank-five bound on equal-subset-sum relations suffices, including when the interval lengths are not all commensurate. The proof uses an exact finite census. | [PDF](papers/spectral-tiling-seven-intervals/paper.pdf) · [TeX](papers/spectral-tiling-seven-intervals/paper.tex) · [replay files](papers/spectral-tiling-seven-intervals/verification/) |
| Consistency of the empty-signature StraTT core | ZF validates logical consistency with floating nondependent arrows and derived cumulativity. Global definitions, displaced constants, datatypes, and normalization are outside scope. | [PDF](papers/empty-signature-stratt/paper.pdf) · [TeX](papers/empty-signature-stratt/paper.tex) · [replay files](papers/empty-signature-stratt/verification/) |
| Sparse presentations for Paige loops | Every Paige loop of order n has a presentation on three known generators with at most 5n+1 equations and near-linear fully expanded length. This is an upper bound, not a minimality claim. | [PDF](papers/sparse-paige-presentations/paper.pdf) · [TeX](papers/sparse-paige-presentations/paper.tex) · [replay files](papers/sparse-paige-presentations/verification/) |
| Sharp bias loss when queries are made nonadaptive | The sharp same-budget wordwise attenuation factors are 3/8 at three queries and 3/14 at four. The three-query proof is analytic; the four-query proof has exact finite certificates. | [PDF](papers/sharp-nonadaptive-query-transfer/paper.pdf) · [TeX](papers/sharp-nonadaptive-query-transfer/paper.tex) · [replay files](papers/sharp-nonadaptive-query-transfer/verification/) |
| Power-of-two counting needs depth three | Even with truncated addition and unrestricted ordinary first-order quantification, depth two cannot define the square graph. A prior depth-three construction gives sharpness. This is not a threshold-circuit depth bound. | [PDF](papers/optimal-power-of-two-counting-depth/paper.pdf) · [TeX](papers/optimal-power-of-two-counting-depth/paper.tex) · [replay files](papers/optimal-power-of-two-counting-depth/verification/) |
| Separation for partial-Maltsev quantifiers | For each fixed arity at least three, an ordinary generalized quantifier separates the specified partial-Maltsev-closed fragment even when the finite number of variables may grow. | [PDF](papers/partial-maltsev-quantifier-separation/paper.pdf) · [TeX](papers/partial-maltsev-quantifier-separation/paper.tex) · [replay files](papers/partial-maltsev-quantifier-separation/verification/) |
| Simultaneous illumination in complex dimensions six to eight | The exact common-direction numbers are 465, 1,323 and 3,556 for normalized bodies invariant under independent coordinate rotations. The result is for one shared direction set, not a general illumination bound. | [PDF](papers/simultaneous-complex-illumination/paper.pdf) · [TeX](papers/simultaneous-complex-illumination/paper.tex) · [replay files](papers/simultaneous-complex-illumination/verification/) |
| The smallest triangle on a fixed oval | The sharp asymptotic for optimal placement of n points on one fixed smooth positively curved oval is determined through order n⁻⁷. This does not settle the square problem. | [PDF](papers/smallest-triangle-fixed-oval/paper.pdf) · [TeX](papers/smallest-triangle-fixed-oval/paper.tex) · [replay files](papers/smallest-triangle-fixed-oval/verification/) |
| Products with prescribed finite-field traces | Exact cubic and quartic trace-product classifications and a line–hyperplane theorem for relative traces in quadratic towers. | [PDF](papers/finite-field-trace-products/paper.pdf) · [TeX](papers/finite-field-trace-products/paper.tex) · [replay files](papers/finite-field-trace-products/verification/) |
| A convergent BCH formula for analytic left Bol loops | An explicit two-operation coefficient recursion, convergence radius, and truncation bound for finite-dimensional real analytic left Bol germs. | [PDF](papers/analytic-left-bol-bch/paper.pdf) · [TeX](papers/analytic-left-bol-bch/paper.tex) · [replay files](papers/analytic-left-bol-bch/verification/) |
| Sharp relative presentations for Chein loops | For a generalized-dihedral base with nontrivial odd abelian rotation group requiring d generators, the minimum extra relative equation count is d+1, or d+2 with the stipulated odd-copy power relator. The base is required to embed. | [PDF](papers/sharp-relative-chein-presentations/paper.pdf) · [TeX](papers/sharp-relative-chein-presentations/paper.tex) · [replay files](papers/sharp-relative-chein-presentations/verification/) |
| Exact zero-free permanent encoding | For the specified finite input alphabet, the fixed-half compiler preserves the ordinary permanent exactly over {−1, ½, 1}, at asymptotically optimal worst-case linear order. Not an arbitrary immanant or optimal-constant claim. | [Expanded paper for all even denominators](../../combinatorics/zero-free-permanents/README.md) · [Earlier PDF](papers/zero-free-permanent-encoding/paper.pdf) · [TeX](papers/zero-free-permanent-encoding/paper.tex) · [replay files](papers/zero-free-permanent-encoding/verification/) |
| Order-invariant FO on colored graphs of degree two | For a fixed finite unary-color vocabulary and maximum degree two, every first-order sentence invariant under auxiliary order has an order-free equivalent on the class. No degree-three result is claimed. | [PDF](papers/order-invariant-fo-degree-two/paper.pdf) · [TeX](papers/order-invariant-fo-degree-two/paper.tex) · [replay files](papers/order-invariant-fo-degree-two/verification/) |
| Stateless one-dimensional branching reachability | Binary reachability is NP-complete, even in the stated unary-rule hardness family. A [separate scalar algorithm](papers/stateless-scalar-branching-reachability/scalar-periods.md) is pseudopolynomial. The paper classifies the stateless one-dimensional model, not arbitrary dimension. | [PDF](papers/stateless-scalar-branching-reachability/paper.pdf) · [TeX](papers/stateless-scalar-branching-reachability/paper.tex) · [replay files](papers/stateless-scalar-branching-reachability/verification/) |
| A sharp directed-triangle threshold in cyclic tripartite graphs | The n/6 threshold, its six-cycle equality case, and a near-threshold stability bound. The general Caccetta–Häggkvist conjecture is not addressed by this theorem. | [PDF](papers/cyclic-tripartite-directed-triangles/paper.pdf) · [TeX](papers/cyclic-tripartite-directed-triangles/paper.tex) |

## Building and replaying

Each TeX source is standalone and can be compiled with two passes of `pdflatex -halt-on-error paper.tex` from its directory. Use a standard TeX Live installation with AMS packages, TikZ, and Latin Modern. The PDF and the editable source are paired.

- **Spectral tiling:** From its `verification` directory, compile `check-six-lcm.cpp` and `crosscheck-six-lcm.cpp` with `g++ -std=c++20 -O3` and run each executable. Both enumerate 50,063,860 vectors; the paper gives the expected histograms.
- **Sharp query attenuation:** From its paper directory run `python3 -B verification/verify_transfer.py`, `python3 -B verification/verify_four.py`, and `python3 -B verification/read-printed-tables.py paper.tex`. The last script independently parses and checks the printed certificates. The three-query verifier is a check of the analytic theorem, not its proof.
- **Other Python controls** run with Python 3.12; the oval extension control also requires SymPy. Run the three finite-field trace controls separately. The Paige checker defaults to q=2,3,4,5 and can emit the equations with `--emit 2`. The finite-field, StraTT, and Bol examples are paper controls, not formal verification.
- **JavaScript controls** use Node.js 24. Run each included `finite-controls.js` with `node`; for zero-free permanents run `node check.js` beside `compile.js`.

Links to earlier work lead to its existing public pages.

## Additional proof writeups

These are standalone Markdown research notes with written proofs, not additional PDF papers or Lean formalizations. Each page states its scope and links to the underlying arguments.

- [Deterministic delta-matroid intersection](writeups/delta-matroid-intersection/README.md)
- [Online dot-product kernel complexity](writeups/online-dot-product-kernels/README.md)
- [When Horn proof sketches become hard to complete](writeups/horn-proof-sketches/README.md)
- [Permanent approximation under a spectral promise](writeups/fractional-spectral-permanent/README.md)
- [An alternative method for permanents with small cut rank](writeups/cut-rank-permanent/README.md)
- [Illuminating real prismatoids](writeups/real-prismatoid-illumination/README.md)
- [Optimizing a shape through a polygonal passage](writeups/polygonal-passage-optimization/README.md)
- [Exact dimension despite self-affine overlaps](writeups/self-affine-exact-overlaps/README.md)
- [Finite identity bases for loops](writeups/finite-loop-identity-bases/README.md)
- [Independence of premise in constructive set theory](writeups/czf-independence-of-premise/README.md)
