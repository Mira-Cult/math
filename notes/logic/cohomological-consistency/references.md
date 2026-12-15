# References

<a id="sources"></a>

## Algorithms and CSP background

- **CGP26.** Jonas Conneryd, Yassine Ghananne and Shuo Pang, “Lower Bounds for CSP Hierarchies Through Ideal Reduction,” SODA 2026, [arXiv:2511.17272v1](https://arxiv.org/abs/2511.17272). The instance convention and repeated-variable caveat are in §2.1, footnote 3; the iterated cohomological consistency algorithm is in §2.6, Steps 1–3 and equations (4a)–(4b). The authors’ rendered manuscript carries a later date than the displayed arXiv-version date; citations here preserve the arXiv version and use its locators.
- **LP26.** Moritz Lichter and Benedikt Pago, “Limitations of Affine Integer Relaxations for Solving Constraint Satisfaction Problems,” [arXiv:2407.09097v3](https://arxiv.org/abs/2407.09097). See §§5.4 and 7 for the comparison with cohomological consistency and examples limiting weaker affine methods. Theorem 5.9 in §5.4 is used only in the specified-mass decision argument.
- **ZHUK26.** Dmitriy Zhuk, “Singleton algorithms for the Constraint Satisfaction Problem,” [arXiv:2509.18434v3](https://arxiv.org/abs/2509.18434). The abstract and §7 describe the eight-element singleton BLP+AIP counterexample, which does not refute cohomological consistency.

<a id="pw26"></a>

## Qualitative completeness

Qian Peng and Peiwei Wu, “Permutation transporters and bounded cohomological width,” [Hexagon 2612.00447v2](https://hexagonmath.org/2612.00447v2), posted 4 December 2026; [PDF dated 5 December 2026](https://hexagonmath.org/pdf/2612.00447v2). **Theorem 1.1, p. 2** states that every finite relational template of finite signature with a weak near-unanimity polymorphism of arity at least two has a template-dependent finite cohomological width deciding every finite input. It does not require idempotence. Definition 2.1 and Proposition 2.2, pp. 3–4, give the stable-family and fixed-point formulations. The transfer in [the fixed-point manuscript](manuscripts/fixed-point.md) applies this theorem to the Taylor-template model and the specified iterative integer test.

<a id="pw-r"></a>

## Common-support prime-field theorem and sharp-width comparison

Qian Peng and Peiwei Wu, “A prime-field rank logic dichotomy for finite-template CSPs,” [Hexagon 2612.00515v3](https://hexagonmath.org/2612.00515v3), PDF dated 5 December 2026. **Theorem 1.1, pp. 1–2** fixes the primes at most the size of the core and states that, on one common surviving support, each prime field may use its own pinned compatible table system. It proves existence of a template-dependent width; it does not give the sharp worst-case formula in this note. [The sharp-width paper](paper/paper.pdf) gives that formula in the idempotent Taylor setting for relation arity at least three.

<a id="bk12"></a>

## Taylor operations, absorption and structure

- **BK12.** Libor Barto and Marcin Kozik, “Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction Problem,” [arXiv:1201.0557v1](https://arxiv.org/abs/1201.0557), Theorem 4.1, p. 19. It gives a cyclic term of prime arity exceeding the size of a finite algebra generating an idempotent Taylor variety. Theorem 2.3, pp. 7–8 of [version 3](https://arxiv.org/pdf/1201.0557v3#page=7) is used for simultaneous least ideals in [the gluing argument](manuscripts/gluing.md).
<a id="bks"></a>

- **BKS.** Libor Barto, Marcin Kozik and David Stanovský, “Mal'tsev conditions, lack of absorption, and solvability,” *Algebra Universalis* 74 (2015), 185–206, [DOI: 10.1007/s00012-015-0338-z](https://doi.org/10.1007/s00012-015-0338-z). The hereditary absorption criterion in §1.3, Theorem 1.4(1), p. 4 of the [authors’ manuscript](https://www.karlin.mff.cuni.cz/~barto/Articles/maltsev_absorption_solvability.pdf#page=4) is used on a solution slice.
<a id="zhuk24"></a>

- **Zhuk24.** Dmitriy Zhuk, “A simplified proof of the CSP Dichotomy Conjecture and XY-symmetric operations,” [arXiv:2404.01080v2](https://arxiv.org/abs/2404.01080). The explicit Taylor-width induction uses the special WNU algebras, bridges, and strong subuniverses in §§2.1–2.3, pp. 8–14. The connected weakening adapts §3, especially Lemmas 31–39, Corollary 40 and Theorem 41, p. 21. Those structural results are cited inputs, not reproved in full here.
<a id="zhuk20"></a>

- **Zhuk20.** Dmitriy Zhuk, “Strong subalgebras and the Constraint Satisfaction Problem,” [arXiv:2005.00593v1](https://arxiv.org/abs/2005.00593). See §3.5, p. 8, Lemma 4.11 and Theorem 4.13, pp. 15–16, for the invariant-relation input to the coefficient prime test.
<a id="taylor77"></a>

- **Taylor77.** Walter Taylor, “Varieties Obeying Homotopy Laws,” *Canadian Journal of Mathematics* 29(3) (1977), 498–527, [DOI: 10.4153/CJM-1977-054-9](https://doi.org/10.4153/CJM-1977-054-9). Corollaries 5.2–5.3, p. 516, give the projection-algebra consequence used in the moment converse.

<a id="wp-m"></a>

## Moment and group inputs

- **WP-M.** Peiwei Wu and Qian Peng, “Local moments and central lifting in cohomological consistency,” [Zenodo record 24788160, version 1.0.0](https://doi.org/10.5281/zenodo.24788160), [PDF](https://zenodo.org/api/records/24788160/files/maltsev-quotient-moments.pdf/content). Definition 1.1 and Theorem 1.2(1), p. 2, formulate the moment question and finite-group input; §2 gives the dual form, §3 the group argument, and the end of §4 the prime-power lift. Their tables have arbitrary total mass and are supported on genuine projections.
<a id="goel"></a>

- **Goel.** Dave Goel, “Cohomological k-Consistency Decides Coset CSPs over All Finite Solvable Groups,” [Hexagon 2612.00186v3, PDF version 2.11](https://hexagonmath.org/pdf/2612.00186v3), 4 December 2026. Section 2.3, Theorem 2.4, equation (2.1), Claim 2.5 and Lemma 2.6, pp. 11–13, give the layered elimination method used as context for the unitriangular argument.
<a id="pw-s"></a>

- **PW-S.** Qian Peng and Peiwei Wu, “Exact Prime Spectra of Rank Logic for Finite-Domain and Valued CSPs,” [Hexagon 2612.00676v1](https://hexagonmath.org/2612.00676v1), PDF dated 7 December 2026. Section 3, Theorem 2 and Lemmas 3.1–3.2, pp. 5–7, give independent-choice and group-moment statements; §4, Lemma 4.1, p. 8, treats arbitrary modular tables. The permutation-action moment manuscript proves the bounds it needs.
<a id="lichter21"></a>

- **Lichter21.** Moritz Lichter, “Separating Rank Logic from Polynomial Time,” *Journal of the ACM* 70(2) (2023), Article 14, [DOI: 10.1145/3572918](https://doi.org/10.1145/3572918). The parity construction in Definition 34 and Lemma 35, p. 22 of [arXiv:2104.12999v5](https://arxiv.org/abs/2104.12999), motivates an earlier logarithmic lower-bound construction.

<a id="gk"></a>

## Affine and group-width comparisons

- **Gkantzounis.** Asterios Gkantzounis, “Affine Hierarchies: Exact Coefficient Heights and Algebraic Completeness,” [Zenodo record 24368757, version 1](https://doi.org/10.5281/zenodo.24368757), 19 November 2026. Theorem 3.1, Theorem 3.8, Lemma 3.2, Appendix A.3 and Corollary N.2 distinguish saturated affine levels, matching designs and width on original variables. Theorem 3.11, §8, Lemma X.2, Theorem X.3 and Corollary X.4 address nilpotent groups and the uniform algorithm. Theorems 3.7–3.9 and Corollary N.2 give the binary comparison; Theorem O.1 gives the two-graph obstruction adapted in the coprime-action and further-row arguments. The precise use of each locator is identified in the linked manuscripts.
<a id="bhz"></a>

- **BHZ.** Libor Barto, Maximilian Hadek and Dmitriy Zhuk, “Toward a Uniform Algorithm and Uniform Reduction for Constraint Problems,” [arXiv:2604.06335v1](https://arxiv.org/abs/2604.06335). Definition 3.1, Theorem 3.3 and Corollary 6.12 give the saturated-power convention and fixed-template equivalence used in the group-width arguments.
<a id="riis"></a>

- **Riis.** Søren Riis, “Degree profiles of uniform polynomial consequences: Linear lower bounds for Nullstellensatz and Polynomial Calculus,” [arXiv:2611.07280v1](https://arxiv.org/abs/2611.07280). Sections 14.1–14.4, pp. 63–68, contain the square design and omitted-row identity used for the rectangular design in the width lower bound. The manuscript cites these exact constructions; its formalization is not required to read the proof here.
<a id="ce"></a>

- **Chapman–Efrat.** Michael Chapman and Ido Efrat, “Filtrations of free groups arising from the lower central series,” [arXiv:1601.08006v1](https://arxiv.org/abs/1601.08006). Section 2, equation (2.3), p. 6, gives the integral Magnus–Witt kernel theorem used in the nilpotent class bound; the modular step is proved in that manuscript.

## Earlier boundary results

- **CGP26, §8** explicitly left the all-tractable-template cohomological completeness question open in the inspected version.
- **LP26** gives examples limiting affine integer relaxations and notes that cohomological consistency handles its tractable counterexample from width at least four; its cohomological-consistency negative example is NP-complete and is not a Taylor-template counterexample.
- **ZHUK26, §7** gives an eight-element counterexample to singleton BLP+AIP. That is a different algorithm and does not refute cohomological consistency.

## Related results and special cases

Peng and Wu’s proof for weak near-unanimity polymorphisms uses the finite-group coset result of [Wu and Peng, Theorem 1.1](https://hexagonmath.org/pdf/2612.00299v1) for fixed group-order and arity bounds. For Boolean affine moments over the two-element field, [Wu and Peng, Proposition 2.2, p. 3](https://zenodo.org/records/24788160) already give width r+d−1. The prime-power formula here agrees in exponent one and extends that special case to higher exponents.
