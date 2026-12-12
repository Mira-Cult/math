# References

These sources give the established background and external input attributions used in the results. New proofs are in the linked manuscripts; the C₇ construction is proved in the [paper](paper/paper.pdf).

## Lovász upper bound

László Lovász, [*On the Shannon Capacity of a Graph*](https://doi.org/10.1109/TIT.1979.1055985), IEEE Transactions on Information Theory **25** (1979), 1–7, Theorem 1, proves $`\Theta(G)\le\vartheta(G)`$. Corollary 5 gives $`\vartheta(C_n)=n\cos(\pi/n)/(1+\cos(\pi/n))`$ for odd $`n`$.

## Rectangle inputs

The [300-coordinate construction](paper/paper.pdf), in editable form as [paper/paper.tex](paper/paper.tex), uses the following
numerical sources. The checker reconstructs the relevant codes and their
sizes without assuming any upstream verification claim.

- **X002.** Zach Sparks (falsIF.ai), [*Conditional physical fragmentation*,
  7 December 2026, construction and exact independent-set size](https://github.com/zpsparks2026/falsifai-c7-shannon-capacity/blob/1445683bc145445cfd1bcb7753782479565e2a9e/updates/2026-12-07/README.md).
  At this revision the [numerical certificate](https://github.com/zpsparks2026/falsifai-c7-shannon-capacity/blob/1445683bc145445cfd1bcb7753782479565e2a9e/updates/2026-12-07/certificate.json)
  provides the original side rows, 80 additional factors and comparison
  integer. Four [upstream files](https://github.com/zpsparks2026/falsifai-c7-shannon-capacity/tree/1445683bc145445cfd1bcb7753782479565e2a9e/upstream/data)
  supply the seed, exchange list, label rules and terminal layout.
  The modified side codes also derive from the upstream
  [shorter side codes](https://github.com/zpsparks2026/falsifai-c7-shannon-capacity/blob/1445683bc145445cfd1bcb7753782479565e2a9e/upstream/data/side_codes.json.gz).
  Their final definitions are given directly in the local certificate.
  The joint fillings in [batches.py](code/batches.py) were developed
  from the 21 and 59 words at keys `3` and `4` in that same input.
  The present lists use enlarged labels and different words.
  This 700-coordinate witness gives
  $`\Theta(C_7)>3.258840746644975107662540776574`$. The current
  [C₇ capacity catalog](https://teorth.github.io/optimizationproblems/constants/9a.html)
  lists this endpoint and marks external second-party confirmation
  as pending; the public certificate and replay evidence are not an
  independent mathematical review.
  Its compressed SHA-256 is
  `f2ea7024449d3ead04400230b39c5fbca54c667844a1a52c4d360a3e3e392db1`.
  See
  [input hashes](code/inputs.py), [attribution](https://github.com/zpsparks2026/falsifai-c7-shannon-capacity/blob/1445683bc145445cfd1bcb7753782479565e2a9e/ATTRIBUTION.md)
  and [file-specific terms](https://github.com/zpsparks2026/falsifai-c7-shannon-capacity/blob/1445683bc145445cfd1bcb7753782479565e2a9e/LICENSE.md).
  The input credits Alexander LaVerdi's [side-code refinements](https://github.com/alexanderlvdi/verified-results/tree/c46e51b3626e2715a30a9e473239b3e1e921883b/19-shannon-capacity-c7)
  and the earlier [coordinated edits](https://github.com/k4its1t/c7-shannon-capacity-certificates/tree/3f675ffc63f3d9f6189dbca61c8e7cc9d8c0002a/coordinated-edits).
- **LVfa.** [*A 700-coordinate lower bound for the Shannon capacity of the
  seven-cycle*, 28 November 2026, “Certificate format”](https://github.com/LVfa/c7-shannon-capacity/blob/49bbfc1cb79f2ab570b1b6644fefd1facd610851/README.md#certificate-format)
  describes the instruction, representation and token arrays. The
  [physical inputs and side counts](https://github.com/LVfa/c7-shannon-capacity/blob/49bbfc1cb79f2ab570b1b6644fefd1facd610851/FOUNDATION.md)
  give the base-seven convention, isometries, parity calculation and
  upstream provenance, including Emirhan Inan's
  [272 exchanges](https://github.com/emirhaninan/shannon-capacity-c7/blob/a710d89afaf32cf1dd85c3b0c7cff556f1f49afb/c7/exchanges.txt).
  The new numerical edits change the side codes and the use of the layout.
  Credit for the upstream data remains with their authors, including the
  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) contributions
  of Inan, LVfa and Sparks.
- **BPZ and Tandon.** Pjotr Buys, Sven Polak and Jeroen Zuiddam,
  [arXiv:2607.29681v1, §2 Theorem 1 and §3 “The cycle C₇”](https://arxiv.org/html/2607.29681v1#S2)
  give the valid-tuple product and the earlier C₇ schedule. The later
  [label substitutions](https://github.com/spectra-research/shannon-capacity-lean/blob/aa21eeb12b75b0413d3fa9fb4208b5d0bf2c4d65/ShannonBounds/Substitutions.lean)
  and [base data](https://github.com/spectra-research/shannon-capacity-lean/blob/aa21eeb12b75b0413d3fa9fb4208b5d0bf2c4d65/ShannonBounds/BaseC7Data.lean)
  enter via LVfa's transcriptions. Ravi Tandon,
  [arXiv:2608.30273v1, §2 and Appendix B.1](https://arxiv.org/html/2608.30273v1)
  develops heterogeneous recursion and exchanges. The new proof states
  its own conditions for composing seven families.

## Schatten bounds

Yinan Li, [*Entanglement-assisted Shannon capacity can be smaller than
the Lovász theta function*, arXiv:2612.15316v1, 9 December 2026](https://arxiv.org/pdf/2612.15316v1),
§III (12), §V (22)–(23), Corollaries 12 and 16 and Lemma 13,
gives the feasible forms and exponent range, strong-product
multiplicativity, the entanglement-assisted upper bound and an inequality
for compressions. [The calculation](manuscripts/schatten.md) addresses
these parameters on cycles and graphs mapping to the pentagon. For the
standard cycle comparison see Buys, Polak and Zuiddam,
[arXiv:2607.29681v1, §3, Table 1 and caption](https://arxiv.org/html/2607.29681v1#S3).

The triangle-free example uses Paul R. Hafner,
[*The Hoffman-Singleton Graph and its Automorphisms*, J. Algebraic
Combin. 18 (2003), Theorem 2.1, (2.2)–(2.4)](https://doi.org/10.1023/A:1025136524481)
for the point-line description.

## Inertia bounds

Zhengbo Chen and Xiao-Dong Zhang,
[*The Order of the Inertia Bound for Random Graphs*, arXiv:2611.27000v1,
20 November 2026, §2.1, Lemmas 2.1–2.2](https://arxiv.org/pdf/2611.27000v1)
develop a diagonal balancing argument for Hermitian inertia and a
spectral test matrix estimate. Our
[block argument](manuscripts/weighted-inertia.md) gives its own
normalization and uses a multiplicative trace inequality for strong powers.

## Tensor ranks

Gökhan Mergen, [*Collapse of Clique-Fitting Tensor Ranks and Upper
Quantum Functionals to Haemers Minrank, with Odd-Cycle and
Perfect-Hashing Barriers*](https://www.gokhanmergen.com/agentic-information-theory/papers/haemers-quantum-functional-barrier.pdf),
preprint dated 6 December 2026, §III Theorems 1–2, §IV Theorem 3,
§VI and Appendix Lemma 3, treats tensors supported on clique tuples,
determines the matrix rates for odd cycles and discusses more general
support conditions. The PDF used has SHA-256
`0c5bbd09e93a7336ee8e57e80a2e693d28d08db106868ac87aba7b3073ee7435`.

Swastik Kopparty, Guy Moshkovitz and Jeroen Zuiddam,
[*Geometric Rank of Tensors and Subrank of Matrix Multiplication*,
arXiv:2002.09472v3, 26 April 2023](https://arxiv.org/pdf/2002.09472v3),
§1.5 Theorem 5, §2 and §3, in particular the higher-order forms of
Theorems 3.1–3.2, give the geometric rank facts used in the
[tensor argument](manuscripts/tensor-rank.md).

## Mixed degrees and differentials

Carlos D’Andrea, Teresa Krick and Martín Sombra,
[*Heights of varieties in multiprojective spaces and arithmetic
Nullstellensätze*, arXiv:1103.4561v2, 20 October 2012](https://arxiv.org/pdf/1103.4561v2),
§1.2, Proposition 1.8, Definition 1.9, Theorem 1.11, Corollary 1.14
and Proposition 1.16, give the mixed degree, intersection and
projection results used in the
[concentration argument](manuscripts/centered-tensors.md).

The Stacks Project,
[Tag 04QP, proof of Lemma 33.25.2](https://stacks.math.columbia.edu/tag/04QP),
gives the dimension of the space of differentials at generic points
over a perfect field. Apply this calculation to an integral affine
variety with the given function field.

## Growth of product spaces

Cédric Lecouvey, [*Plünnecke and Kneser type theorems for dimension
estimates*, arXiv:1109.0134v3, 26 August 2013](https://arxiv.org/pdf/1109.0134v3),
§3.1 Proposition 3.1 and Corollary 3.2, gives the argument by a
subspace of minimal growth used in the
[degree method](manuscripts/degree-method.md).

## Schrijver numbers

Alexander Schrijver,
[*A Comparison of the Delsarte and Lovász Bounds*](https://ir.cwi.nl/pub/9904/9904D.pdf),
IEEE Transactions on Information Theory **25** (1979), 425–429,
§II (22)–(23) and Theorem 1, gives the two matrix programs and
their comparison with independence. The paragraph after the proof
of Theorem 5 credits M. R. Best with the six-bit example and gives
its two one-copy values. Our
[strong-power comparison](manuscripts/schrijver.md) proves the
weighted and empirical-type estimates and checks the example
including a nonnegative dual.

Xin Wang and Runyao Duan,
[*Separation between quantum Lovász number and entanglement-assisted
zero-error classical capacity*, arXiv:1608.04508v3, 18 January 2018](https://arxiv.org/pdf/1608.04508v3#page=10),
§V p. 10, final paragraph, pose the classical graph question on
the regularized Schrijver number. It is distinct from their
question on entanglement-assisted capacity.

Toby Cubitt, Laura Mančinska, David Roberson, Simone Severini,
Dan Stahlke and Andreas Winter,
[*Bounds on entanglement assisted source-channel coding via the
Lovasz theta number and its variants*, arXiv:1310.7120v3, 7 August 2014](https://arxiv.org/pdf/1310.7120v3),
§III Definition 5 (16)–(17), Appendix A Lemmas 18–19,
Corollary 24 and Theorem 25, give the complement conventions,
vertex-transitive identities, failures of multiplicativity on
powers and Schrijver multiplicativity under the disjunctive
product. Our proof includes the steps for the examples used
here.

## Completely positive tests

Etienne de Klerk and Dmitrii V. Pasechnik,
[*Approximation of the Stability Number of a Graph via Copositive
Programming*](https://doi.org/10.1137/S1052623401383248),
SIAM Journal on Optimization **12** (2002), 875–892, Theorem 2.2,
(3)–(4), p. 878, give the completely positive formulation of
independence used at the endpoint of the
[contraction tests](manuscripts/contractions.md). Checked in
[this copy](https://web.mit.edu/~a_a_a/Public/Publications/refs_for_seb_blog/DeKlerk_Pasechnik_stable_set_sos.pdf).

Andries E. Brouwer and Willem H. Haemers,
[*Spectra of graphs*, 1 February 2011](https://aeb.win.tue.nl/2WF02/spectra.pdf),
§3.7, p. 43, example after Proposition 3.7.1, give the spectrum
and rank-seven capacity bound for the complement of the Schläfli
graph used in the examples.

## Values of capacity

Nitay Lavi and Igal Sason, [*Advances in the Shannon Capacity of
Graphs*, arXiv:2509.24600v3, 27 January 2026](https://arxiv.org/pdf/2509.24600v3#page=44),
§8, item 1, ask whether a graph can have rational nonintegral
capacity. The article was published in [AIMS Mathematics (2026)](https://doi.org/10.3934/math.2026111).
See the [algebraic construction](manuscripts/algebraic-values.md),
which answers that question affirmatively.

Julius A. Zeiss, [*Hedetniemi's conjecture for Shannon OR-capacity:
counterexamples and asymptotic separation*, arXiv:2610.41977v1,
30 October 2026](https://arxiv.org/pdf/2610.41977v1#page=26),
Appendix E, Lemma E.1 and Proposition E.2, gives the binary
orthogonality graphs and their capacities and uses interpolation
for the dimension-eight pair. We use the complementary graph
convention and give the verifications needed for the polynomial
formula.

## Minimal spectral points

The [minimal spectrum and joint substitutions](manuscripts/minimal-spectrum.md)
use the following results and comparisons.

- Jeroen Zuiddam, [*The asymptotic spectrum of graphs and the Shannon
  capacity*, arXiv:1807.00169v2, 26 September 2019](https://arxiv.org/pdf/1807.00169v2),
  Theorem 1.1(ii), gives the spectral minimum for capacity.
- Péter Vrana, [*Probabilistic refinement of the asymptotic spectrum
  of graphs*, arXiv:1903.01857v1, 5 March 2019](https://arxiv.org/pdf/1903.01857v1),
  Theorem 1.1, Propositions 4.3 and 4.4 and Definition 4.6, gives
  the probabilistic refinement, the join identity, the lexicographic
  chain rule equivalence and the complementary function.
- Tobias Fritz, [*A unified construction of semiring-homomorphic
  graph invariants*, arXiv:1901.01090v3, 26 July 2020](https://arxiv.org/pdf/1901.01090v3),
  Proposition 4.13 and Problems 6.8 and 6.10, records results and
  questions on blowups and lexicographic products in the complementary
  convention. Problem 6.10 is attributed to Roberson.
- Igal Sason, [*Shannon Capacity and Related Graph Invariants for
  Lexicographic Products*, Entropy 28(9), 994 (2026)](https://doi.org/10.3390/e28090994),
  §5 Theorem 6, Proposition 3 and Theorem 7, proves supermultiplicativity
  of Shannon capacity for lexicographic products, with strict examples.
  This is nearby prior work on $`\Theta`$ itself; it is distinct from
  multiplicativity of minimal spectral points.
- Matěj Kripner, Václav Rozhoň, Robert Šámal, Martin Šindelář and
  Adrián Zámečník, [*A finite-delay code for lexicographic graph
  products*, v1, 15 October 2026](https://hexagonmath.org/2610.00268v1),
  [Proposition 4.1 and Theorem 4.2](https://hub.valency.io/works/W_ej6ja5wf_v1),
  prove the coding equality with an additional factor. The source
  reports substantial AI authorship and partial human understanding.
  We include the two-factor argument used here.
- Sharareh Alipour, Amin Gohari and Mehrshad Taziki, [*On the Ratio
  of Shannon Numbers of Graphs*, arXiv:2307.06155v5,
  9 December 2024](https://arxiv.org/pdf/2307.06155v5),
  equation (12), §4.1 final paragraph and §4.2 Theorem 5,
  define the relative fractional independence number, ask about
  nontrivial maximizers of capacity ratios and prove the transitive
  formula for independence ratios.
- Gökhan Mergen, [*Disproof of Edge-Union Subadditivity for
  Complementary Graph Entropy and Witsenhausen's Zero-Error Rate*,
  6 December 2026](https://www.gokhanmergen.com/agentic-information-theory/papers/graph-entropy-subadditivity-disproof.html),
  abstract and [§III Theorem 1, p. 9](https://www.gokhanmergen.com/agentic-information-theory/papers/graph-entropy-subadditivity-disproof.pdf#page=9),
  gives the rank-eleven
  upper bound for the disjunctive cube of a pentagon. The page
  credits AI agents under the author's direction. We give a direct
  verification of the bound needed here.

## Ordered matrices

The [disjunctive-power and ratio bounds](manuscripts/ordered-rank.md)
use the preceding spectral results. For conventions and comparisons
we use the following sources.

- David de Boer, Pjotr Buys and Jeroen Zuiddam,
  [*The asymptotic spectrum distance, graph limits, and the Shannon
  capacity*, arXiv:2404.16763v2, 13 June 2026](https://arxiv.org/pdf/2404.16763v2#page=5),
  §1.2, define the fraction graphs $`E_{p/q}`$.
- Boris Bukh and Christopher Cox, [*On a fractional version of
  Haemers' bound*, arXiv:1802.00476v2, 13 December 2018](https://arxiv.org/pdf/1802.00476v2),
  §1, Theorem 3 and Proposition 4, give the fractional fitting
  rank product theorem and the fractional value $`m/2`$ for
  odd cycles of length $`m\ge5`$.
- Andrew D. King, [*Hitting all maximum cliques with a stable set
  using lopsided independent transversals*, arXiv:0911.1741v4,
  10 March 2010](https://arxiv.org/pdf/0911.1741v4#page=3),
  §2 Lemma 6, states Hajnal's clique intersection inequality.
  We include the weighted argument used here.

## Mycielski construction

The [Mycielski results](manuscripts/mycielski.md) use the
following references, with complement taken when moving from
distinguishability graphs to confusability graphs.

- Bence Csonka and Gábor Simonyi,
  [*Shannon capacity, Lovász theta number and the Mycielski
  construction*, arXiv:2312.09224v1, 14 December 2023](https://arxiv.org/pdf/2312.09224v1),
  §1 Definition 3 and Theorem 1, §2 Lemmas 3 and 5 and
  proof of Theorem 1, give the
  construction and strict growth under finite attainment.
  See also §4.3 and [§5 questions 4 and 5](https://arxiv.org/pdf/2312.09224v1#page=27)
  on strict growth and spectral points. The published article is in
  [IEEE Transactions on Information Theory](https://doi.org/10.1109/TIT.2024.3394775).
- [Lavi and Sason, cited above](https://arxiv.org/pdf/2509.24600v3#page=31),
  Theorem 5.2 and §8 item 2, supply a family of nonattaining
  graphs and ask about strict growth without finite attainment.
- [Vrana](https://arxiv.org/pdf/1903.01857v1), Theorems 1.1
  and 1.2 and the interpolation formula following them,
  give convexity of logarithmic probabilistic refinements.
  See also [Zuiddam](https://arxiv.org/pdf/1807.00169v2#page=3),
  §1, for the Lovász spectral point. Both sources are listed
  under [minimal spectral points](#minimal-spectral-points).

The [general layer argument](manuscripts/mycielski-layers.md)
uses also the following comparisons.

- Bence Csonka, [*The Fractional Haemers Bound of the
  Mycielski Construction*, arXiv:2507.09811v2,
  21 July 2026](https://arxiv.org/pdf/2507.09811v2),
  §1, Definition 2, Theorems 1 and 2 and
  [the conjecture on p. 6](https://arxiv.org/pdf/2507.09811v2#page=6),
  proves the upper bound and equality for cliques in the
  complementary convention. The question about arbitrary
  spectral points appears on pp. 3–4.
- Claude Tardif, [*Fractional chromatic numbers of cones
  over graphs*, Journal of Graph Theory 38 (2001),
  87–94](https://doi.org/10.1002/jgt.1025), gives the fractional
  chromatic formula. We use the statement as recorded in
  [Csonka §1, p. 3](https://arxiv.org/pdf/2507.09811v2#page=3)
  and include the calculation needed for the example.
- [Vrana as above](https://arxiv.org/pdf/1903.01857v1),
  Corollary 3.11 and Proposition 4.3 on joins, §5 definition
  of corner entropy, the identity before Lemma 5.3 and
  Theorem 5.10 on convex corners. For fractional Haemers
  multiplicativity see [Bukh and Cox](#ordered-matrices).
- Yinan Li and Jeroen Zuiddam, [*Quantum asymptotic spectra of
  graphs and non-commutative graphs, and quantum Shannon capacities*,
  arXiv:1810.00744v3, 18 October 2020](https://arxiv.org/pdf/1810.00744v3),
  §2 equation (13), Theorem 22 and Proposition 24, define
  projective rank and establish the spectral point and its
  real and complex versions.

## Categorical products

Gábor Simonyi, [*Shannon capacity and the categorical product*](https://www.renyi.hu/~simonyi/shedextrev.pdf#page=9),
Theorem 4 in the linked author version, shows that failure
of the minimum law for Shannon OR-capacity implies failure for
some spectral point on the same pair. Julius A. Zeiss,
[*Hedetniemi's conjecture for Shannon OR-capacity*, arXiv:2610.41977v1](https://arxiv.org/pdf/2610.41977v1#page=3),
Theorems 1 and 4, gives counterexamples for OR-capacity
and for interpolated spectral points. The
[fixed-field product argument](manuscripts/categorical.md)
uses the distinguishability convention in these sources.

The [compression argument](manuscripts/categorical-slots.md#compressing-a-block-matrix)
uses a self-contained transcendence-degree count. For comparison
with matrix blowups see Gábor Ivanyos, Youming Qiao and
K. V. Subrahmanyam, [*Constructive non-commutative rank computation
is in deterministic polynomial time*, arXiv:1512.03531v6](https://arxiv.org/pdf/1512.03531v6#page=7),
§1 and Theorem 1.5.
