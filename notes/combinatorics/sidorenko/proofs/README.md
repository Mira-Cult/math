# Proof collection

These manuscripts give complete arguments for the results not presented in full in the accompanying paper. The paper contains the explicit characteristic-two construction and deterministic host proof. The first group below establishes the lower bound on the minimum pair. Later groups record an alternate upper-bound proof route, limits of one construction method, and scoped results for the still-open fixed ten-vertex graph.

## Minimum-order lower bound and small Sidorenko graphs

- [Sidorenko's inequality for a side of size at most four](side-four-sidorenko.md). A direct biregular-kernel proof covers every bipartite graph with one side of size at most four, plus the stated nearly universal-neighbor cases.
- [A block-tree Sidorenko criterion](block-tree-sidorenko.md). Gluing probability laws on a tree of subsets gives a general sufficient condition, including tree-arrangeability and universal-vertex cases.
- [Two smaller radial incidence graphs](smaller-reflection.md). Reflection and weighted Cauchy–Schwarz prove the square-pyramid radial graph on 10 vertices and 16 edges and the triangular-bipyramid radial graph on 11 vertices and 18 edges are Sidorenko.
- [The five-by-five reduction](five-by-five-reduction.md). Every bipartite graph with at most ten vertices is Sidorenko except $`K_{5,5}\setminus C_{10}`$ and that graph with one rung removed. The proof includes two analytic residual cases and an exact symmetry-reduced census. The corresponding checker is [`verify_five_by_five.py`](../code/verify_five_by_five.py).

Together these arguments give the lower bound $`(10,14)`$ for the least non-Sidorenko size pair. They do not decide either ten-vertex survivor or classify eleven-vertex graphs.

## A second proof route for the twelve-vertex construction

The paper proves the $`(12,20)`$ upper bound directly by a characteristic-two affine construction. The following three manuscripts retain a distinct route through odd-characteristic rank layers. This route proves existence after establishing a uniform parity limit for every active incidence set.

- [Conditional activation and pinning argument](twelve-activation.md). Given the stated rank-layer limit, stable-color pinning makes the leading all-square coefficient negative and transfers the violation to a symmetric rational kernel and a finite simple host.
- [Entropy control of singular configurations](twelve-entropy.md). A finite integer certificate combines conditional mutual information with local rank-layer estimates to bound the total singular mass uniformly over all active sets.
- [The transverse parity limit](twelve-transverse.md). After controlling singular configurations, determinant-character correlations force the square factors and establish the rank-layer limit needed by the activation proof.
- [Host-order comparison](host-order-comparison.md). This compares the rank and finite-host scales in the rank-layer route with the explicit sizes in the paper. The main numerical theorem is stated and proved in the paper.

The alternate route uses named local estimates from OpenAI's 2026 paper. Its sources and the exact dependency locators are in [References](../REFERENCES.md). It is not needed for the characteristic-two proof.

## Limits of centered square-sign methods

- [Small-order support limitation](centered-method-limit.md). Under full conditional centering, independent incidence marks, coefficient $`+1`$ on square labels and codegree at most two on both sides, the only surviving supports through eleven vertices are the cube and two radial incidence graphs. Each has nonnegative aggregate correction. No support on twelve vertices with fewer than twenty edges survives.
- [Supports at twelve vertices and twenty edges](centered-method-12-20.md). Under the same method hypotheses, exactly three support graphs occur. Reflection Gram identities make two types nonnegative. Only the twelve-vertex activation graph can have a negative aggregate by this method.

These are restrictions on a specified expansion, not an unrestricted lower bound on counterexample size.

## Sign models and obstructions for the fixed graph

- [Elementary affine realization of the sign model](affine-sign-realization.md). A characteristic-two parity identity transfers a strict violation of the specified Peng–Wu finite sign model to a finite kernel for incidence graphs of maximum degree three and point codegree at most two, including the fixed ten-vertex graph.
- [A multi-coordinate sign-model bound](multicoordinate-sign-model.md). A sufficient bound on the conditional mean number of simultaneously active coordinate subsets implies positivity for the Peng–Wu sign model on the fixed graph and cyclic triple ladders of length at least five.
- [Signed partial matchings and lifted squares](matching-sign.md). Extends the sign realization to noncommuting matching actions and gives a finite transfer criterion with sufficient classes that allow arbitrarily many labels.
- [Failure of an unrestricted fifth-power four-cycle comparison](skew-three-four-cycle-obstruction.md). An explicit rational kernel violates $`t(H_0,W)\ge t(C_4,W)^5`$ while still having $`t(H_0,W)>1`$. It is not a Sidorenko counterexample.
- [A necessary negative-quadratic obstruction](negative-quadratic-obstruction.md). Any genuine violation must satisfy the stated negative-quadratic condition on the contrast matrix.
- [A realized gap in neighbor-entropy tests](neighbor-entropy-gap.md). Biregular Cayley kernels show that two sufficient conditions obtained from the three-neighbor entropy theorem can fail. This is not a counterexample to Sidorenko's inequality.

## Entropy and operator inequalities

- [A three-neighbor entropy inequality](three-neighbor-entropy.md). For nonnegative rectangular kernels of finite third moment, the operator norm with exponent $`77/5`$ is bounded by the fixed graph density. The bounded-kernel consequence has exponent $`77/5`$, below the target $`15`$.
- [A global four-cycle entropy bound](four-cycle-entropy.md). Gives a universal lower estimate for the fixed graph density in terms of the four-cycle density.
- [A stronger two-square entropy bound](two-square-entropy.md). Uses two squares sharing an edge to improve the global bound.
- [A global operator entropy bound](star-entropy.md). Establishes the operator inequality $`t(H_0,G)\,\mathbb E G^3\ge \|G\|_{L^{3/2}\to L^3}^{18}`$ without a degree or rank restriction.
- [Weighted square extensions](tilted-square.md). Bounds row-pair quantities under weighted laws and derives operator consequences.
- [Two laws for extending a square](square-extension.md). Provides two entropy constructions that feed the stronger density exponents.
- [A global density bound with exponent sixteen](exponent-sixteen.md). Proves $`t(H_0,G)\ge (\mathbb E G)^{16}`$ for nonnegative rectangular kernels under the stated finite-moment hypotheses.
- [Four entropy constructions with exponent $`110/7`$](exponent-110-over-seven.md). Combines four source laws to obtain a density bound stronger than the preceding exponent-sixteen result.
- [Four-cycle comparison for square-free biregular hosts](c4-free-biregular-comparison.md). A trace comparison gives the Sidorenko bound for the specified finite biregular hosts with no four-cycle.
- [Random unions of Latin-square colors](random-latin-four-cycle.md). Proves a four-cycle comparison uniformly over the Latin-square family in the theorem.

## Moment and local stability results

All moment estimates in this section concern mean-one biregular kernels near the constant kernel. The displayed $`x`$ is the excess $`t(C_4,W)-1`$. They do not establish the unrestricted fixed-graph inequality.

- [A cubic-moment neighborhood](cubic-moment-local.md). Gives $`t(H_0,W)\ge 1+(5-o(1))x`$ as $`\mathbb E W^3\to1`$, for arbitrary rank and contrast.
- [Extension to bounded third moment](bounded-cubic-moment.md). Gives the same leading coefficient as $`x\to0`$ under each fixed upper bound on $`\mathbb E W^3`$.
- [Quantitative cubic estimate](quantitative-cubic.md). Supplies the initial explicit error rate for the local leading-coefficient bound.
- [Quantitative cubic estimate with exponent $`1/15`$](quantitative-cubic-15.md). Sharpens one quantitative input used by later moment estimates.
- [The $`M`$-dependent cubic estimate](rootM2.md). Gives a moment-dependent tail estimate used by the subcubic hierarchy.
- [A subcubic range from two local normalizations](fourteen.md). Covers each fixed $`0<\delta<1/14`$ under $`\mathbb E W^{3-\delta}\le M_0`$.
- [Local normalization below a subcubic threshold](subcubic-moment-local.md). Establishes the first arbitrary-rank subcubic-moment range while permitting an infinite third moment.
- [The one-sixth subcubic range](subcubic-moment-sixth.md). Proves the leading coefficient five for each fixed $`0<\delta<1/6`$.
- [Exceptional-row control below two elevenths](subcubic-moment-two-elevenths.md). Extends the previous range to $`0<\delta<2/11`$.
- [A moment bound above $`11/4`$](subcubic-moment-quarter.md). Covers each fixed $`0<\delta<1/4`$ with an explicit error exponent.
- [A subcubic range including moment $`14/5`$](subcubic-moment-34-167.md). Covers each fixed $`0<\delta<34/167`$.
- [A larger subcubic range](subcubic-moment-31.md). Covers each fixed $`0<\delta<1/31`$ in the corresponding bounded-moment setting.
- [The strongest moment range above $`41/15`$](subcubic-moment-four-fifteenths.md). Covers each fixed $`0<\delta<4/15`$. Equivalently, after interpolation from mean one, it applies whenever a fixed $`p>41/15`$ moment is bounded.
- [A bounded ten-thirds-moment estimate](moment-local-ten-thirds.md). Gives a small-four-cycle-excess condition at fixed moment order $`10/3`$ without a rank or contrast hypothesis.

## Contrast, transitivity and rank-specific results

- [A one-third contrast exponent](contrast-third.md), [three-eighths contrast](contrast-three-eighths.md), and [two-fifths contrast](contrast-two-fifths.md). These give successive sufficient small-contrast conditions for bounded mean-one biregular kernels of arbitrary rank.
- [Localized contrast transfer](localized-contrast.md). Improves the required contrast exponent by localizing the fifth-trace argument.
- [Earlier transitive-host estimates](transitive.md) and a [linear contrast criterion](transitive-linear.md). These cover kernels whose positive entries form a transitive orbit, with a row-and-column-transitive variant in the earlier theorem.
- [A rank-two four-cycle comparison](rank-two-four-cycle.md). Enumerates all edge subsets and proves the resulting exact polynomial comparison at rank two.
- [A rank-six case](rank-six-sidorenko.md). Establishes the fixed graph inequality for the rank-six kernel class by exact scalar reductions and estimates.
- [A local small-four-cycle-excess estimate at fixed rank](rank-local-small-c4.md). Gives a finite subset decomposition and a local bound for each fixed rank.
- [An elementary sparse-host collapse bound](sparse-host-collapse.md). For a bipartite simple host with part sizes $`n_X,n_Y`$ and density $`p`$, proves $`t_{\rm bip}(H_0,G)\ge p^5\max(n_X^{-4},n_Y^{-4})`$. In particular it yields Sidorenko's inequality when $`p\le \min(n_X,n_Y)^{-2/5}`$.

These statements are mutually scoped estimates. No general implication from their hypotheses to all graphons is asserted.
