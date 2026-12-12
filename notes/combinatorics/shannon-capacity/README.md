# Shannon capacity of the seven-cycle

**Mira Cult**

This collection records a strict lower bound for the Shannon capacity of the seven-cycle, several general results about graph-capacity bounds and strong products, and constructions realizing many algebraic numbers as graph capacities. The exact capacity of the seven-cycle remains unknown.

[Read the paper on the 300-coordinate construction (PDF)](paper/paper.pdf) · [Editable paper source](paper/paper.tex) · [Finite checker and inputs](code/README.md) · [References](references.md)

## Scope and status

For a finite graph $`G`$, let $`G^{\boxtimes n}`$ be its $`n`$-fold strong power, let $`\alpha(G^{\boxtimes n})`$ be its independence number, and put

```math
\Theta(G)=\sup_{n\ge1}\alpha(G^{\boxtimes n})^{1/n}.
```

We use the confusability convention: equal or adjacent letters can be confused. The graph $`C_7`$ is the cycle on seven letters. Lovász's theta bound gives

```math
\Theta(C_7)\le \vartheta(C_7)=\frac{7\cos(\pi/7)}{1+\cos(\pi/7)}\approx3.317667.
```

The paper proves the strict lower bound

```math
\Theta(C_7)>3.258849407268533348890148094957.
```

Buys, Polak and Zuiddam's 2026 paper/preprint, v1, gives the lower bound $`3.258805369885\ldots`$ from an independent set in $`C_7^{\boxtimes200}`$ ([Theorem 1 and §3](https://arxiv.org/html/2607.29681v1)). A later source revision in their Lean repository states the stronger lower bound $`3.258827985920007`$ and connects it to an independent set in $`C_7^{\boxtimes500}`$ ([pinned theorem source](https://github.com/spectra-research/shannon-capacity-lean/blob/aa21eeb12b75b0413d3fa9fb4208b5d0bf2c4d65/ShannonBounds/Main.lean), [certificate bridge](https://github.com/spectra-research/shannon-capacity-lean/blob/aa21eeb12b75b0413d3fa9fb4208b5d0bf2c4d65/ShannonBounds/CapCertC7.lean)). The strongest publicly posted C7 certificate located for this audit is Sparks's exact 700-coordinate X002 witness, which gives $`\Theta(C_7)>3.258840746644975107662540776574`$ ([pinned update](https://github.com/zpsparks2026/falsifai-c7-shannon-capacity/tree/1445683bc145445cfd1bcb7753782479565e2a9e/updates/2026-12-07); certificate SHA-256 `e50245bf8d594265c91cc90c134feca20cec0a47618e0d6f308c0d1d8c73fcf1`). Its upstream page marks second-party confirmation as pending. The bound proved here improves both that certificate and the BPZ paper/preprint and Lean-source bounds. These artifacts are separate from the construction here; the Lean artifact was not rebuilt or audited for dependencies, axioms or generated-code trust as part of this note.

The new strict inequality comes from a finite certificate together with an asymptotic filling and counting argument. The exact value of $`\Theta(C_7)`$ and a matching all-blocklength upper bound remain open. The finite certificate does not establish an upper bound, and the additional matrix bounds below do not close the gap to $`\vartheta(C_7)`$.

## The 300-coordinate construction

The paper builds a system of partial words and separated rectangles of total length 300. Some coordinates remain free, and marks record where the two blocks of a rectangle can request joint fillings. Reserved anchor positions allow marks in different blocks to share those fillings. Two filling lemmas and a weighted counting argument turn the finite construction into the strict asymptotic lower bound above.

The exact rational checks use five pinned numerical inputs and the included arrays in `code/`. The verifier reconstructs the comparison integer from the pinned X002 input, checks the physical five-coordinate factors and side codes, expands the rectangle templates, verifies the joint fillings, and checks the anchor and target inequalities with downward-rounded rational weights. The decisive printed values are

```text
Base length 300
Unmarked left surplus in 10^-45 units, floored 70671277190526544
Strict lower endpoint 3.258849407268533348890148094957
```

The positive floored surplus establishes a strict rational inequality in the finite counting argument. The capacity conclusion also uses the paper's filling lemmas and proof that the reservation schedule can be repeated. The checker verifies the finite separation and weight calculations; it is not a formal proof and does not audit the upstream Lean development. The [code guide](code/README.md) gives exact commands, input hashes, data attributions, and the role of each file. The numerical inputs and their upstream sources are cited in [References](references.md#rectangle-inputs).

## Stronger bounds and limits of semidefinite tests

### Schrijver and Lovász numbers

[A constant-factor comparison on strong powers](manuscripts/schrijver.md) proves that for every fixed finite graph $`G`$ and positive vertex weights $`w`$, some $`c(G,w)>0`$ satisfies

```math
c(G,w)\,\vartheta(G,w)^n
\le \vartheta'(G^{\boxtimes n},w^{\otimes n})
\le \vartheta(G^{\boxtimes n},w^{\otimes n})
=\vartheta(G,w)^n
\qquad(n\ge1).
```

Thus the regularized Schrijver number has the same exponential rate as the Lovász number, including for fixed product weights. A sharper empirical-type estimate compares both programs, uniformly over types, to the same variational exponent with a polynomial loss. The manuscript also gives a six-bit graph with a persistent one-copy gap and shows that the ratio on strong powers can stay bounded away from one; disjunctive powers make the gap arbitrarily large. A dual comparison treats the Szegedy number on disjunctive powers. This resolves the classical-graph regularization question posed by Wang and Duan, §V, while leaving the Shannon-capacity question open ([references](references.md#schrijver-numbers)).

### Complete positivity and coordinate tests

[Completely positive tests on strong powers](manuscripts/contractions.md) strengthens the Schrijver program by requiring complete positivity after retaining selected coordinates, using coordinate-dependent tests, or applying certified nonnegative row maps. For every fixed graph, the manuscript gives lower bounds for all three test optima and proves that sublinear numbers of retained coordinates preserve the Lovász exponential rate. It characterizes when a positive fraction of coordinates suffices through the fractional clique-cover number and Shannon capacity of the support of a one-letter theta optimizer. For every odd cycle of length at least five, the first test retains the Lovász rate on a positive fraction of coordinates.

[Quadratic interpolation tests](manuscripts/interpolation.md) adds global quadratic inequalities that interpolate between orthogonality and entrywise nonnegativity. On every finite graph the resulting optimum is strictly below the Schrijver number when the independence number is smaller, in particular on every strong power of $`C_7`$. On strong powers its exponential rate remains the Lovász rate up to a graph-dependent constant factor, and the relative improvement decays exponentially. The manuscript also proves persistence of the coordinate tests under these inequalities and shows that an expanded family of tests recovers the exact independence number. These refinements constrain proposed upper-bound methods; they do not provide a sharper all-blocklength bound for $`C_7`$.

### Tests at prescribed letter frequencies

[Completely positive tests on types](manuscripts/type-tests.md) gives the sharp odd-cycle threshold for equality between the Lovász exponent and the fractional clique-cover exponent on empirical types. For $`m\ge3`$, put $`c_k=\cos(\pi/k)`$, $`a_k=c_k^k/(1+c_k^k)`$ and $`g_b(a)=b((1+1/b)^a-1)`$. Then

```math
\tau_2=2,\qquad
\tau_m=m+\max_{3\le k\le m}g_{m-k+1}(a_k)
=m+\frac12-\frac{(\pi+1)^2}{8m}+O(m^{-2}).
```

For $`C_7`$ it is $`2+2^{1/9}`$. Above the threshold, a positive fraction of coordinates suffices uniformly over all types whose Lovász rate exceeds that threshold. At the threshold, whether the independence exponent reaches the upper exponents remains open.

[The weighted endpoint argument](manuscripts/type-endpoint.md) reduces equality at the seven-cycle threshold to one rational type, equivalently to one right derivative of a weighted capacity. Within the specified family of contact types, equality for any one choice forces an entropy lower bound for every type. The same manuscript shows a strict weighted gain over every fixed regular code language that has a plateau at zero weight.

[Information across cuts](manuscripts/type-information.md) gives a necessary condition for a code family to attain that entropy bound. Under the stated relative-entropy and endpoint-frequency hypotheses, the information density across a typical cut tends to infinity in probability, in every coordinate order. The two sides of a typical cut become asymptotically distinguishable from independent samples. The result also excludes a positive average fraction of cuts at which one state carries positive probability, even for nondeterministic layered automata that vary with block length.

[Conditional laws and the theta body](manuscripts/type-face.md) refines the same endpoint condition after revealing labels outside selected coordinate blocks. A maximizing one-letter law is unique, and every conditional one-letter marginal is forced to that law. At every higher block length the maximizing face has the full affine hull permitted by those one-letter equations. Thus one-letter uniqueness does not determine the joint distribution of a block.

### Other upper-bound families

[Schatten bounds](manuscripts/schatten.md) evaluates a family of Schatten-norm upper bounds on cycles and graphs mapping to the pentagon. The value is the fractional clique-cover number for every exponent $`p>0`$, including $`0<p<1`$. On $`C_7`$ every strong-power root in this family is $`7/2`$, above the Lovász number, so this family does not improve the known upper bound.

[Coordinate-symmetric inertia and fitting-rank bounds](manuscripts/inertia.md) have exact exponential base $`q/2^{(q-1)/q}`$ on odd cycles $`C_q`$, when the certificate is required to commute with all coordinate permutations. This is larger than $`q/2`$ for these cycles. [Unrestricted block inertia](manuscripts/weighted-inertia.md) reaches the fractional clique-cover rate $`q/2`$ for odd cycles and more generally for graphs mapping to $`C_5`$, even when arbitrary matrix block sizes are allowed. On $`C_7`$ that rate is $`7/2`$, still above the Lovász value.

## Tensor-rank approaches

[Tensor powers with diagonal restrictions](manuscripts/tensor-rank.md) characterizes which supports can occur under repeated diagonal restrictions and gives the exact regularized minimum of geometric, partition and slice rank in this class. The support condition can be tested at length $`\binom{k}{2}`$, and this test length is sharp on $`C_7`$. In this class the optimal exponential base is $`7/2`$ in every field, even when tensor order varies with block length. A separate witness-only support has geometric-rank rate seven. [Concentration around one confusable center](manuscripts/centered-tensors.md) treats tensors whose nonzero entries lie within total Hamming distance $`o(nk)`$ of a common confusable center. For graphs mapping to the pentagon, it proves the optimal asymptotic rank rate equals the fractional clique-cover number as the tensor order tends to infinity. The resulting rate is $`7/2`$ for $`C_7`$. [A single tensor-product test](manuscripts/degree-method.md) gives the same lower rate for products on $`C_7`$ of order $`k=o(n^{2/3})`$, using a diagonal test only at the target length. These results constrain this family of tensor-rank arguments; they do not resolve the capacity upper bound.

## Weighted fillings, spectra and graph products

[Joint filling in weighted strong powers](manuscripts/stationary-transfer.md) develops a variational lower bound for partial codes in any finite weighted confusability graph. For fixed finite scheduling data, it computes the best exponent of the stationary counting argument and gives a convex dual in logarithmic variables. It also optimizes the joint law of scheduling choices, bounds how many policies are needed, and identifies when finite-depth deterministic policies attain the unrestricted supremum. The 300-coordinate seven-cycle argument is a specialization.

[Minimal spectral points and joint substitutions](manuscripts/minimal-spectrum.md) characterizes the closure of the minimal graph-spectrum points through normalized capacity ratios or disjoint-union increments. It proves multiplicativity of every minimal point under lexicographic products, develops simultaneous norm selection for families of weighted graphs, and treats arbitrary local slot lists. It also recovers derivatives of capacities of weighted disjoint unions from strong-product data with a sharp convergence rate. The seven-cycle calculation identifies one such derivative with its Lovász value; it does not identify $`\Theta(C_7)`$.

[Exact capacity ratios and disjunctive powers](manuscripts/ordered-rank.md) determines strong-product capacity ratios and disjunctive-power growth rates for cycles and their complements. For every $`m\ge4`$, the supremum ratio for $`C_m`$ is $`m/2`$, the ratio for its complement is $`m/\lfloor m/2\rfloor`$, and the disjunctive capacity rates are $`\lfloor m/2\rfloor`$ and $`2`$, respectively. For $`C_7`$, the ratio supremum is $`7/2`$, and the explicit factor $`K=(\overline C_7)^{\vee256}`$ already gives a ratio greater than the Lovász number. These are results about auxiliary factors and a different graph product, not new bounds on $`\Theta(C_7)`$ itself.

## Algebraic capacities and Mycielski graphs

[Algebraic values of Shannon capacity](manuscripts/algebraic-values.md) constructs a connected regular graph with capacity $`\gamma+m`$ for every real algebraic $`\gamma`$ and every sufficiently large integer $`m`$. The rational construction realizes every sufficiently large rational with a prescribed denominator; one explicit example has capacity $`1760/3`$ on 5,920 vertices. The power construction realizes every sufficiently large $`\gamma^k`$ for every algebraic $`\gamma>1`$, with connected regular witnesses and strict inequality $`\alpha(G^{\boxtimes n})<\Theta(G)^n`$ at every finite power. For each fixed constructed graph, the finite-power independence numbers have an asymptotic $`c_G n^{-1/2}\Theta(G)^n`$ with $`c_G>0`$. The graph order is $`2\gamma^k+\exp(O_\gamma(\sqrt{k}))`$ under connectedness and regularity, with the leading constant two optimal. Within the polynomial family on the fixed 32-vertex pair, nonintegral powers require surplus at least $`\exp(\Omega_\gamma(\sqrt{k}))`$, and fixing the minimizing argument forces an exponential surplus. The manuscript also treats large integer multiples, simultaneous minimization for finite polynomial combinations, and a reduction that replaces any graph of surplus $`s=|V(G)|-\Theta(G)`$ by a graph of order at most $`2s`$ after removing an integer capacity contribution. These constructions answer affirmatively the question whether a graph can have nonintegral rational capacity. Applying the theorem to the Lovász value of $`C_7`$ realizes its algebraic translates and powers as capacities of other graphs; it says nothing about the capacity of $`C_7`$.

[Mycielski constructions and spectral points](manuscripts/mycielski.md) give a continuum of counterexamples to the proposed spectral inclusion, all using the same two input graphs. The manuscript also proves strict capacity growth for a class including every polynomial graph from the algebraic-capacity construction, even when the capacity is not attained at finite block length. [Arbitrary Mycielski layers](manuscripts/mycielski-layers.md) proves Csonka's formula $`\bar h_{\mathbb F}(J_r(G))=B_r(\bar h_{\mathbb F}(G))`$ for fractional Haemers over every field and every layer count, where $`B_r(t)=t+1/\sum_{j=0}^{r-1}(t-1)^j`$. Every spectral point satisfies the matching upper bound. One spectral point separates the same two graphs for every $`r\ge2`$, with different exponential rates of excess over the common input value.

## Categorical products and complementary Haemers bounds

[Categorical products](manuscripts/categorical.md) proves a minimum law for the complementary fractional Haemers parameter over any field on vertex-transitive graphs and on classes closed under the listed graph operations. The 64-vertex graph in [the frame obstruction](manuscripts/frame-obstruction.md) satisfies $`T(H)>3=\tau(H)=\sup_{Z\text{ vertex-transitive},\,Z\to H}T(Z)`$ over every field, with a gap bounded away from zero uniformly over fields. Thus the auxiliary local inequality fails at the true parameter value. Its gap is unbounded after lexicographic substitution. This obstructs that proof method and does not refute the minimum law itself.

[One-sided product bounds](manuscripts/categorical-slots.md) proves the minimum law when one factor is complete, and for a larger class described by complementary representations. It also gives a quantitative strict inequality for the complement of $`C_7`$ paired with the 64-vertex graph. The general fixed-field minimum law remains open. [The 64-vertex frame obstruction](manuscripts/frame-obstruction.md) contains the construction and its separation argument.

## Reproducibility and references

The finite checker uses Python 3.11 or later and only the standard library. Run it from the [`code/`](code/README.md) directory with a temporary directory for the five pinned numerical inputs. The first command fetches missing data at an exact public revision and verifies their SHA-256 hashes. The second runs offline. Do not interpret this finite replay as a formal verification or as a proof of the asymptotic argument by itself.

The external results, theorem locators, and third-party data attributions are collected in [References](references.md). In particular, the X002 seed and certificates retain their original attributions and file-specific terms.

*AI acknowledgment.* Mira guided this work. OpenAI GPT-6 models using Codex developed the mathematical arguments and wrote the paper.
