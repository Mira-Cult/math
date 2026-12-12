# Union-closed families

**Mira Cult** · 12 December 2026

## Main quantitative result

For a finite union-closed family $`\mathcal F`$ with nonempty union, let
```math
a(\mathcal F)=\max_{x\in\bigcup\mathcal F}
\frac{|\{A\in\mathcal F:x\in A\}|}{|\mathcal F|}.
```

**Theorem.** Every such family satisfies $`a(\mathcal F)>0.4010002`$.

The complete proof is in the accompanying [paper PDF](paper/paper.pdf) and
[editable TeX source](paper/paper.tex). It combines a resampling argument
with variable signal strength and a four-orientation entropy inequality. The
finite inequalities used in the argument are checked by the included integer
programs. The paper gives the mathematical reduction from those inequalities
to the family-wide bound.

The sharp value $`1/2`$ remains open. The theorem improves the universal lower
bound for the maximum point frequency. A separate structural question concerns
families near the infimum.

## The conjecture

The union-closed sets conjecture asks whether every finite family $`\mathcal F`$
of distinct finite sets with nonempty union, satisfying
$`A\cup B\in\mathcal F`$ for all $`A,B\in\mathcal F`$ and containing the
empty set, has $`a(\mathcal F)\ge1/2`$. Equivalently, for families that omit
the empty set, the conjecture asks for $`a(\mathcal F)>1/2`$. To see the
equivalence, adjoining the empty row leaves every incidence count unchanged
and increases the denominator by one. If the row-free family has $`m`$ rows
and a point occurs $`t`$ times, then $`t>m/2`$ is equivalent, for integer
counts, to $`t\ge(m+1)/2`$, exactly the count required after that row is added.

Write $`c_{\rm UC}=\inf_{\mathcal F}a(\mathcal F)`$ over this model. The
last step of the paper gives
$`c_{\rm UC}\ge721800401/1800000000>0.4010002`$.
The exact fraction comes from dividing $`0.401`$ by the mixing probability
$`1800000/1800001`$, so the strict decimal bound survives the infimum. A sharp proof or a finite family with
abundance below one half would settle the conjecture. The complementary
intersection-closed formulation follows by taking complements in the union
of the family.

## Prior bounds and scope

Gilmer's entropy argument gives the first positive universal constant, $`0.01`$
([2022 paper](https://arxiv.org/abs/2211.09055v2), abstract and introduction).
Sawin proves $`(3-\sqrt5)/2`$ and sketches a strict improvement
([2023 version](https://arxiv.org/abs/2211.11504v3), abstract). Later
preprints report stronger bounds: Costa and Sadhu give
$`0.3828852549667978`$, Peng gives $`>0.384521`$,
Astronage gives $`>0.3850905`$, and Yang and Zhang give
$`>0.38880`$. Between Costa--Sadhu and the December bounds,
Sadhu--Ursin claimed $`c_*+9.2\cdot10^{-5}`$ and
Canli/Quantavane's latest pinned repository version reports
$`c_*+3.69\cdot10^{-4}=0.38325425996679779\ldots`$; these are
unrefereed and below the later Peng and Astronage results. Chen and Zhang
report $`0.38318`$, a method result that exceeds the
single-coordinate ceiling $`0.383099\ldots`$ but is numerically
below those later bounds. Jahangiri's December 2026 tilted-entropy result
gives the finite-size correction
$`(3-\sqrt5)/2+0.07/\ln|\mathcal F|`$; it does not improve the
asymptotic constant. These are author-reported preprint statements, and their external
numerical supplements and formal proofs were not independently replayed for
this collection. Exact versions, locators, and inspection limits are in the
[references](references.md#verification-limits).

The accompanying results prove the half bound under several structural
hypotheses, derive strict improvements for regular linear systems, and give
necessary conditions on families approaching $`c_{\rm UC}`$. These statements
have different models. In particular, results for increasing probability laws
are stated separately from ordinary uniform counting. The open endpoint
remains the universal question above.

## Results and complete proofs

### Entropy gains from resampling

- The [pair-resampling argument](manuscripts/pair-frequency.md) and its
  [low-entropy estimate](manuscripts/low-entropy.md) prove the earlier
  family-wide bound $`a(\mathcal F)>0.4000032`$ by a common-union signal.
- A distinct [conditional-resampling certificate](manuscripts/conditional-resampling.md)
  proves $`a(\mathcal F)>0.39201568`$.
- The [local resampling limit](manuscripts/local-resampling-limit.md)
  constructs an obstruction to a single-coordinate comparison for one
  resampled pair. The construction isolates a limitation of this comparison;
  repeated resampling remains a separate question.
- The [third-column theorem](manuscripts/third-column.md) shows that every
  family with abundance below one half has at least three distinct incidence
  columns of frequency strictly above $`\min(c_{\rm UC},0.411)`$.
- The [frequent-column argument](manuscripts/frequent-columns.md) gives
  further pattern constraints on columns above the infimum.

### Generator families

Let $`A_1,\ldots,A_n`$ be nonempty generators and count each distinct union
once. The [incidence representation](manuscripts/three-generators.md#counting-on-the-generator-set)
turns points into subsets of generator indices and translates absence into
containment of an incidence edge.

- If each point belongs to at most three generators, some point has frequency
  at least one half under every increasing law on the generated family. There
  are no restrictions on generator sizes or pairwise intersections. The
  [proof](manuscripts/three-generators.md) includes the weighted theorem.
  These laws have weights nondecreasing under inclusion. Wang's counterexample
  concerns the broader condition $`w(A\cup B)\ge\min\{w(A),w(B)\}`$ and does
  not contradict this monotone-weight result.
- With at most four occurrences, the half bound holds for increasing laws if
  each pairwise generator intersection has size less than half the size of
  either generator. The [four-occurrence proof](manuscripts/four-generators.md)
  also explains the transfer of an increasing counterexample to ordinary
  counting.
- Without intersection restrictions, at most four occurrences and generator
  sizes at most six suffice for the half bound. The
  [size-six theorem](manuscripts/local-generators6.md) also gives a strict
  margin $`7/2385408`$ above one half when every reduced generator has size at
  least three. Through size five the
  [stronger margin](manuscripts/local-generators.md) is $`1/1840`$.
- For five, six, and seven occurrences per point, the half bound holds under
  explicit small weighted-intersection hypotheses. The thresholds are
  $`10^{-18}`$, $`10^{-34}`$, and $`10^{-50}`$, respectively, for the total
  generator-intersection mass under a probability distribution on each
  generator. The proofs are given for
  [five](manuscripts/five-generators.md),
  [six](manuscripts/six-generators.md), and
  [seven occurrences](manuscripts/seven-generators.md).
- The [local product criterion](manuscripts/local-product.md) permits an
  unbounded number of occurrences. Under ordinary counting, if each point is
  in at most $`r\ge2`$ generators, it suffices that each generator contain
  $`1+\lceil 2^r\ln(2r-2)\rceil`$ points whose lists of other generators are
  pairwise disjoint.
- The [sparse-intersection theorem](manuscripts/sparse-intersections.md)
  gives a strict frequency gain when weighted occurrence degrees are close to
  one and the squared pair-intersection weights are small. It allows points
  of zero weight to have unbounded occurrence.

### Linear generators and pointwise bounds

Call generators linear when distinct generators intersect in at most one
point. For a $`k`$-uniform family in which each point occurs in exactly $`r`$
generators, the [linear-generator theorem](manuscripts/linear-generators.md)
proves the half bound when $`r\le11`$ or $`k\le8`$. For $`k\le8`$ it also
allows every increasing law on the distinct unions. For all sufficiently
large $`r`$, it proves the half bound when
$`k\ge3p_*^{-r}\log r`$, where $`p_*\in(1/2,1)`$ has binary entropy one half
of its maximum.

For ordinary counting with exactly three occurrences per point, the
[pointwise estimates](manuscripts/linear-triples.md) give frequency above
$`0.526`$ at every point for $`k\ge7`$ and above $`0.503`$ for $`k=6`$.
For $`k=5`$, the [girth-free argument](manuscripts/linear-five.md) gives
above $`0.5003`$. For $`k=3,4`$, the
[local-cycle theorem](manuscripts/linear-eight.md) gives above $`0.503`$ and
$`0.501`$, respectively, when no six-cycle of the bipartite incidence graph contains the
chosen point vertex or an incidence edge incident with it. Incidence girth at least eight is a
sufficient hypothesis.

For comparison, [Davis](references.md) reports a pointwise bound of $`0.657`$
for linear $`k`$-uniform generators with three occurrences per point when
$`k\ge15`$. The separate [high-girth result](references.md) reports
$`0.518208`$ for $`k\ge3`$ under incidence girth at least sixteen.
In that same $`r=3,\ k\ge15`$ regime, the [local-product result](manuscripts/local-product.md)
gives $`0.818`$ at every point: linearity supplies its disjoint-list
hypothesis.

The [integer and rational certificates](code/README.md#linear-generators)
include the truncation multipliers for the regular theorem and the separate
finite checks for these strict pointwise bounds. They verify the listed
arithmetic inequalities. The combinatorial reductions remain in the linked
proofs.

### Entropy inequalities for unions and upward laws

The following results develop tools for applying the entropy method to
nonuniform input laws and to unions from several copies.

- [Prescribed input laws](manuscripts/lift-pressure.md) give a weighted
  counting identity, one weight vector for many entropy inequalities, and a
  strict gap for increasing laws and their mixtures.
- [Upward families on varying grounds](manuscripts/upward-pressure.md) have
  independent-union entropy bounds and a conditional sharp bound.
- The [mixed pair inequality](manuscripts/mixed-upward.md) permits one upward
  input law and gives the corresponding increasing-law extension.
- [Insertions and average size](manuscripts/insertions.md) relate maximum
  point frequency to the family average size and prove a pair inequality
  whose error is controlled by the excess in Reimer's theorem.
- [Equal readings of several copies](manuscripts/equal-readings.md) yield
  variational bounds. [Negative fields](manuscripts/weak-fields.md) are
  controlled by relative entropy.
- [Sparse product laws](manuscripts/sparse-laws.md) satisfy sharp entropy
  inequalities with equality cases. For all inclusion probabilities at most
  one tenth, the [sharp sparse theorem](manuscripts/sparse-tenth.md) proves
  the corresponding entropy bound and characterizes equality.
- The [causal-union construction](manuscripts/causal-unions.md) gives an
  obstruction to obtaining the sharp entropy profile from causal couplings.

### Families near the abundance infimum

These results impose structural conditions on putative minimizing families.
They leave open whether the infimum is one half.

- The [nonattainment theorem](manuscripts/nonattainment.md) proves an
  inverse-logarithmic gap when the infimum is below one half. Its conclusion
  is equivalent to attainment of the infimum exactly when the conjectured
  half endpoint holds.
- [Regular-frequency realizations](manuscripts/regular-frequencies.md)
  construct separating regular families with prescribed rational common
  frequency above the infimum. They reduce the endpoint to an equivalent
  question about balanced families without the empty set.
- The [random-family equivalence](manuscripts/random-families.md) gives a
  universal distribution on the number of independent families to combine
  and an equivalent logarithmic inequality for unions of two random
  union-closed families.
- [Large upper sets](manuscripts/large-upper-sets.md) force high-probability
  weighted upper tails and improve the gap to order
  $`\log\log m/\log m`$ under the assumption that the infimum is below one
  half. [Entropy below the infimum](manuscripts/entropy-below-infimum.md)
  quantifies losses for arbitrary input laws.
- A [single diffuse weight](manuscripts/one-weight.md) controls many entropy
  bounds and projection masses. The [endpoint-deficit argument](manuscripts/endpoint-deficit.md)
  bounds projected size at the infimum.
- [Sparse records](manuscripts/record-entropy.md) and
  [compression](manuscripts/compression.md) constrain projections near the
  infimum. [Projection entropy](manuscripts/projection-entropy.md) proves
  $`m>16n`$ for sufficiently large ground size under a local projection
  condition satisfied by a minimum counterexample.
- [Independent unions avoid small pattern sets](manuscripts/small-balls.md).
  The associated [finite pattern estimate](manuscripts/finite-pattern.md)
  and [uniform rate](manuscripts/plateau.md) are independent of the ground
  size.
- [Common patterns predict unseen bits](manuscripts/common-patterns.md), and
  every positive-density random projection has
  [dependence](manuscripts/random-projections.md).
- [Two sparse samples predict individual points](manuscripts/feedback.md).
  A [recovery procedure](manuscripts/recovery.md) identifies a row by testing
  mostly elevated-frequency points.
- [Covering by rows](manuscripts/cover-packing.md) exceeds the universal
  inequality tests, and the [all-list bound](manuscripts/all-list.md)
  controls concentration at every fixed arity.
- [Conditionally sampled upper cells](manuscripts/upper-cells.md) satisfy an
  upper-set estimate. [More columns above the infimum](manuscripts/frequent-columns.md)
  give additional pattern constraints.

### Lattice formulations

The [weighted lattice reduction](manuscripts/lattice-sources.md) proves a
local equivalence on source components and records its precise relation to
the ordinary lattice formulation. It also gives an incidence application.

## Reproducibility and references

The [code guide](code/README.md) lists the C++17 and Python standard-library
programs, build commands, finite certificate inputs, and recorded outputs.
The programs check finite arithmetic inequalities. Each theorem's
probabilistic and combinatorial reductions are proved in its linked manuscript
or in the paper. The [bibliography](references.md) gives pinned versions and
theorem or section locators for external results, along with explicit limits
on which external numerical or formal developments were replayed.

Mira guided the work. OpenAI GPT-6 models using Codex developed the
mathematical arguments and wrote the text and code.
