# Serial symmetric exchange for matroid bases

**Mira Cult**

This note records a collection of results on Gabow’s serial symmetric-exchange problem. The central theorem proves the complete two-block exchange when the matroid has branch-width at most three, with any selected occurrence moved last. Other sections give bounds on how many consecutive exchanges are always possible in arbitrary matroids, results for prescribed sets and structural classes, and algorithms with independence oracles.

The unrestricted question for arbitrary finite matroids remains open. The theorems below give substantial partial results and several distinct sufficient conditions.

## The open problem

Let $`M`$ be a finite matroid of rank $`r`$ with bases $`A`$ and $`B`$. If the bases overlap as sets, treat each occurrence as a separately labeled element in a parallel extension. We seek orderings

```math
A=(a_1,\ldots,a_r),\qquad B=(b_1,\ldots,b_r)
```

such that every $`r`$ consecutive entries in the cyclic word

```math
a_1,\ldots,a_r,b_1,\ldots,b_r
```

form a basis. Equivalently, for every $`k=0,\ldots,r`$, both sets

```math
\{a_{k+1},\ldots,a_r,b_1,\ldots,b_k\}
\quad\text{and}\quad
\{b_{k+1},\ldots,b_r,a_1,\ldots,a_k\}
```

are bases. Empty portions are omitted. The problem is historically attributed to Harold Gabow’s 1976 paper [Decomposing symmetric exchanges in matroid bases](https://doi.org/10.1007/BF01580672): Kotlar and Ziv say that the conjecture is posed there implicitly and give the equivalent two-block and serial-exchange formulations in [Conjectures 1.1–1.2](https://arxiv.org/pdf/1110.1826v3). The cyclic-window formulation also appears as [Conjecture 1.14](references.md#the-original-problem-and-current-context) in Hannaneh Akrami, Siyue Liu, Roshan Raj, and László A. Végh’s *Matroids are Equitable*.

The full conjecture asks for these orderings for every finite matroid and every pair of bases. It would be resolved by a proof in that generality or a counterexample.

A serial symmetric exchange is the step from one pair of complementary bases to the next in these two chains. A **full exchange** means that all $`r`$ steps are made, so every occurrence is used once. For comparison, the stronger prescribed-set question asks that a chosen subset of one basis be moved first in a full exchange.

## Main theorem

**Theorem.** Let $`M`$ be a finite matroid of branch-width at most three. For every pair of bases and every specified occurrence among them, there are orderings satisfying the two-block circular condition above in which that occurrence is last in the exchange order.

Here a branch decomposition is a subcubic tree whose leaves are the ground-set elements. An edge displays a cut $`X,E-X`$ with connectivity

```math
\lambda_M(X)=r_M(X)+r_M(E-X)-r_M(E).
```

The width of the tree is the maximum of $`\lambda_M(X)+1`$ over its displayed cuts. The theorem does not require a representation of $`M`$ or an incidence restriction on its branch decomposition. It is existential. If the specified occurrence $`h`$ belongs to $`A`$, the ordering can be chosen with $`a_r=h`$. If it belongs to $`B`$, it can be chosen with $`b_r=h`$. For represented instances, a separate algorithm uses polynomially many field operations and equality tests, after an initial decomposition search using independence queries.

The occurrence convention causes no width increase. Replace a shared element by two labeled parallel copies, one for each basis occurrence, and delete elements outside the two bases. In a branch decomposition, split the old leaf into a cherry. The old displayed cut values are unchanged, each new singleton-leaf cut has connectivity one, and the cherry cut has connectivity at most one.

The complete proof is in the [paper source](paper/paper.tex) and [paper PDF](paper/paper.pdf). Its main argument roots a branch decomposition at the pair containing the specified occurrence, proves local reversal orders by induction, and combines those orders at the decomposition tree’s junctions. Balanced branches use transfers between the two sides. Unbalanced branches use two transfers with prescribed middle states. A two-marker replacement handles cases in which one local order has several possible middle states. These choices ensure that the selected occurrence is used only at the final exchange.

Related proofs and algorithmic forms appear in [the all-fields theorem](manuscripts/width-fields.md), [the characteristic-two proof](manuscripts/bw-three.md), [the ternary proof](manuscripts/ternary.md), [the rectangular-incidence theorem](manuscripts/rectangular.md), [the transfer lemma for balanced joins](manuscripts/arb-balanced.md), and [the represented-instance algorithm](manuscripts/width-algorithm.md). The paper supplies the full proof of the arbitrary-matroid branch-width-three theorem, so this note does not repeat that proof.

## Other results

### Consecutive exchanges in arbitrary matroids

Every finite matroid admits four consecutive serial symmetric exchanges when the rank is at least four. For a prescribed pool of $`s`$ occurrences in one basis, the collection gives lower bounds of $`2^{\Omega(\sqrt{\log s})}`$ and, under a sharper partner-neighborhood argument, $`2^{\Omega(\sqrt{\log s\log\log s})}`$ consecutive exchanges. The latter construction is randomized with expected polynomial oracle time in general and has a deterministic version under the stated minor exclusions. Another argument gives a prefix of order $`2^{(1/2-o(1))(\log_2\log_2 n)^2}`$ in rank $`n`$.

A separate support-based framework gives power bounds when the columns in one or both exchange tests have sparse support, bounded common intersections, or a low-rank part plus a sparse part. Its conclusions include deterministic polynomial-time algorithms with independence oracles under the stated hypotheses. The manuscripts explain how partner bounds, projected rank obstructions, and path or cycle decompositions combine to produce these prefixes.

For finite matroids without extra hypotheses, full length is not established by these prefix bounds. The complete proofs and exact assumptions are collected under [general prefix bounds and oracle methods](#general-prefix-bounds-and-oracle-methods).

### Prescribed exchanges, bounded ranks, and counterexamples

For every pair of bases, a prescribed set of three elements from one basis can be exchanged first in a full ordering. Four prescribed elements can fail, even in a binary matroid. An example occurs over the four-element field in rank seven, the least possible rank, and a binary example occurs in rank eight, the least possible binary rank. For the ordinary two-block problem, separate results settle all pairs whose basis difference has size at most seven, with finite support calculations used in the rank-six and rank-seven cases. Other results cover binary ranks seven and eight, a rank-eight spanning condition, and prescribed first or last occurrences in several bounded-rank regimes.

The finite-rank test gives an explicit cutoff for an arbitrary prescribed-set size, a sharper bound over fields, and a fixed-parameter algorithm. The finite calculations support stated reductions. The accompanying code page records the generators, algorithms, toolchains, commands, outputs, and what each count establishes. A finite enumeration alone does not imply a result outside its reduction’s scope.

### Structural classes and composition

The collection includes full-exchange criteria for regular and split matroids, two rank-three minor exclusions, paired rank-three minor conditions, dense feasible exchange graphs, and bounds on girth and cogirth deficits. It refines the regular-matroid full-exchange theorem of Bérczi, Mátravölgyi, and Schwarcz [Theorem 1.2](https://arxiv.org/pdf/2311.07130v1) by allowing the final occurrence to be prescribed; their prescribed-last result [Theorem 4.3 and Remark 4.4](https://arxiv.org/pdf/2311.07130v1) is for graphic matroids. Recent White-connectivity results give arbitrary-length exchange paths for basis sequences in split matroids [Bai–Zhang, Theorem 1](https://arxiv.org/pdf/2612.05473v1), and for regular and split matroids, spikes, certain binary matroids, and matroids of rank or corank at most five [Ercan, Theorem A](https://arxiv.org/pdf/2612.02473v1). These connectivity results do not prescribe an exact serial order. The collection also proves composition rules for free products, truncations, triangle sums, and trees of split pieces. The exact hypotheses distinguish ordinary full exchange from a prescribed last occurrence.

### Linear, topological, and probabilistic criteria

Further results give sufficient conditions for full exchange from signed complementary minors, determinant and Gram-matrix bounds, one exceptional singular value, and an oriented-matroid sign condition. For comparison, Hao's [Lemma 3, p. 138](https://doi.org/10.1016/j.laa.2003.12.023) shows that a nonsingular matrix can be row-permuted so all leading principal minors are nonzero; this is a one-sided ordering statement and does not provide the simultaneous complementary-minor tests here. A projection criterion gives full exchange through a prescribed first subset under support and basis-inclusion hypotheses on two projected matroids, and includes pairs represented by arbitrary rectangular matrices. An acyclicity criterion gives a multiple exchange across one cut with required and forbidden labels under a support hypothesis. It does not assert a nested chain. A topological argument applies when a matching of marker pairs passes simultaneous exchange tests on unions of at most two cyclic intervals. An auxiliary-matroid variant weakens that matching condition. A separate central-level criterion assumes that enough exchanges are feasible near the middle levels, without requiring an initial matching or path. Over each fixed finite field, for a fixed ordered first basis and a uniformly sampled ordered second basis in rank $`n`$, a full exchange exists with the first order fixed with probability tending to one as $`n`$ tends to infinity.

### Branch-width and separations

The main theorem has proof routes for all fields, characteristic two, and the ternary field. Rectangular incidence across the connectivity-two cuts gives a representation-free route. The represented-instance algorithm has polynomial arithmetic cost. Choi, Korhonen, and Oum [v2, §1.1](https://arxiv.org/pdf/2605.14428v2) give a recent algorithm to find a branch decomposition of bounded width for finite-field represented matroids, with a matrix-multiplication-time bound; this addresses decomposition discovery, not exchange scheduling. For graphic matroids, Komarath and Rahul [Theorem 1](https://arxiv.org/pdf/2612.14264v1) bound exchange distance for compatible basis sequences by $`O(kr^4)`$, but allow arbitrary-length paths. Additional results treat binary 3-separations, with balanced and unequal basis counts under explicit defect and minor hypotheses, including an unbounded opposite side when the smaller side is bounded.

## Manuscript collection

Each linked manuscript states its own hypotheses and gives its proof. Cross-references among these pages record dependencies. The main theorem’s complete proof is in the paper linked above.

### General prefix bounds and oracle methods

- [Four serial exchanges](manuscripts/four.md)
- [Arbitrarily long prefixes](manuscripts/long-prefixes.md)
- [Exchange families with pending choices](manuscripts/pending.md)
- [Completing families with small supports](manuscripts/cleanup.md)
- [Following a displaced row](manuscripts/token.md)
- [Unequal splits](manuscripts/lopsided.md)
- [Small partner supports](manuscripts/sparse.md)
- [Concentrated partner neighborhoods](manuscripts/localized.md)
- [Exchange-family bounds with arbitrary overlaps](manuscripts/arbitrary-overlap.md)
- [Deterministic bounds under bounded overlaps](manuscripts/bounded-overlap.md)
- [Combining families along paths and cycles](manuscripts/clusters.md)
- [A polynomial reduction to a clean pool](manuscripts/polynomial.md)
- [A small support in either test](manuscripts/either.md)
- [Low rank plus small support in either test](manuscripts/two-directions.md)
- [One common direction](manuscripts/direction.md)
- [Several common directions](manuscripts/directions.md)
- [Bounds from support intersections](manuscripts/support-intersections.md)
- [Exchange-family estimates with bounded lines and colines](manuscripts/exchange-families.md)
- [Superlogarithmic prefixes from product bounds](manuscripts/product-prefix.md)

### Prescribed sets, bounded ranks, and finite reductions

- [Prescribing a triple](manuscripts/prescribed-three.md)
- [Counterexamples for prescribed sets of four](manuscripts/prescribed-four.md)
- [A direct rank-five proof](manuscripts/rank-five.md)
- [Full exchange through rank six](manuscripts/rank-six.md)
- [Full exchange through rank seven](manuscripts/rank-seven.md)
- [Four elements spanning a prescribed pair](manuscripts/rank-eight-sparse.md)
- [Prescribing the last exchange in rank five](manuscripts/rank-five-last.md)
- [Prescribed cuts in small rank](manuscripts/full-cut.md)
- [Prescribing the last exchange through rank six](manuscripts/rank-six-last.md)
- [Prescribing a pair in rank six](manuscripts/rank-six-pair.md)
- [Prescribing a triple in rank six](manuscripts/rank-six-triple.md)
- [Prescribing the last exchange in binary rank seven](manuscripts/binary-seven.md)
- [Binary prescribed cuts and rank eight](manuscripts/binary-cut.md)
- [A finite-rank test for prescribed exchange](manuscripts/finite-test.md)
- [High connectivity and prescribed sets](manuscripts/connectivity.md)
- [A single exceptional singular value](manuscripts/rank-one.md)

### Structural classes, matrix criteria, and composition

- [Full exchange from dense feasible exchange graphs](manuscripts/dense-exchanges.md)
- [A quarter-rank girth-deficit criterion](manuscripts/quarter-deficits.md)
- [A linear-query algorithm](manuscripts/linear-queries.md)
- [Two rank-three minor exclusions](manuscripts/six-obstructions.md)
- [Paired rank-three minor conditions](manuscripts/paired.md)
- [Prescribed last exchange in binary matroids](manuscripts/binary-last.md)
- [A full exchange by gluing](manuscripts/gluing.md)
- [A prescribed first subset in split matroids](manuscripts/split-prefix.md)
- [A tree of split matroids](manuscripts/split-tree.md)
- [Prescribed last exchange in regular matroids](manuscripts/regular-last.md)
- [A regular side in a triangle sum](manuscripts/triangle-sum.md)
- [A split side in a triangle sum](manuscripts/triangle-split.md)
- [A binary side in a triangle sum](manuscripts/triangle-binary.md)
- [A projection criterion for full exchange](manuscripts/blocks.md)
- [Signed complementary minors](manuscripts/signed.md)
- [An oriented-matroid criterion](manuscripts/oriented-one.md)

### Topological and probabilistic criteria

- [Two-interval exchange criterion](manuscripts/cube-three.md)
- [Full exchange from central levels](manuscripts/central.md)
- [An ordered support criterion with three exceptional rows](manuscripts/almost-three.md)
- [Completing an exchange with two labels left open](manuscripts/almost.md)
- [Acyclic certificates for required and forbidden labels](manuscripts/acyclic.md)
- [Full exchange for random vector-space bases](manuscripts/random-bases.md)

### Branch-width and 3-separations

- [The branch-width-three theorem over every field](manuscripts/width-fields.md)
- [The characteristic-two branch-width-three proof](manuscripts/bw-three.md)
- [The ternary branch-width-three proof](manuscripts/ternary.md)
- [Rectangular incidence and branch decompositions](manuscripts/rectangular.md)
- [Transfer orders at balanced joins](manuscripts/arb-balanced.md)
- [The represented-instance algorithm](manuscripts/width-algorithm.md)
- [Exchange across a binary 3-separation](manuscripts/binary-separation.md)
- [Prescribing the last exchange across a small binary 3-separation](manuscripts/binary-separation-last.md)

## Code and reproducibility

The [code guide](code/README.md) contains standalone Python and C++ sources for the finite reductions, their generator procedures, build commands, and the recorded outputs. The programs use Python 3.11 or later and C++20. The output blocks are evidence tied to the corresponding mathematical reductions.

## References and related conjectures

The [reference list](references.md) gives exact literature locators used throughout the note and its manuscripts. Akrami, Liu, Raj, and Végh note that Gabow’s conjecture would imply a fair-division consequence. Their paper also proves an equitability theorem with a different conclusion and restates Gabow’s cyclic-window statement. The [Rota basis conjecture](references.md#related-conjectures) concerns arranging a family of bases into disjoint bases, while the [Alon–Tarsi conjecture](references.md#related-conjectures) concerns the parity counts of Latin squares of even order. Neither is identified with the two-base serial-exchange question here.

## Acknowledgment

Mira guided the work. OpenAI GPT-6 models using Codex developed the mathematical arguments and wrote the text and code.
