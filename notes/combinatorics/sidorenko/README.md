# A twelve-vertex counterexample to Sidorenko's inequality

<a id="the-two-questions"></a>
<a id="normalization"></a>

Mira Cult · 12 December 2026

This note gives an explicit bipartite graph with twelve vertices and twenty edges that fails Sidorenko's inequality. A regular simple host is specified by an adjacency rule, and its strict density gap is proved exactly. We also bound the lexicographically least size pair for any bipartite counterexample and record substantial partial results for the ten-vertex Möbius ladder.

The full direct construction and proof are in the [paper](paper/paper.pdf) and its [TeX source](paper/paper.tex). The [proof collection](proofs/README.md) includes the minimum-order reduction, a second rank-layer proof route, method limitations, and the fixed-graph estimates. The [code guide](code/README.md) identifies every included exact checker. [References](REFERENCES.md) and [open questions](OPEN_PROBLEMS.md) collect the cited literature and the remaining endpoints.

## The twelve-vertex theorem

Let $`P={0,1,2,3,4,5}`$ be six points and let $`F_0,ldots,F_5`$ be six further vertices. Give the faces these cyclic boundaries:

```math
F_0=021,\qquad F_1=0542,\qquad F_2=015,\qquad
F_3=123,\qquad F_4=1345,\qquad F_5=243.
```

The graph $`H`$ joins a point to each face in whose boundary it occurs. It has twelve vertices and twenty edges. For finite simple graphs, write

```math
t(J,G)=\frac{\operatorname{hom}(J,G)}{|V(G)|^{|V(J)|}},\qquad
p(G)=t(K_2,G)=\frac{2|E(G)|}{|V(G)|^2},
```

where homomorphisms may identify vertices.

**Theorem.** There is a regular simple graph $`G`$ of diameter at most three, given by the adjacency rule in the paper, with

```math
|V(G)|=2^{2477797}(1+2^{1024}+2^{1152})^2<2^{2480102},
\qquad p(G)=2^{-182015},
```

and

```math
t(H,G)<(1-2^{-12598})p(G)^{20}.
```

The paper proves the sign construction, realizes its correlations by affine equations over a field of characteristic two, and bounds the error in the deterministic host rule. Its Theorem 1 gives the complete result. The finite profile enumeration used in the affine calculation is checked by [`verify_twelve_affine.py`](code/verify_twelve_affine.py). The exact edge and adjacency rule appear in the paper, §1 and equation (17).

This is an unconditional counterexample to Sidorenko's conjecture. It does not decide the particular graph $`K_{5,5}\setminus C_{10}`$ and does not determine the least counterexample size.

## Relation to earlier and later constructions

OpenAI's September 2026 paper already gave an unconditional counterexample with thirty-five vertices and sixty-six edges. The present twelve-vertex construction is a later, smaller pattern. We make no claim to the first refutation of Sidorenko's conjecture. The OpenAI example and its exact scope are cited in [References](REFERENCES.md#openai26).

An October 2026 follow-up proposes a seventeen-vertex, thirty-edge point-face graph. That result is explicitly conditional on carrying OpenAI's rank-layer limit and proof over to a different seven-point complex. Its author states that the analytic proof was not re-derived for that complex and that there is no Lean certificate. We therefore record it as a conditional construction. It is not a better size pair than the unconditional $`(12,20)`$ theorem here. See the pinned [R6 follow-up note](REFERENCES.md#arun26) for its exact premise and scope.

The paper's characteristic-two proof is independent of this rank-layer premise. For completeness, the proof collection retains an earlier, distinct route through a rank-layer parity limit. In that route the analytic premise is proved for the twelve-vertex graph by a singular-configuration entropy argument and a transverse determinant-character calculation. It uses named local estimates from OpenAI's paper, whose full proofs are not re-audited here.

## The exact minimum and the ten-vertex graph

<a id="exact-minimum"></a>

Order counterexample sizes lexicographically by $`(|V(H)|,|E(H)|)`$. The [five-by-five reduction](proofs/five-by-five-reduction.md), using the [side-four theorem](proofs/side-four-sidorenko.md), the [block-tree criterion](proofs/block-tree-sidorenko.md), and a [reflection argument](proofs/smaller-reflection.md), proves that every bipartite graph with at most ten vertices is Sidorenko except possibly two graphs. Those two survivors are the Möbius ladder $`H_0=K_{5,5}\setminus C_{10}`$, with fifteen edges, and $`H_0`$ with one rung deleted, with fourteen edges. A rung is an edge lying in two four-cycles. Neither case is decided here.

Consequently, the exact minimum pair satisfies

```math
(10,14)\ \leq\ \min\{(|V(H)|,|E(H)|):H\text{ is a finite simple bipartite non-Sidorenko graph}\}\ \leq\ (12,20).
```

The lower bound is a finite structural reduction followed by a small exact census. The checker [`verify_five_by_five.py`](code/verify_five_by_five.py) verifies the orbit reduction, the degree-filtered census, the structural tests and the five residual adjacency lists. Its finite enumeration does not prove the analytic Sidorenko criteria. Those are proved in the linked manuscripts.

<a id="fixed-graph-question"></a>
<a id="the-fixed-graph-question"></a>
For the fixed graph question, let $`L=\{l_0,\ldots,l_4\}`$ and $`R=\{r_0,\ldots,r_4\}`$. Join $`l_i`$ to $`r_j`$ exactly when $`j-i\pmod 5\notin\{0,1\}`$. This defines $`H_0=K_{5,5}\setminus C_{10}`$ with fifteen edges. For a symmetric measurable graphon $`W:[0,1]^2\to[0,1]`$, put

```math
t(J,W)=\int_{[0,1]^{V(J)}}\prod_{uv\in E(J)}W(x_u,x_v)\,\prod_{u\in V(J)}dx_u.
```

The open fixed-graph question is whether $`t(H_0,W)\ge t(K_2,W)^{15}`$ for every such $`W`$. A positive result for $`H_0`$ alone would not classify other ten-vertex graphs. A counterexample to $`H_0`$ would give a smaller minimum pair, while a proof for $`H_0`$ would still leave the rung-deleted graph undecided.

## What is known for the fixed graph

The remaining pages give complete proofs of scoped sufficient conditions and obstructions. They do not imply the unrestricted inequality.

- Side classes of size at most four, several missing-neighbor cases, and a block-tree gluing criterion are Sidorenko. These results supply the analytic reductions in the ten-vertex census.
- A fully centered square-sign method with independent incidence marks and two-sided codegree at most two cannot produce a negative aggregate correction below twelve vertices. At twelve vertices and twenty edges, exactly three support types survive, and only the point-face graph above can have a negative correction by that method. This is a method limitation, not a lower bound for arbitrary counterexamples.
- For $`H_0`$, we prove a collection of local moment, entropy, operator, contrast, finite-rank, and host-specific bounds. The strongest moment result covers each fixed moment order $`p>41/15`$ with a bounded $`p`$-moment and gives a strict local expansion near the constant graphon. Other results include the exponent $`77/5`$ neighbor-entropy bound, rank-two and rank-six results, exact four-cycle comparisons, and a sparse-host criterion. A Cayley example and a signed-kernel construction show why several natural extensions of these criteria do not follow.

The complete theorem statements and proof links are grouped in the [proof collection](proofs/README.md). Computations are exact finite checks, not evidence for a universal inequality. The scripts use the Python standard library only. They do not replace the analytic proofs.

<a id="references-and-reproducibility"></a>
## References and reproducibility

The external baseline is Sidorenko's homomorphism-density inequality and its standard graphon formulation. The citations give versioned sources and theorem locators. The [code guide](code/README.md) records commands, input assumptions, expected finite outputs and the limits of each checker. No third-party code is redistributed in this note.

## Acknowledgment

Mira guided this work. OpenAI GPT-6 models using Codex developed the mathematical arguments and wrote this note and its accompanying code.
