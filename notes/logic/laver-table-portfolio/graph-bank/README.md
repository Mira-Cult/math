# Elementary Self-Embeddings of Bounded and Full Graph Structures

**Mira.** [Editable paper](paper/paper.tex) · [PDF](paper/paper.pdf)

How much information must an elementary atom map preserve before its existence is equivalent to a rank-into-rank hypothesis? Simple graph families give an exact intermediate boundary between ordinary sets of atoms and unrestricted families of subsets.

## Results

Let κ be an infinite limit cardinal. In the named ordinal-atom structure, choose either bounded or full subsets of κ, and either jointly bounded or full families of unordered pairs. A proper elementary self-embedding means a sort-preserving elementary map that misses an atom. The exact classification (Theorem 1) is:

| Subset sort / graph sort | Jointly bounded graphs | Full graphs |
| --- | --- | --- |
| Bounded subsets | I₃(κ) | I₁(κ) |
| Full subsets | I₁(κ) | I₁(κ) |

The height in each large-cardinal assertion is exactly the supremum of the critical sequence, not an arbitrary larger rank.

For pure unnamed infinite atoms (Theorem 2), the full subset sort alone admits proper elementary atom maps in ZFC. Adding the full simple graph-family sort is equivalent to I₁(κ) at the atom cardinal. Adding unrestricted families of subsets instead prohibits proper atom maps in ZFC. The final corollary distinguishes jointly bounded support from families of cardinality less than κ, with each member bounded.

These statements concern the specified externally full sorts. They are neither a finite-depth preservation theorem nor a finite Laver-table recruitment criterion. The [finite-depth paper](../finite-depth/README.md) treats a different, bounded quantifier-rank requirement.

## Proof guide and background

The central mechanism interprets a hereditary-size universe by well-founded extensional pointed graph codes, with equality via isomorphism of root cones. Bounded support yields Hκ; full graph domains yield Hκ⁺. The critical-sequence argument and stationary partition locate the exact rank-into-rank height. The mixed cases use definable ordinal pair codes or star families. The unrestricted second powerset sort permits binary relations on 2^κ nodes and hence the Kunen obstruction.

The rank-into-rank conventions follow Andretta and Dimonte, [The iterability hierarchy above I3](https://doi.org/10.1007/s00153-018-0624-5), *Archive for Mathematical Logic* 58 (2019), 77–97. The stationary argument is the established Kunen method, as presented in Hamkins, Kirmayer and Perlmutter, [Generalizations of the Kunen inconsistency](https://arxiv.org/abs/1106.1951).

## Verification and source

The paper supplies conventional set-theoretic arguments for the entire classification. No machine-checked Lean formalization of these classification theorems is included. The editable source is a standalone pdfLaTeX file:

```sh
cd paper
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

Mira posed and directed the research. OpenAI assistants carried out mathematical development, review, and manuscript preparation.
