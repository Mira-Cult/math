# Finite Quantifier Depth in Full Graph Structures and the Projective Embedding Hierarchy

**Mira.** [Editable paper](paper/paper.tex) · [PDF](paper/paper.pdf)

The related [graph-bank paper](../graph-bank/README.md) concerns full first-order elementarity. Here the witness sets remain externally full, but preservation of formulas is restricted to one global finite quantifier-rank bound.

## Results

- **Finite-depth comparison (Theorem 1.1).** For each finite projective level n, a sufficiently large fixed finite graph quantifier depth implies Σ¹ₙ-elementarity of a rank-into-rank embedding. Conversely, Σ¹_{d+1}-elementarity implies preservation of graph formulas of quantifier rank at most d. The bound is independent of formula size and parameter count; optimal numerical cutoffs are not asserted.
- **One common critical cardinal (Theorem 1.2).** At an absolute fixed depth, in the bounded or full graph structure, a proper map implies the existence of one cardinal that is n-huge for every positive finite n. The actual normal fine measures, ultrapowers and targets may depend on n.
- **Reflection and cofinal strictness.** With the stated consistency conditions and imported reflection theorems, a cofinal subsequence of fixed-depth full graph theories increases strictly. No strictness at every adjacent depth is claimed. Different maps at different depths—even at one common height—do not supply a single fully elementary map.

A fixed depth here is **global preservation on all tuples** in a full set structure, not a finite list of witnesses, a Henkin structure, or an ordinary finite Laver table. The common-critical theorem gives no finite ordinary-table criterion.

## Proof guide and background

The proof uses fixed formulas for pointed graph codes, collapse, ordinal structure and the critical sequence. It does not assume the full-elementarity theorem to obtain the finite-depth result. Lower set satisfaction is coded by one formula, and upper quantifier blocks give the comparison with projective elementarity. The converse groups families of predicate witnesses into full upper subsets. For the common-critical conclusion, the paper constructs actual normal fine ultrafilters and checks the resulting initial critical sequence and closure of the ultrapower. This is stronger in scope than a finite graph trace.

Imports are identified precisely in the paper: Andretta and Dimonte, [The iterability hierarchy above I3](https://doi.org/10.1007/s00153-018-0624-5), for the projective hierarchy, and Hu, [Classical Laver tables and the Wholeness Axiom](https://hexagonmath.org/pdf/2612.03816v1), version 1 of the December 2026 preprint, for the stated reflection comparison. The latter comparison is conditional on the consistency hypotheses stated in the paper.

## Verification and source

This is a conventional set-theoretic proof. No machine-checked Lean formalization of the finite-depth comparison, common-critical extraction or compound reflection theorem is included. The editable source is standalone pdfLaTeX:

```sh
cd paper
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

Mira posed and directed the research. OpenAI assistants carried out mathematical development, review, and manuscript preparation.
