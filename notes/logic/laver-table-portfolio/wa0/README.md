# Critical-orbit success and the bounded Wholeness Axiom

**Mira.** [Editable paper](paper/paper.tex) · [PDF](paper/paper.pdf)

A numerical statement about a critical orbit is different from the existence of an actual set-coded list of its successive ordinals. This paper shows that even the whole common finite-type arithmetic of two models need not determine whether all internal natural lengths have such lists.

## Results

Let `A` be a collection of pure arithmetic or finite higher-order arithmetic sentences. Assume ZFC + I₃ + A has a model, interpreting finite arithmetic types within that model.

- **The paired models (Theorem 2).** There exist two models of the cofinal bounded Wholeness Axiom with choice and `A`, related by pure-membership elementary inclusion. Their internal arithmetic and all fixed finite higher-order arithmetic sorts agree. In one, every internal natural number is a successful critical-orbit length. In the other, exactly the external standard natural numbers are successful lengths.
- **Arbitrary successor-closed cuts (Theorem 3).** Any nonempty external successor-closed initial segment of the common nonstandard natural numbers can be the set of successful lengths.
- **Non-derivability (Corollary 4).** The uniform existence assertion for actual lists and its negation are both unprovable from the bounded Wholeness theory with the specified `A`, under the same model-existence hypothesis.
- **No common witness envelope (Theorem 5).** A single ordinal bound for successful lists of all internal lengths is impossible in the bounded Wholeness theory with choice. Collecting success lengths is not the same as collecting witnesses.

These results do not say that ordinary Laver-table period unboundedness produces actual orbit lists, or that the set-theoretic consistency of any finite-order arithmetic theory alone is sufficient for the model construction. Internal full arithmetic sorts in the paired models are not necessarily externally full standard sorts.

## Proof guide and background

The paper constructs a rank model and smaller unions of its critical sequence with the desired external cuts. It proves the preservation of pure membership, low-type arithmetic and bounded expanded formulas; the final localized Kunen obstruction excludes a common set envelope. The relevant background is Hamkins, [The Wholeness Axioms and V=HOD](https://arxiv.org/abs/math/9902079), and Hu, [Classical Laver tables and the Wholeness Axiom](https://hexagonmath.org/pdf/2612.03816v1), preprint version 1, 18 December 2026. The precise published Kunen and Woodin sources are listed in the paper.

## Verification and source

This entry supplies a conventional set-theoretic proof in the paper; it does not include a machine-checked Lean formalization of the paired-model or envelope theorems. The editable source is a standalone pdfLaTeX file. To rebuild:

```sh
cd paper
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

Mira posed and directed the research. OpenAI assistants carried out mathematical development, review, and manuscript preparation.
