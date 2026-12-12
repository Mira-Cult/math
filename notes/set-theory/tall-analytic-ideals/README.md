# Tall analytic Ramsey ideals

Mira Cult · 12 December 2026

## The result

Hrušák, Meza-Alcántara, Thümmel, and Uzcátegui asked whether a tall Borel ideal on $`\omega`$ can have the hereditary positive Ramsey property. In the notation used here, the question is whether there is a proper tall Borel ideal $`\mathcal I`$ containing all finite sets such that
```math
\forall X\in\mathcal I^+\ \forall c:[X]^2\to\{0,1\}\ \exists Y\subseteq X\
\bigl(Y\in\mathcal I^+\ \wedge\ c\text{ is constant on }[Y]^2\bigr).
```
The quantifier over every positive set is essential. The weaker ordinary property asks only for the case $`X=\omega`$.

We prove a stronger negative result. In ZFC, no proper tall analytic ideal on $`\omega`$ has this property. Thus for every such ideal there is a positive set and a coloring of its pairs whose homogeneous subsets are all small. Borel ideals are analytic, so this resolves the stated Borel existence question. The proof assumes no regularity of the positive coideal.

The complete proof is in the self-contained paper, available as the [PDF](paper/paper.pdf) and [editable TeX source](paper/paper.tex). The central construction turns an analytic witness presentation into a tree of finite choices. Category arguments make each possible transition preserve a witness prefix, while a finite-cover argument gives enough reservoirs to continue the construction. Every infinite path has small output. The Ramsey property would yield a positive path.

## Reader’s guide to the Lean formalization

The formal proof uses local definitions of ideals and the Ramsey property. Its strongest endpoint is [**TallIdeal.noTallAnalyticRamsey**](lean/Ideal.lean#L29), which states
```math
\neg\exists \mathcal I\subseteq\mathcal P(\omega)\
\bigl(\operatorname{Law}(\mathcal I)\wedge
\operatorname{Tall}(\mathcal I)\wedge
\operatorname{Analytic}(\operatorname{codes}(\mathcal I))\wedge
\operatorname{Ramsey}(\mathcal I)\bigr).
```
Here `Law I` means that $`\mathcal I`$ is proper, closed under subsets and finite unions, and contains every finite set. `Tall I` says that every infinite set has an infinite subset in $`\mathcal I`$. `codes I` is the set of binary sequences whose decoded subsets belong to $`\mathcal I`$. `Ramsey I` quantifies over every positive set and every two-coloring of increasing pairs, and asks for a positive homogeneous subset.

The direct Borel consequence is [**TallIdeal.noTallBorelRamsey**](lean/Ideal.lean#L37). The fully expanded endpoint is [**TallIdeal.noTallBorelPairRamsey**](lean/Ideal.lean#L44). It spells out properness, downward closure, closure under finite unions, inclusion of finite sets, tallness, product Borel measurability of the characteristic-function code, and the pair-coloring property. More explicitly, its ideal hypotheses are
```math
\begin{gathered}
\omega\notin\mathcal I\ \wedge\\
\forall s,t\subseteq\omega\ ((s\subseteq t\wedge t\in\mathcal I)\to s\in\mathcal I)\ \wedge\\
\forall s,t\subseteq\omega\ ((s\in\mathcal I\wedge t\in\mathcal I)\to s\cup t\in\mathcal I)\ \wedge\\
\forall s\subseteq\omega\ (s\text{ finite}\to s\in\mathcal I)\ \wedge\\
\forall s\subseteq\omega\ (s\text{ infinite}\to\exists t\subseteq s\ (t\text{ infinite}\wedge t\in\mathcal I)).
\end{gathered}
```
It also requires the code set $`\{x\in2^\omega:\{n:x(n)=1\}\in\mathcal I\}`$ to be Borel in the product topology. In that endpoint, a coloring is defined on all unordered pairs of each positive set. The local type `Pairs X` is the set of two-element subsets of `X`. The equivalence between this formulation and increasing-pair colorings is proved in [Ideal/Pairs.lean](lean/Ideal/Pairs.lean#L28). In full, the coloring quantifiers are
```math
\forall X\notin\mathcal I\ \forall c:\operatorname{Pairs}(X)\to\{0,1\}\ \exists Y\subseteq X\ \exists b\in\{0,1\}\ \bigl(Y\notin\mathcal I\wedge\forall p\in\operatorname{Pairs}(X)\ ((p\subseteq Y)\to c(p)=b)\bigr).
```

The original question is Question 6.1 of Hrušák, Meza-Alcántara, Thümmel, and Uzcátegui, and it is restated as Definition 1.1 and Question 1.2 by Pelayo Gómez. The formalization makes the conventions explicit through `Law`, `Tall`, `Ramsey`, and `Pairs`. A check of Mathlib and [Google DeepMind’s Formal Conjectures at the inspected public revision](https://github.com/google-deepmind/formal-conjectures/tree/9c07ad104a66d835e6318480010d5c17f940adec) found no exact statement of this ideal theorem, so the development uses these local definitions.

The proof proceeds through the following declarations.

1. [Ideal/Basic.lean](lean/Ideal/Basic.lean#L22) defines coding, the ideal laws, tallness, and the positive Ramsey property. [Ideal/Param.lean](lean/Ideal/Param.lean#L22) turns analytic membership into a continuous parametrization of the small sets by Baire space.
2. [Ideal/Tower.lean](lean/Ideal/Tower.lean#L269) constructs a tower from an ultrafilter disjoint from the ideal. It proves that every union of levelwise small subsets of that tower is small.
3. [Ideal/FactA.lean](lean/Ideal/FactA.lean#L217) proves the Baire property for closed projections with Baire-space witnesses, including nonseparable input spaces. [Ideal/FactB.lean](lean/Ideal/FactB.lean#L221) proves that a downward relation with the Baire property and comeager sections is comeager in the product.
4. [Ideal/Rows.lean](lean/Ideal/Rows.lean#L50), [Ideal/Cylinders.lean](lean/Ideal/Cylinders.lean#L134), and [Ideal/Transition.lean](lean/Ideal/Transition.lean#L109) encode row choices and extend the witness-prefix invariant. [Ideal/Cover.lean](lean/Ideal/Cover.lean#L19) turns the ultrafilter-by-ultrafilter options into a finite cover modulo the ideal.
5. [Ideal/State.lean](lean/Ideal/State.lean#L23) proves every path has small output. [Ideal/Path.lean](lean/Ideal/Path.lean#L195) uses two applications of the Ramsey property to obtain a positive path. The contradiction is assembled in [Ideal.lean](lean/Ideal.lean#L21).

The written proof and the Lean proof use the same contradiction and the same row and category principles. The formal proof parametrizes the analytic ideal directly and uses a finite-subset fitting invariant in place of the paper’s compact hereditary family presentation. It also packages the category argument for more general discrete ordered factors. These are changes of intermediate representation. The hypotheses and conclusion at the theorem endpoints agree.

For exact versions, imports, and replay commands, see the [Lean project guide](lean/README.md). The declarations above use only a subset of classical choice, propositional extensionality, and quotient soundness according to the Lean audit. Formal checking, conventional proof, literature status, and independent mathematical review have separate scopes.

## Supporting results

The supporting note gives three related arguments.

- [$`P^+`$ extension obstruction and countable intersections](supporting-results.md#p-plus-extensions-and-countable-intersections) proves that a tall analytic $`q^+`$ ideal has no proper $`P^+`$ extension. It follows that no countable nonempty intersection of tall $`F_\sigma`$ ideals is Ramsey.
- [Alternate $`\Pi^0_4`$ proof](supporting-results.md#an-alternate-finite-entry-proof) gives a separate proof for tall $`G_{\delta\sigma\delta}`$ ideals using finite entries in rows. The analytic theorem already implies its conclusion.
- The [hereditary Borel formula](supporting-results.md#a-hereditary-borel-formula) is a classical consequence of Dyck’s separation theorem. The main analytic obstruction does not use it.

## Literature and scope

The original source asks about a Borel ideal and distinguishes the hereditary positive property from the ordinary property. It proves that no tall $`F_\sigma`$ ideal is Ramsey and constructs a tall coanalytic Ramsey ideal. Pelayo Gómez’s 2026 version records the same question as open and reviews the exclusions for tall $`F_\sigma`$ ideals and tall analytic P-ideals. The present theorem excludes all tall analytic ideals, including the Borel class. The known coanalytic example remains outside the theorem’s hypotheses.

The result says nothing about the ordinary Ramsey property when only colorings on $`\omega`$ are tested. It also does not classify Ramsey ideals without the tallness assumption. These are broader directions beyond the endpoint resolved here.

## References

- M. Hrušák, D. Meza-Alcántara, E. Thümmel, and C. Uzcátegui, “Ramsey type properties of ideals,” *Annals of Pure and Applied Logic* 168 (2017), 2022–2049. [Question 6.1, Theorem 4.8, and Remark 4.9](https://doi.org/10.1016/j.apal.2017.06.001).
- J. de Jesús Pelayo Gómez, “Reductions and necessary conditions for tall Borel Ramsey ideals,” arXiv:2607.12099v1 (2026). [Definition 1.1, Question 1.2, and Section 1](https://arxiv.org/abs/2607.12099v1).
- J. Grebík and Z. Vidnyánszky, “Tall $`F_\sigma`$ subideals of tall analytic ideals,” *Proceedings of the American Mathematical Society* 151 (2023), 4043–4046. [Theorem 0.1 and proof, version 1](https://arxiv.org/abs/2009.13686v1).
- A. Kwela, “On Farah ideals and beyond,” arXiv:2611.03432v1 (2026), Section 4. [Version 1](https://arxiv.org/abs/2611.03432v1).

## Acknowledgment

Mira guided this work. OpenAI GPT-6 models using Codex developed the mathematical arguments and wrote the text.
