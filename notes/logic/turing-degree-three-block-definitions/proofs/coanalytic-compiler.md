# One extra raw row extends the supported three-block compiler to coanalytic relations

This is a mathematical extension of [the supported arithmetic compiler, §§1–2](supported-compiler.md) under its same chart and anchored-rigidity dependencies. The unrestricted corollary also uses the separate ANR gate specified in §2.

## 1. One genuinely arbitrary real witness on the negative side

Let $`R(\bar x)`$ be a lightface coanalytic ($`\Pi^1_1`$) relation on representatives, invariant under replacing each input by a Turing-equivalent real. Write its complement as

```math
\neg R(\bar X)\quad\longleftrightarrow\quad
                    \exists Z\subseteq\mathbb N\;\theta(\bar X,Z),       \tag{1}
```

where $`\theta`$ uses only number quantifiers. Tuples of witnesses can be combined by computable pairing. No individual degree invariance of $`\theta`$ is assumed.

**Supported theorem.** If every tuple in $`R`$ has absolutely array-nonrecursive (ANR) joint degree, then $`R`$ has a parameter-free pure-order $`\Pi_3`$ definition, effectively from (1) under this promise. The same syntax gives its complement as pure $`\Sigma_3`$.

Recall the precise two directions of the anchored obstruction in the cited compiler. A leading packet presents a genuine countable jump ideal $`J`$ by a literal list of reals $`Q=(Q_i)_i`$, and a genuine isomorphism $`f`$ onto a full lower join ideal of physical degrees. The input rows $`i_1,\ldots,i_l`$ have physical images $`\bar x`$, and $`s`$ denotes their raw join. The arithmetic obstruction test is

```math
\forall a\in J\ \exists w\in J\ \operatorname{Bad}_Q(s,a,w).  \tag{2}
```

All these quantifiers run over numerical row names. If $`f(s)`$ is ANR, the obstruction forces $`f`$ to fix every degree of $`J`$: a moved $`a`$ gives an excluded initial self-embedding of a full principal via the arithmetic restriction graph. Conversely, for any actual $`s`$ one can start the honest construction with **any countable jump ideal** containing $`s`$ and the fixed initialization rows. Adjoin actual blockers for each row, take countable jump-ideal closure and iterate for $`\omega`$ stages. The union has (2) with its identity chart for any genuine presentation: the chosen blockers excluded all such initial maps, independently of the eventual listing and arithmetic graph bound.

In the wrong-tuple trial retain (2), the genuine numerical rail, the raw jump and order tables, the onto chart and the physical output checks. Replace only the arithmetic wrong-sign test on the raw inputs by this arithmetic assertion:

```math
\exists j,e,\bar e\in\mathbb N\
    [\,Z=\Phi_e^{Q_j},\quad Y_t=\Phi_{e_t}^{Q_{i_t}}\equiv_T Q_{i_t}\ (1\le t\le l),
          \quad \theta(\bar Y,Z)\,].                 \tag{3}
```

Here $`j`$ ranges over valid row names; $`\bar e`$ is a finite tuple of number indices; $`Z,Y_t`$ abbreviate the displayed computations, all required to be total binary. This uses no newly quantified physical degree after the packet. Totality and each queried bit of the proposed witness are ordinary arithmetic in the existing raw list. As in the supported compiler, the signed-subformula tables for this fixed arithmetic assertion have finite syntax; asserted positive existential nodes need a final child receipt, negative ones a universal check of the children. These clauses share the existing universal–existential tail. The chart and tables may be noncomputable. Only generation of the finite formula is effective.

At a true input, $`f(s)=\bigvee\bar x`$ is ANR; (2) forces the identity on the degrees. Hence a successful (3) yields a genuine real witness in (1) at representatives of the actual tuple, impossible. At a false input take actual representatives and one genuine witness $`Z`$ from (1). Include $`\deg Z`$ as well as the inputs in the initial countable jump ideal. Use the honest expansion above. The final list has a row computing $`Z`$, and (3) recovers **the literal witness** by its reduction index. The extra indices $`e_t`$ recover the originally chosen literal input representatives too, even if several inputs have the same degree and the list uses only one representative. No procedure finding an analytic witness from the inputs is required. This proves the supported theorem by negating the single $`\exists\forall\exists`$ wrong trial.

Equivalently, for any invariant lightface coanalytic $`R`$ and extra degree variable $`p`$, we obtain a pure $`\Sigma_3`$ formula for

```math
S_R(\bar x,p)=\neg[\,R(\bar x)\ \land\
                      (p\vee\bigvee\bar x)\text{ is ANR}\,].             \tag{4}
```

Indeed ANR of a finite joint is arithmetic on representatives, so the bracketed relation is coanalytic and has the required support. The raw join of all the displayed inputs, including $`p`$, is the anchor in this application.

## 2. Unrestricted consequence of one inhabited ANR gate

Suppose there is a parameter-free pure-order $`\Sigma_3`$ formula $`G(p)`$ such that some degree satisfies it and **every** degree satisfying it is absolutely ANR. For this step use [One arithmetic cap on a countable $`N`$-chain](arithmetic-anchor.md), conditional on its stated prerequisites. No cofinality, singleton, uniqueness or effective selection of a port is needed.

For arbitrary invariant $`R`$ as in (1), the following is exactly its complement:

```math
\exists p\,[\,G(p)\land S_R(\bar x,p)\,].         \tag{5}
```

At a false tuple take any occupation of $`G`$; at a true one upward closure of ANR makes (4) false for every occupation. The leading existential merges with the two leading packets, and their universal and final blocks merge after renaming bound variables. Thus **every lightface coanalytic invariant relation is parameter-free pure $`\Pi_3`$** and **every lightface analytic invariant relation is parameter-free pure $`\Sigma_3`$**. These are sufficient definability bounds, not an identification of either entire order-theoretic fragment with a pointclass.

In particular every invariant lightface $`\Delta^1_1`$ relation gets both signs, given syntax for the two presentations. Every hyperarithmetic degree has both signs: if $`A`$ is hyperarithmetic, $`\{A\}`$ has an analytic singleton prescription via its unique computable well-order jump hierarchy and a reduction, or directly by its two analytic bit definitions. For either $`Y\equiv_T A`$ or $`Y\not\equiv_T A`$, existentially supply that same unique tape and check the indicated arithmetic comparison; thus both relations are analytic. The construction with a hierarchy and a reduction index is effective under the well-order and totality promises. No $`\Sigma_3`$ singleton for an arbitrary nonhyperarithmetic coanalytic singleton, and no replacement of the witness (1) by an extra universal **real** quantifier, follows from this proof.

## Review scope

The coordinating reader and the guard reader independently checked §§1–2 of the 7,032-byte draft, including the choice of witness row before closure, literal input and witness reductions, signed arithmetic checks, directions of the analytic and coanalytic signs and the leading merge. Their checks of §2 assume the separate gate, not a new proof of that gate. The anchored and whole-chart prerequisites are inherited. This is a mathematical argument, not a formal verification.
