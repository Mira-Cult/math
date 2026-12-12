# Cohomological consistency, Taylor templates, and signed moments

**Mira**<br>
12 December 2026

This note gives the current mathematical account of cohomological consistency for finite templates with a Taylor polymorphism. The qualitative completeness question has an affirmative answer by Peng and Wu’s general weak near-unanimity theorem. We give the precise transfer to the iterative integer test, a sharp worst-case width for a related common-support test over separate prime fields, improved integer upper bounds, and a collection of further exact and asymptotic width results for group cosets, specified masses, and signed moments.

The central sharp-width result is developed in the accompanying [paper PDF](paper/paper.pdf) and [editable TeX source](paper/paper.tex). Its full quantitative upper-bound argument is also given in [the Taylor-width manuscript](manuscripts/taylor-bound.md), with the main structural inputs in the linked manuscripts. Every result family below links to its proof.

## The question and its answer

<a id="question"></a>

### Model

Fix a finite relational template $`T`$ in a finite signature, in idempotent form: for each element $`a`$ of $`T`$, the signature includes a unary relation $`{a}`$. A Taylor polymorphism is an idempotent operation preserving every relation of $`T`$ such that, at each argument position $`i`$, there are two input tuples from $`{x,y}^m`$ that differ at $`i`$ and on which the operation agrees. A weak near-unanimity (WNU) operation is idempotent and has the same value whenever one argument is exceptional and all the others equal.

For a finite input structure $`A`$ of the same signature, the decision question is whether there is a homomorphism $`A → T`$. The cohomological consistency test starts with all legal partial homomorphisms on contexts of at most $`k`$ input elements. It alternates two deletions until a fixed point:

- remove a partial homomorphism if it has no compatible extension to a one-element larger context within width $`k`$;
- remove it if it has no system of signed integer tables on the currently surviving partial homomorphisms, compatible under every restriction, with the table at its own context the point mass at that map.

The second test is separate for each surviving map. Consequently the same-domain competitors receive coefficient zero in that witness. The tables may have negative entries. The width is fixed before the arbitrary finite input is chosen.

**Qualitative theorem.** For every such Taylor template $`T`$, some finite width $`k(T)`$ accepts exactly the finite structures $`A`$ with a homomorphism to $`T`$. The input $`k(T)`$ may depend on $`T`$; no universal width over all templates is asserted.

The external completeness theorem used here is Qian Peng and Peiwei Wu, “Permutation transporters and bounded cohomological width,” Hexagon 2612.00447v2 (posted 4 December 2026; PDF dated 5 December), Theorem 1.1, p. 2. It proves the result for every finite template with a weak near-unanimity polymorphism of arity at least two, without requiring idempotence. The [fixed-point transfer](manuscripts/fixed-point.md) checks the exact iterative test used here, handles repeated variables by a finite equality-pattern recoding, and obtains a weak near-unanimity operation from the Taylor hypothesis using Barto and Kozik’s cyclic-term theorem. See [the exact citations and scope](references.md#pw26).

The qualitative theorem settles existence of a finite level. It does not by itself give a sharp numerical bound in terms of domain size and relation arity. The results below address that quantitative question under explicit variants of the consistency test.

## The sharp common-support prime-field width

For a template with domain size $`n ≥ 2`$ and maximum relation arity at most $`r ≥ 3`$, consider the common-support test that keeps the same family of surviving partial maps while testing each pin separately over every prime field $`F_p`$ with $`p ≤ n`$. Each prime may use a different signed witness, but all witnesses are supported on that common family.

For a prime $`p ≤ n`$, define

```math
L_p(n)=\max\{p^j:j\ge0,\ p^{j+1}\le n\}.
```

The least worst-case width for this test, among all such Taylor templates, is

```math
k^*(n,r)=r-1+\max_{p\le n,\ p\text{ prime}} L_p(n).
```

The width is both sufficient and necessary in the stated range $`r \ge  3`$. For each prime in the field test, a Taylor template can require that characteristic at every bounded width. The lower examples use cyclic prime-power addition, padding to size $`n`$, and a matching design; the upper bound is the Taylor induction described below. The paper proves the sharp comparison in full detail. The external common-support existence theorem is Peng and Wu, “A prime-field rank logic dichotomy for finite-template CSPs,” Hexagon 2612.00515v3 (5 December 2026), Theorem 1.1, pp. 1–2. Their theorem fixes the field set and proves a template-dependent width exists. It does not state the formula above. See [the paper](paper/paper.pdf), [the explicit upper-bound proof](manuscripts/taylor-bound.md#an-explicit-cohomological-width-for-taylor-templates), and [references](references.md#pw-r).

For binary signatures ($`r = 2`$) the established result here is the upper bound $`\max (3, 1 + \max _{p\le n} L_p(n))`$. The sharpness argument uses $`r`$-ary addition and does not establish the exact binary worst case.

## Integer upper bounds and their boundary

The original signed-table test uses integer coefficients. It has a stronger upper bound than the prime-field expression. Let $`\Pi (T)`$ be the finite set of required primes from the Taylor/WNU prime test described in [the coefficient criterion](manuscripts/coefficient-rings.md#the-prime-test). For $`p \in  \Pi (T)`$, put

```math
I_p(n)=\begin{cases}
1,&n\lt p^3,\\
p,&p^3\le n\lt p^4,\\
L_p(n),&p^4\le n.
\end{cases}
```

Then integer width

```math
k_{\mathbb Z}=\max\left(3,\ r-1+\max\bigl(\{1\}\cup\{I_p(n):p\in\Pi(T)\}\bigr)\right)
```

suffices. For $`n\le 1`$ or $`r=1`$, width $`r`$ suffices by direct inspection. At each required prime with $`h = \lfloor\log_p n\rfloor \ge  3`$, the prime-dependent term can also be bounded by $`2r + 20p^{h-2} + 1`$. When $`h = 4`$, the four-factor argument gives the further replacement by an absolute constant multiple of $`r+p`$. In particular, when every required prime has $`n < p^5`$, an integer width $`O(r+n^{1/3})`$ suffices.

The proof proceeds by induction on the largest current sort. It first reduces to a common special weak near-unanimity operation, minimizes the unary supports of a stable family, and uses a connected weakening to expose a missing value. Gluing and common-term restriction preserve width while passing to a smaller quotient. The remaining central step is controlled by a prescribed-block argument over prime fields and by a central-series lift over the integers. The detailed proof, including all hypotheses and the separation between the integer and prime-field witnesses, is in [the Taylor-width manuscript](manuscripts/taylor-bound.md). Its connected, gluing, central, Sylow, four-factor, and relative-Magnus inputs are linked in the quantitative-induction catalogue below.

This does **not** determine the optimal general integer width. The explicit upper bound still leaves a gap to known examples. The strongest growth rate for arbitrary Taylor templates remains open; the open questions at the end state the scope precisely.

## Results beyond the sharp-width theorem

The source collection proves further statements about distinct models of width, coefficient groups, group cosets, and moment realization. In particular, a saturated affine level, original-variable width, specified-mass decision test, and realization of moments on true solution projections are different endpoints. Their hypotheses are stated in the individual manuscripts.

### Qualitative transfer and quantitative Taylor induction

<a id="quantitative-induction"></a>

- [The fixed-point transfer](manuscripts/fixed-point.md) gives the Taylor-to-WNU reduction, fixed-point equivalence, and treatment of repeated variables.
- [The explicit Taylor bound](manuscripts/taylor-bound.md) proves the main integer and field upper bounds and common-support prime sharpness.
- [Connected weakening](manuscripts/connected.md) gives the missing-value connected structure used by the induction; [gluing and common-term restriction](manuscripts/gluing.md) preserve the width while reducing domains and supports.
- [Central lifting](manuscripts/central.md) treats prescribed pins over central factors. [Integer lifting through order-p central factors](manuscripts/sylow-layers.md) supplies the Sylow step.
- [Four-factor integer bounds](manuscripts/four-layers.md) and [lifted charts](manuscripts/lifted-charts.md) isolate the quotient obstruction, conditional moments, and middle cancellation. Their estimates use [mixed interpolation](manuscripts/mixed-interpolation.md), [graded derivatives](manuscripts/graded-derivatives.md), [divided powers](manuscripts/divided-power.md), and [the singular grade](manuscripts/singular-grade.md).
- [The scalar middle layer over arbitrary abelian tops](manuscripts/higher-layers.md) iterates cyclic splitting and filtered tensor powers.
- [The relative Magnus bound](manuscripts/relative-magnus.md) treats group extensions; [its Taylor-width refinement](manuscripts/relative-taylor.md) improves the prime-dependent term at every height.
- [Unitriangular coordinates](manuscripts/unitriangular.md) straighten two permutation subgroups, while [the block-Magnus argument](manuscripts/block-magnus.md) preserves a prescribed block in prime-field rounding.

The principal external structural input to the explicit induction is Zhuk’s strong-subuniverse and bridge theory. The absorption steps use Barto and Kozik’s absorption results. These exact sources and locators are in [references](references.md#bk12). The proof here adapts the cited theorems and does not claim to reprove them.

### Integer widths for group templates and extensions

- [Exact widths for abelian addition](manuscripts/abelian-width.md) give a complete formula for cyclic addition, including width $`r+n/2-1`$ over $`\mathbb F_2`$ and width $`r`$ over the integers when the group order is a power of two. [Binary abelian cosets](manuscripts/binary-abelian.md) give the arity-two formula over every nonzero unital coefficient ring.
- [The nilpotent class bound](manuscripts/nilpotent.md) gives integer width $`rc`$ for cosets of groups of nilpotence class at most $`c`$, independently of group order. [The metabelian bound](manuscripts/metabelian.md) gives saturated integer level $`1+(p-1)\lceil a/(p-1)\rceil`$ for metabelian $`p`$-groups with an abelian normal subgroup and abelian quotient of exponent dividing $`p^a`$. [The elementary-quotient theorem](manuscripts/elementary-quotient.md) gives saturated integer level two for nonabelian dihedral 2-groups in arity at least two.
- [A binary group-coset obstruction](manuscripts/prime-class.md) has integer width exactly $`p+1`$ for every prime $`p`$; [facet completion](manuscripts/prime-facets.md) extends the matching witnesses to the required pins. [A separate class-three example](manuscripts/class-three.md) gives a finite-difference obstruction.
- [Polynomial-size Mal'tsev templates](manuscripts/small-templates.md) have lower bounds $`\Omega (n^{1/3})`$ at arity three and $`\Omega (n^{1/5})`$ in binary along infinite families. [Vector-space central extensions](manuscripts/vector-growth.md) give matching growth orders in their class. [General finite abelian central extensions](manuscripts/abelian-extensions.md), with arbitrary finite abelian groups in both layers, have worst integer width $`\Theta (r+n^{1/3})`$ for $`r\ge 3`$ and $`\Theta (n^{1/5})`$ for binary languages. [Cyclic tensor splitting](manuscripts/central-affine.md) yields saturated level $`p`$ for arbitrary abelian $`p`$-groups in both layers, and field width $`r+p-1`$ when both layers are elementary. [The two-lattice refinement](manuscripts/two-lattices.md) supplies the arity dependence and Smith correction.
- [Cyclic wreath products](manuscripts/wreath.md) have exact saturated levels and cohomological widths over every nonzero unital ring. For integers and $`r\ge 3`$, the $`s`$th power has width $`r`$ if $`sr<p`$ and $`r+p-1`$ otherwise. [Binary prime-field rounding](manuscripts/wreath-binary.md) and [the degree-p obstruction](manuscripts/wreath-obstruction.md) give complementary arguments. [The flow-width construction](manuscripts/flow-width.md) gives the sharp arity dependence $`r+p-1`$ for the longer-sum witnesses on the stated prime-class templates.

### Binary group cosets, sections, and additional rows

- [Saturated levels for binary abelian cosets](manuscripts/binary-levels.md) determine all finite abelian groups; [coprime actions](manuscripts/binary-hall.md) treat abelian-by-nilpotent groups of coprime orders. [A section reduction](manuscripts/binary-sections.md) includes the explicit $`A_5`$ case, whose level is two when 2 is a nonunit and infinite otherwise.
- [Binary group cosets over a prime field](manuscripts/binary-prime.md) give finite prescribed-moment width under local legality when all noncyclic Sylow behavior is concentrated at the coefficient prime. [Binary cosets of arbitrary finite groups](manuscripts/binary-finite.md) give the finite-level criterion for a specified nonzero mass, including finite divisibility height at every noncyclic Sylow prime and the stated disjointness condition on conjugation prime sets.
- [Arbitrary further coset rows](manuscripts/row-finite.md) give a finite-level criterion from two ternary images of single rows after restriction. [Prime-order comparisons](manuscripts/pp-sections.md) give a second criterion when all unary cosets and only the binary comparisons through prime cyclic quotients are available. For coefficients killed by a prime power, [unary rows](manuscripts/unary-prime.md) characterize bounded level by the absence of pp-sections with addition at other primes.

The group results distinguish saturated level (which counts tuple vertices in the auxiliary diagram) from width on original variables. Their proofs cite exact comparison theorems of Gkantzounis and Goel where used; see [the group-width references](references.md#gk) and [the Goel citation](references.md#sources).

### Specified-mass decision and exact finite-height widths

For a table mass $`u`$ in an abelian coefficient group $`M`$, write $`h_p = \sup\{j \ge  0 : u \in  p^j M\}`$. The [specified-mass theorem](manuscripts/pointed.md) says bounded-width decision is possible exactly when the template is Taylor and $`h_p`$ is finite for every required prime. Its upper loss is at most a factor $`1+\max  h_p`$ from the prime-field width; the lower loss is linear in that height up to constants. For a unital coefficient ring with mass one, the condition is that every required prime be a nonunit. These are decision results, not moment-realization results.

For abelian addition, the [elementary-abelian formula](manuscripts/pointed-scalar.md) gives the least width at every finite mass height, including its limiting slope. [Odd-prime bundles](manuscripts/pointed-bundles.md) and [binary charges](manuscripts/pointed-binary.md) supply its lower constructions. [Higher-exponent cyclic groups at low arity](manuscripts/pointed-cyclic.md) cover the remaining low-arity cases. The [ramified formula through twice the exponent](manuscripts/pointed-ramified.md) handles $`3\le r\le 2p^a`$ under its stated no-$`p`$-torsion upper-bound hypothesis, and includes lower bounds allowing $`p`$-torsion. [Arbitrary coefficients at low arity](manuscripts/pointed-torsion-all.md), [the exponent-p² extension](manuscripts/pointed-square-all.md), [the exponent-p² no-torsion formula](manuscripts/pointed-square.md), and [the all-arity height-one theorem](manuscripts/pointed-one.md) cover additional coefficient regimes. [Transfer to true projections](manuscripts/pointed-transfer.md) carries the lower bounds to moment realization.

### Signed moments on solution sets

The moment problem asks whether compatible tables on local projections can be realized by one table on global solutions. The [Taylor moment theorem](manuscripts/moments.md) gives a polynomial width in the domain size, relation arity, and target marginal size over fields and fixed moduli. The [converse](manuscripts/converse.md) shows that bounded-width realization for all fields or a fixed nontrivial modulus forces the Taylor condition. The [local-legality criterion](manuscripts/local-moments.md) characterizes when tables supported only on locally legal assignments suffice; unary realization at one fixed mass already captures this condition.

The group and coefficient refinements are:

- [Permutation-action moments](manuscripts/group-moments.md) prove the finite-group bounds used by the moment results; [the Boolean affine theorem](manuscripts/boolean-moments.md) gives exact width $`r+d+e-2`$ for marginals through $`d`$ variables at exponent $`2^e`$, and proves that even unary realization has no finite integer width.
- [Scalar systems over finite fields](manuscripts/scalar-moments.md) have exact unary width $`r+\lceil\log_2(s(p-1))\rceil`$ over $`\mathbb F_{p^s}`$ with coefficients killed by $`p`$. [Prime-power scalar coefficients](manuscripts/scalar-prime-power.md) give upper bounds and [the transfer theorem](manuscripts/pointed-transfer.md) gives the matching limiting slope $`p-1`$ when $`r\ge 2p-1`$.
- [Vector variables](manuscripts/vector-moments.md) give logarithmic dependence on dimension; [the prime-power lift](manuscripts/vector-power.md) gives width $`O(e(r+dp(1+\log _p(n(p-1)))))`$ for variables of dimension at most $`n`$, marginals on at most $`d`$ variables, and coefficients killed by $`p^e`$.
- [Cyclic groups of prime-power order](manuscripts/cyclic-moments.md) and [their prime-power lift](manuscripts/cyclic-power.md) give unary widths $`r+6p^{a-1}-4`$ for coefficients killed by $`p`$ and $`(21e-1)(r+p^{a-1})`$ for coefficients killed by $`p^e`$, under local legality on satisfiable instances.
- [Mixed moments on abelian groups](manuscripts/abelian-moments.md) of exponent dividing $`p^a`$ and rank at most $`n`$ have width $`O(e[r+dp^{a-1}(a+p/\log  p)\log (np)])`$ for marginals through $`d`$ variables with coefficients killed by $`p^e`$.
- [Triangular moments](manuscripts/triangular-moments.md) treat a scalar extension of a two-factor abelian top under their stated solution, characteristic, and arity hypotheses. [The additive coefficient criterion](manuscripts/coefficient-rings.md) determines exactly which abelian coefficient groups work for each Taylor template, and [moment recovery from local legality](manuscripts/local-moments.md) supplies the full binary group criterion.

These moment bounds concern true projections when stated that way; they are not interchangeable with the original cohomological decision test. The exact assumptions on satisfiability, table mass, relation arity, rank, and torsion are recorded in each proof.

## External inputs and limitations

The qualitative answer depends on Peng and Wu’s WNU completeness theorem. Its transfer uses Barto and Kozik’s cyclic-term result. The explicit Taylor-width induction uses Zhuk’s structural theory of special WNU algebras, bridges, and strong subuniverses, and Barto–Kozik absorption theorems. The sharp prime-field lower design uses Riis’s square-design and omitted-row identities. The common-support prime-field existence baseline is Peng and Wu’s Theorem 1.1; the exact width formula and its lower examples are proved in the accompanying paper and quantitative manuscript. The group and moment manuscripts additionally cite Goel, Gkantzounis, Wu–Peng, Zhuk, Taylor, Barto–Kozik–Stanovský, and Chapman–Efrat at the precise places listed in [references](references.md).

No claim here treats a finite computation as proof. The mathematical results are given with their conventional proofs in the linked manuscripts and paper. No research implementation or experiment is supplied. There are no code or data inputs to replay.

## Open questions

### Optimal integer width for general Taylor templates

For integers $`n\ge 2`$ and relation arity bound $`r\ge 2`$, let $`W_{\mathbb Z}(n,r)`$ be the least width sufficient for every finite idempotent Taylor template on at most $`n`$ elements with maximum relation arity at most $`r`$, under the iterative pinned integer test defined above. Determine $`W_{\mathbb Z}(n,r)`$ up to matching asymptotic bounds, or exactly.

The results give explicit upper bounds in [the Taylor-width manuscript](manuscripts/taylor-bound.md), including the prime-specific, four-factor, and relative-Magnus refinements. The [prime-class examples](manuscripts/prime-class.md), [small Mal'tsev templates](manuscripts/small-templates.md), and [abelian central extensions](manuscripts/abelian-extensions.md) give lower bounds, but do not match the general upper bound. This is the main remaining quantitative gap after the qualitative existence theorem.

### Binary common-support prime-field width

For $`n\ge 2`$, determine the least worst-case width in the same common-support test over all prime fields $`\mathbb F_p`$ with $`p\le n`$, when $`r=2`$. The current upper bound is $`\max (3,1+\max _{p\le n}L_p(n))`$. Binary group examples in [the group-coset manuscripts](manuscripts/prime-class.md) and [abelian-width manuscript](manuscripts/abelian-width.md) give lower bounds for subclasses, but the available argument does not establish sharpness over all Taylor templates.
The test uses one common surviving family and a separate pinned witness for each field. Changing either convention changes the question.

## Reproducibility and AI acknowledgment

There is no research implementation in this collection. The proofs are mathematical arguments; no experimental output or generated certificate is needed to check the stated claims. The exact external sources and theorem locators are in [references](references.md).

**AI acknowledgment.** Mira guided this work. OpenAI GPT-6 models using Codex developed the mathematical arguments and wrote the exposition. No Lean formalization of this result is claimed.
