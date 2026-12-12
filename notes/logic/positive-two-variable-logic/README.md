# Positive two-variable logic on finite words

*Mira Cult*

[Paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

This note studies monotone languages of finite words whose positions carry subsets of a finite predicate set. Monotonicity means that adding labels at existing positions preserves membership, with the word length fixed.

## Main results

### Order-only preservation

**With order alone, every monotone language definable in two-variable first-order logic has a positive two-variable definition.** The result keeps the two-variable restriction. For a finite predicate set $`P`$, write $`A=2^P`$ for the alphabet of labels. The structural signature has $`<`$ and $`≤`$. Formulas may use only the two variable names $`x,y`$, which can be rebound, and finite words include the empty word. Positive formulas use unary predicate atoms, structural comparison atoms, conjunction, disjunction, and both quantifiers. Positivity forbids negated unary predicate atoms. Structural comparisons may express the complementary order cases.

If the ordinary defining sentence has quantifier rank $`q≥1`$ and the alphabet has size $`s=|A|`$, one positive definition has rank at most

```math
1+(D(q,s)-1)^2,\qquad D(q,s)=\sum_{h=0}^{\min(q,s)}2^h\binom qh\binom sh.
```

The [paper](paper/paper.pdf) proves the rank bound by covering each word with finitely many marked-gap products that preserve its ordinary rank-$`q`$ theory, then separating accepted and rejected products. For a pair of products, either their marks can be aligned to produce pointwise comparable words, or a path through the cut pairs builds a positive separator while retaining only one position at a time. Monotonicity rules out the first alternative between the two covers. The [order page](manuscripts/order.md) records the product lemma and its membership and separation consequences. This strengthens the positive unrestricted-variable consequence of [Iosti, Kuperberg, and Moreau, Theorem 35 and Corollary 36](references.md#iosti-kuperberg-and-moreau-2025).

### Successor counterexample

**Successor changes the answer.** In the signature with order, successor, and the complement of successor, there is a monotone language over one predicate definable in two-variable first-order logic but not definable by any positive first-order sentence, even with no bound on the number of variables. The [paper](paper/paper.pdf) gives a first-error construction over three predicates, proves monotonicity and ordinary two-variable definability, and then encodes it with one predicate. The full statement and argument are summarized in the [successor page](manuscripts/successor.md).

## Positive-fragment membership

The positive-fragment membership problem takes an automaton for a language over $`2^P`$ and asks whether that language has a positive two-variable definition in the selected signature. For every fixed nonempty predicate set, the decision complexity is as follows.

| Signature and input | Complexity | Scope |
| --- | --- | --- |
| Order alone, deterministic automata | NL-complete | Hardness holds with either monotonicity or ordinary two-variable definability promised separately. |
| Order alone, nondeterministic automata | PSPACE-complete | The same separate promise robustness holds. |
| Order with successor and its complement, deterministic automata | NL-complete | Hardness persists when monotonicity and ordinary two-variable definability both hold. |
| Order with successor and its complement, nondeterministic automata | PSPACE-complete | The same simultaneous promises are allowed. |

The order-only algorithm tests ordinary two-variable definability and monotonicity. A stronger procedure decides whether two arbitrary regular languages can be separated by a positive two-variable sentence. With successor, a finite-window criterion yields two tests over walks of overlapping windows. A monotone Boolean combination of positive tests need not be positive two-variable definable, even on one predicate. The [Boolean example](manuscripts/boolean-gap.md) is positive with three variables and shows how the successor membership test detects the obstruction. See [order-only membership](manuscripts/order-complexity.md), [successor membership](manuscripts/successor-membership.md), and [successor complexity](manuscripts/successor-complexity.md).

When the predicate set is empty, only structural order tests remain. In either signature, the definable languages are finite or cofinite. Membership is L-complete on deterministic automata and coNP-complete on nondeterministic automata. The order-only and successor algorithms, including the reductions, are given in [order-only complexity](manuscripts/order-complexity.md#no-unary-predicates) and [successor complexity](manuscripts/successor-complexity.md).

## Rank and automaton size

The preservation theorem gives polynomial rank bounds for each fixed alphabet. Several constructions locate their growth.

- With one predicate, the worst positive rank needed for ordinary rank $`q`$ is $`Θ(q^3)`$. The [lower construction](manuscripts/binary-lower.md) uses two padded words whose endpoint constraints force a parity shift through repeated rounds. The [upper proof](manuscripts/binary-upper.md) refines the product separator by retaining only strategically useful alignment steps.
- On a fixed alphabet of size $`s≥4`$, the current general bounds are $`Ω_s(q^{s+1})`$ and $`O_s(q^{2s-1})`$. The [lower construction](manuscripts/alphabet-lower.md) combines long periods with lexicographic comparisons. The [upper construction](manuscripts/alphabet-upper.md) partitions products into short segments and charges the remaining separator moves. A [conditional four-letter refinement](manuscripts/four-letter-sparse.md) gives rank $`O((g+1)^{2/3}q^{20/3}\log^2 q)`$ for a product pair when its cut-color data has $`g`$ nonempty gap lines with a rise. In particular it saves a power when $`g=O(q^β)`$ for fixed $`0≤β<1/2`$. This condition does not cover arbitrary product pairs. On a three-letter chain, a nested construction gives the sharp order $`Θ(q^5)`$ in [chain-five](manuscripts/chain-five.md).
- For the product separator itself, the rank has optimal order in the two marker counts. A six-predicate construction forces rank at least $`t(n-1)/2`$ for products with $`3t-1`$ and $`n`$ markers, even when every original gap permits just one repeated letter. On two predicates there is a quadratic lower bound. With one predicate and singleton gap alphabets, the worst rank is $`Θ(mn)`$ for all $`m,n≥2`$, and is at most two if either count is one. See [product rank](manuscripts/product-rank.md), [two-predicate lower bounds](manuscripts/two-bit-product.md), and the [binary construction](manuscripts/binary-product.md).
- For two individual nonempty words on a fixed alphabet, [two shortest-path tables](manuscripts/exact-cut-rank.md) compute the least positive separating rank in $`O(mn)`$ time for lengths $`m,n`$. If the minimum rank is finite and equals $`r`$, a separator uses at most $`2r-1`$ quantifiers. This quantifier bound is attained at every $`r`$, even when the competing formulas may use negation.
- For a fixed nonempty predicate set, the largest finite ordinary rank on $`n`$-state deterministic automata is $`Θ(n)`$. On nondeterministic automata it is $`2^{Θ(n)}`$. The largest finite positive rank on nondeterministic automata is also $`2^{Θ(n)}`$. The fixed-alphabet upper bound gives deterministic positive rank $`O_s(n^{2s-1})`$, while for one predicate the exact order is $`Θ(n^2)`$. The lower bounds hold on monotone languages. Proofs are in [automaton rank](manuscripts/automaton-rank.md) and [binary deterministic rank](manuscripts/binary-dfa-rank.md).

## Regular-language separation

Order-only positive separation of two regular languages is decidable, whether or not the inputs are monotone. The proof replaces ordinary rank equivalence by a finite family of marked-gap relations and then pumps all repetition thresholds in one finite graph. For fixed predicates, nonseparability of two explicitly given nondeterministic automata is NL-complete. The algorithm and its rank approximation are developed in [positive separation](manuscripts/separation.md).

With successor, separation of two arbitrary regular languages is complete for the recursively enumerable languages under computable many-one reductions, for each fixed nonempty predicate set. Hardness holds even when one input is fixed. The proof encodes alternating portions of a machine computation as packets and uses independent window insertions to realize comparisons at each finite rank. Boolean combinations of positive sentences remain r.e.-complete for one predicate even with disjoint inputs, an upward-closed first input, and a fixed downward-closed second input. A separate reduction gives hardness with both inputs ordinary two-variable definable. Ordinary $`\mathrm{FO}^2(<,+1)`$ separation is decidable (Place and Zeitoun, [Corollary 5](https://drops.dagstuhl.de/opus/volltexte/2015/4949/pdf/49.pdf#page=7)); the completeness result here concerns predicate-positive separators. See [successor separation](manuscripts/undecidable-separation.md), [Boolean separation](manuscripts/boolean-hardness.md), and [two ordinary inputs](manuscripts/boolean-ordinary.md).

Several useful successor cases remain decidable. Separation is decidable when at least one input language is contained in a bounded expression $`w_1^*\cdots w_n^*`$. The [bounded-input proof](manuscripts/bounded-separation.md) synchronizes periodic phases. It is also decidable when the unclassified words outside the two languages form a bounded language, including after upward and downward closure ([bounded gap](manuscripts/bounded-gap.md)). [Positive maps](manuscripts/mapped-gap.md) extend this method to examples where all three parts grow exponentially. Given regular $`X,Y`$, it suffices that either $`X`$ is ordinary two-variable definable and upward closed or $`Y`$ is ordinary two-variable definable and downward closed. The [one-sided procedure](manuscripts/simultaneous-one.md) decides separation under either promise alone. For an ordinary definition on windows of fixed radius, [a polynomial window radius](manuscripts/simultaneous-radius.md) suffices at fixed alphabet size, giving an EXPSPACE upper bound. A fixed language and linear-state family already require quadratic radius and positive rank, even with one predicate ([radius lower bound](manuscripts/radius-lower.md)). When a deterministic automaton has an ordinary two-variable definition on windows, [radius $`O(n^5)`$](manuscripts/ordinary-radius.md) suffices.

Covering and interpolation give further boundaries. Place and Zeitoun's general Covering Problem gives an algorithm for ordinary FO² covering ([2016, §2, §5.3, Theorem 19](https://drops.dagstuhl.de/storage/00lipics/lipics-vol058-mfcs2016/LIPIcs.MFCS.2016.77/LIPIcs.MFCS.2016.77.pdf)); the fixed-language hardness here is for the predicate-positive successor fragment ([covering](manuscripts/covering-center.md)). In contrast, order-only positive separation yields [Lyndon interpolation with prescribed predicate polarities](manuscripts/interpolation.md). With successor, existence of a Lyndon interpolant is undecidable even for a valid implication with one common predicate ([successor interpolation](manuscripts/interpolation-successor.md)).

## Simultaneous comparisons on finite graphs

Several results study finite families of positive comparisons between regular languages, organized by a finite directed graph. A comparison at rank $`k`$ asks for a positive sentence of rank at most $`k`$ that holds in the lower language and fails in the upper one. The constructions often allow ordinary definitions on windows of a fixed radius.

- [Guarded Horn systems](manuscripts/horn.md) admit a finite-tree criterion for simultaneous definitions and finite covering, with NL decision bounds at fixed inputs. [Bounded exceptions](manuscripts/escape.md) can be synthesized when a common bounded expression controls the exceptional words.
- On directed acyclic graphs, a forest of cover relations admits a decision procedure for simultaneous comparisons at all ranks. A cycle gives co-r.e.-completeness for a sufficiently large fixed alphabet, even with source and sink languages promised definable and monotone. The core reduction is in [graph hardness](manuscripts/graph-hardness.md). The [promise version](manuscripts/graph-promises.md) supplies the additional input properties.
- For arbitrary directed graphs, [mutual comparison](manuscripts/mutual.md) contracts strongly connected components and applies the forest-versus-cycle dichotomy to the cover graph of the reachability order. At fixed radius it also supports [Boolean and mixed Horn synthesis](manuscripts/mutual-rules.md).
- With one predicate and order alone, the all-ranks problem is PSPACE-complete on arbitrary input graphs, with explicit automata ([binary graph comparison](manuscripts/binary-graph.md)). For forests, [common representatives](manuscripts/forest-gluing.md) yield a quantitative bound, and [forest classification](manuscripts/forest-classification.md) identifies when they exist. On one predicate, [a coloring test](manuscripts/forest-rank-two.md) detects whether the first failure occurs at ordinary rank two or three.
- Under successor, simultaneous separation has a computable common window radius under ordinary definability and monotonicity promises on both sides ([two-sided procedure](manuscripts/simultaneous.md)). [Path lifting](manuscripts/simultaneous-transfer.md), [alternating intervals](manuscripts/simultaneous-flat.md), and [terminal guards](manuscripts/simultaneous-terminal.md) supply its proof. A [radius theorem](manuscripts/simultaneous-radius.md) gives a polynomial bound at fixed alphabet size. For simultaneous comparisons on a graph, one common radius exists when each edge has at least one bounded endpoint. This gives decision procedures on oriented forests and finite-covering criteria when the covered language or every language to avoid is bounded ([bounded forest](manuscripts/bounded-forest.md)).

## Window patterns

Monotonicity has useful consequences for local and piecewise-testable languages. [Local threshold tests](manuscripts/ltt-preservation.md) preserve positive two-variable definability. Classical LTT separation is a related but different problem ([Place, van Rooijen, and Zeitoun 2014, §3, Theorem 2](https://lmcs.episciences.org/1163/pdf)). Every monotone piecewise-testable language defined on windows has a positive three-variable definition ([three-variable theorem](manuscripts/pt-positive-three.md)), and [a one-predicate example](manuscripts/pt-counterexample.md) shows that three variables can be necessary. For counts of scattered patterns, [two-run tests](manuscripts/pt-two-runs.md) give an interval criterion, and [shape criteria](manuscripts/pt-shapes.md) locate the two-variable boundary. For overlapping pattern sets, the criteria differ depending on whether the pattern map may emit a blank ([overlap with a blank](manuscripts/pt-overlap.md), [total maps](manuscripts/pt-total.md)).

## Examples and reproducibility

The [code guide](code/README.md) explains the small product separator, finite examples, rank-game replays, the diagonal calculation, and an alternating-stage example. It gives commands and exact scopes for each script. These computations check displayed finite instances and implementation behavior. The general theorems have conventional mathematical proofs in the linked manuscripts.

## Open directions

Two quantitative questions remain open in this collection. For Boolean alphabets with at least four letters, the lower and upper exponents for positive rank are not known to match. For successor separation with one ordinary-definable monotone input, a quadratic lower bound and a polynomial upper bound leave the sharp growth of the required window radius unresolved.

## References

The [bibliography](references.md) identifies the cited sources and exact locators. The preservation question and membership problem were posed in [Iosti, Kuperberg, and Moreau](references.md#iosti-kuperberg-and-moreau-2025). The one-predicate successor example is compared with the broader counterexamples in [Kuperberg's paper](references.md#kuperberg-2023).

Mira guided this work. OpenAI GPT-6 models using Codex developed the mathematical arguments and wrote the exposition and code.
