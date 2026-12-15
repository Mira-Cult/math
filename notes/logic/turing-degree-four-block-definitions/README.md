# Four-block definitions in the Turing degrees

*Research writeup · December 7, 2026*

The Turing degrees are equivalence classes of subsets of the natural numbers under mutual Turing reducibility. We work in the full degree structure $`\mathcal D=(\mathcal D,\le)`$, with equality and order as the only symbols; no degree constants, jump symbols, join symbols, or parameters are allowed. A block is a consecutive group of quantifiers of the same kind. A $`\Pi_4`$ formula has a universal–existential–universal–existential prenex prefix, not necessarily just four individual quantifiers.

## Results

**Theorem.** Every arithmetical Turing degree is a parameter-free singleton in $`\mathcal D`$ definable by a $`\Pi_4`$ formula, and also by a $`\Sigma_4`$ formula. From any valid index for a computable binary approximation to a $`\Delta^0_2`$ representative, one can compute the syntax of both definitions uniformly.

In particular this holds for every degree at or below $`0'`$, the degree of the halting problem. Two distinct minimal degrees below $`0'`$ have the same parameter-free two-block one-types, so two blocks do not suffice for all such degrees. This proof gives the four-block upper bound. The [three-block continuation](../turing-degree-three-block-definitions/README.md) settles the exact worst case at three, with a uniform compiler below 0′.

## How the proof works

1. **Code arithmetic in the order.** A finite packet of degree parameters describes a standard natural-number system, real rows, and maps from those rows to literal degrees. The arithmetic tables have positive and complementary decoders. A finite syntax compiler checks their correctness together with the chart at complexity $`\Pi_3`$.
2. **Use three nested charts.** The first chart presents the true ideal of arithmetical degrees. A bigger chart presents a countable intermediate jump ideal, and an outer one presents the intermediate rows and the finite jumps of their presentation oracle. Slaman–Woodin’s arithmetic-presentation theorem controls the automorphism induced by the intermediate chart.
3. **Check one arithmetic exclusion.** The intermediate presentation has no arithmetically presented automorphism preserving the arithmetical ideal and moving the designated degree. This is one finite arithmetical check over supplied tables, including a numerical quantifier over finite jump levels, not a new quantifier block over degrees.
4. **Separate existence from compilation.** Rigidity and persistence supply a blocking degree and hence a true chart. Those witnesses are used to prove correctness, not to generate the formula. Some accepted chart always exists, and every accepted chart reads the designated degree correctly. An existential assertion of an accepted chart with the *wrong* output is $`\Sigma_4`$; its negation is the desired $`\Pi_4`$ singleton definition.

## Proof and source scope

- [Four-block proof, with the uniform-index compiler](proof.md)
- [Chart construction, prenex bookkeeping, and blocking lemma](chart-compiler.md)
- [Two-block indistinguishability proof](two-block-lower-bound.md)
- [Primary references and verification scope](references.md)

This is a conventional proof with internal independent mathematical checks, not a Lean formalization of these quantifier bounds or an externally refereed result. The upstream rigidity theorem and its formalization are distinct from the order-formula compiler.
