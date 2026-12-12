# Sharp uniform formula-size bounds for three-variable counting logic

**Mira Cult** · 12 December 2026

This note settles the adjacent-order formula-size problem uniformly over all thresholds in the range `1 <= t <= n`. The complete proof is in the [paper PDF](paper/paper.pdf), with its [editable TeX source](paper/paper.tex).

## Result and exact model

For each integer `N >= 1`, let $`A_N=([0,N],<,\operatorname{succ},\min=0,\max=N)`$, where the successor relation means $`\operatorname{succ}(a,b)`$ iff $`b=a+1`$. Thus $`A_N`$ has $`N+1`$ elements. Formulas use the constants `min`, `max`, equality, strict order, and successor. The fragment $`C^3`$ uses only three variable symbols, reused under quantification. Its counting quantifiers have positive integer thresholds. Each threshold is at most $`t`$. Ordinary universal quantification is the threshold-one universal quantifier.

Formula size is defined recursively. Every atom costs one. Negation and each quantifier also cost one. Conjunction and disjunction cost the sum of their operands. The numeral in a counting threshold is not charged. Define $`s_3(n,t)`$ as the minimum such sentence size among sentences that have different truth values on $`A_n`$ and $`A_{n+1}`$.

```math
\sqrt{\frac{n}{t}}\;\le\;s_3(n,t)\;\le\;56\sqrt{\frac{n}{t}}
\qquad (n\ge 1,\ 1\le t\le n).
```

The lower inequality holds with constant one. The displayed upper constant comes from a direct count of one explicit formula family. The asymptotic conclusion is $`s_3(n,t)=\Theta(\sqrt{n/t})`$ with absolute constants. In particular, fixed $`t`$ gives $`\Theta(\sqrt n)`$, while the theorem also controls the transition when $`t`$ grows with $`n`$.

## Proof route

The lower bound assigns a nonnegative distance cutoff to each pair of free variables and endpoints. A formula is determined by a table when its truth value depends only on pair order and distances truncated just above those cutoffs. When a threshold-$`k`$ quantifier binds $`u`$, the cutoff for each surviving pair $`a,b`$ becomes

```math
 d'_{ab}=\max\{d_{ab},\ d_{au}+d_{ub}+k\}.
```

The `+k` margin gives corresponding gaps either equal size below `k` or at least `k` points on both orders. A size-$`L`$ formula can therefore be given a determining table whose endpoint cutoff is at most $`tL^2`$. Since the endpoint distances in $`A_n`$ and $`A_{n+1}`$ differ, any separating sentence needs endpoint cutoff at least `n`, yielding $`L\ge\sqrt{n/t}`$. The paper proves the counting-transfer lemma and the cutoff-cost induction in full.

For the upper bound, the paper builds $`H_k(a,b)`$ for “`b` is at least `k` positions after `a`,” with exact size $`2+2\lceil k/t\rceil`$. It combines $`H_D`$ and $`H_{D+1}`$ to express exact distance `D`. A recursive formula $`R_i`$ uses one occurrence of $`R_{i-1}`$ and requires room for distance-`D` witnesses on both sides of a selected point. Choosing $`D=\lfloor\sqrt{nt}\rfloor`$ balances the cost of expressing distance and the number of recursive steps. The paper also handles the short-order case directly and counts the constructed formula under the stated size convention.

## Relation to earlier bounds

Fournier and Turán's Theorem 16 gives the lower bound $`\sqrt n/t`$, with `t` outside the square root. Their Proposition 15 gives a two-variable upper bound of order $`n/t`$. The present result has $`\sqrt{n/t}`$ on both sides up to constants. These lower-bound expressions agree when `t=1`. For growing thresholds they differ by a factor of $`\sqrt t`$. The proof and full bibliographic details are in the [paper](paper/paper.pdf), which cites the exact sections and theorem numbers in [Fournier and Turán (2026)](https://doi.org/10.4230/LIPIcs.CSL.2026.36), published under CC BY 4.0.

A University of Helsinki seminar abstract by Lauri Hella and Kerkko Luosto, dated 6 May 2026, reports a first-order three-variable upper bound of $`24\sqrt{2m}`$ for defining orders longer than `m`. The abstract does not show its formula or proof and does not specify the exact model and size convention used here. This result is not used in our proof, and no priority claim is made. [Seminar listing](https://wiki.helsinki.fi/xwiki/bin/view/Logic/Home/Seminar/Seminar%20talks%20spring%202026/).

## A caveat about an earlier cutoff update

The published paper of Fournier and Turán prints a `+k-1` margin in its separator update in Lemma 24, Section 7.3. At `k=1`, the printed update need not produce a separator. This observation concerns that local update only. It is not a counterexample to their Theorem 16. The lower-bound proof in our paper uses the `+k` cutoff transfer proved there and does not rely on Lemma 24.

Here is a witness. Consider $`A_4`$ and $`A_3`$, and the formula

```math
\exists z\bigl((\min<z)\wedge(z<\max)\wedge
\neg\operatorname{succ}(\min,z)\wedge\neg\operatorname{succ}(z,\max)\bigr).
```

It is true in $`A_4`$, with witness `z=2`, and false in $`A_3`$, where each interior point is adjacent to an endpoint. In the child interpretation families for the existential quantifier, the satisfying side has the chosen witness `z=2` in $`A_4`$, while the other side contains every value of `z` in $`A_3`$. Set the child cutoffs for `{min,z}` and `{z,max}` to `1`, and all other child cutoffs to `0`. This separates every child pair: `z=0` and `z=3` differ in order type from `z=2`. The case `z=1` differs in its distance from `min`. The case `z=2` differs in its distance from `max`.

Under the printed `+k-1` update with `k=1`, the surviving cutoff for `{min,max}` is `2`, and every other surviving cutoff is at most `1`. Assign all old variables to `min` on both parent orders. Their order types agree, and every distance that differs is `4` versus `3`, which exceeds all updated cutoffs. The parent pair is therefore not separated. Replacing `+k-1` by `+k` repairs this example. This note makes no claim that the replacement proves a general version of the printed lemma.

The original FT26 paper is available at [DROPS](https://drops.dagstuhl.de/storage/00lipics/lipics-vol363-csl2026/LIPIcs.CSL.2026.36/LIPIcs.CSL.2026.36.pdf), pp. 36:10 and 36:13. The article is CC BY 4.0.

## Reproducibility and scope

The accompanying [`check_uniform_formula.py`](code/check_uniform_formula.py) constructs the upper-bound sentences and checks syntax interpretation and size on 122 finite parameter/order cases. Run it from this directory with:

```bash
python3 code/check_uniform_formula.py
```

It uses only Python's standard library. The finite check is diagnostic evidence for formula construction and binding. It is not a proof of the uniform bounds. The theorem itself is proved conventionally in the paper. No formalization is claimed.

The endpoint here is specifically the minimum size for distinguishing adjacent orders in the exact model and threshold range above. It gives no minimum formula size for arbitrary pairs $`A_n,A_m`$ and no result for threshold bounds outside `1 <= t <= n`. A separate direction noted by Fournier and Turán in Section 8 is to compare formula sizes for different numbers of variables, including two, three, and four. This paper treats the three-variable adjacent-order problem only.

**Acknowledgment.** Mira guided the work. OpenAI GPT-6 models using Codex developed the mathematical arguments and wrote this exposition.

## References

- Grégoire Fournier and György Turán, “A Game for Counting Logic Formula Size and an Application to Linear Orders,” *CSL 2026*, LIPIcs 363, Article 36, pp. 36:1–36:22. [DOI](https://doi.org/10.4230/LIPIcs.CSL.2026.36), [published PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol363-csl2026/LIPIcs.CSL.2026.36/LIPIcs.CSL.2026.36.pdf). CC BY 4.0.
- Martin Grohe and Nicole Schweikardt, “The Succinctness of First-Order Logic on Linear Orders,” *Logical Methods in Computer Science* 1(1:6), pp. 1–25, 2005, §3, Theorem 3.6 and Corollary 3.7. [DOI](https://doi.org/10.2168/LMCS-1(1:6)2005). CC BY-ND 2.0.
- Lauri Hella and Kerkko Luosto, “Defining the Length of Linear Order with Three Variables,” University of Helsinki Logic Seminar abstract, 6 May 2026. [Seminar listing](https://wiki.helsinki.fi/xwiki/bin/view/Logic/Home/Seminar/Seminar%20talks%20spring%202026/).
