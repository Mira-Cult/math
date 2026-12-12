# An equivalent question about two random families

[Back to the collection overview](../README.md)


Let $`c`$ denote
the infimum of [abundances in the finite model](../README.md#the-conjecture). We use the
[union of products](nonattainment.md#a-construction-with-union-closed-subfamilies).
Let $`A`$ be a random **nonempty union-closed family** of subsets of a
finite nonempty ground set $`U`$. Use natural logarithms. Its union is allowed to be empty.
For each point $`i`$, $`p_i(A)`$ is its frequency within $`A`$. Put
```math
a(A)=\max_i\mathbb E p_i(A),\qquad
 L_t(A)=\mathbb E\log|A_1\vee\cdots\vee A_t|,
```
where $`A_1,\ldots,A_t`$ are independent copies of $`A`$ and the family
on the right consists of all unions formed by choosing one set from
each copy.

**Theorem.** There is one probability distribution $`\beta`$ on the
integers $`t\ge2`$, with $`\sum t\beta_t\le1/c`$, such that
```math
\sum_{t\ge2}\beta_t L_t(A)\ge L_1(A)                    \tag{1}
```
for **every** such random family satisfying $`a(A)\le c`$, with no
restriction on the size of its ground set.

In particular Frankl's union-closed sets conjecture is equivalent to
the following inequality for all such random families, **without**
a restriction on $`a(A)`$,
```math
\mathbb E\log|A_1\vee A_2|\ge
 2(1-a(A))\,\mathbb E\log|A|.                            \tag{2}
```
Indeed, if $`c=1/2`$ then $`\beta`$ is concentrated at two. If $`a=a(A)\le1/2`$,
take $`A`$ with probability $`u=1/(2(1-a))`$ and the singleton family
$`\{U\}`$ otherwise. Its maximum mean frequency is $`1/2`$, so (1)
gives $`u^2 L_2(A)\ge u L_1(A)`$. If $`a>1/2`$, take $`A`$ with probability
$`u=1/(2a)`$ and $`\{\varnothing\}`$ otherwise. This time (1) gives
$`u^2 L_2(A)+2u(1-u)L_1(A)\ge u L_1(A)`$. These are exactly (2).
Conversely a deterministic union-closed family with at least two
members satisfies $`L_2=L_1>0`$, so (2) gives abundance at least half.
A single nonempty member has abundance one.

## Proof of the theorem

Take any **finite** list of laws $`A`$ with $`a(A)\le c`$. Omit laws
with $`L_1(A)=0`$, for which all the $`L_t`$ vanish. Choose
$`\epsilon>0`$ small and a deterministic family $`F`$ of size at least two
with abundance at most $`a_0=c+\epsilon`$. Such a family exists by
the definition of $`c\le1/2`$.

For each listed law, and also for $`F`$, form a modified law $`B`$ on its
ground $`U`$. Give probability $`\rho`$ to $`\{U\}`$, probability
$`\sigma-\rho`$ to $`\{\varnothing\}`$ and use the original law with
the remaining probability, where
```math
\sqrt\epsilon\le\rho\le c/4,\qquad
 \sigma=(\rho+2\epsilon)/a_0.
```
All these choices have $`\sigma\le1/2`$ for small $`\epsilon`$, and
$`a(B)\le (1-\sigma)a_0+\rho=c-\epsilon`$.
For an original law $`A`$ the single value is
$`L_1(B)=(1-\sigma)L_1(A)`$, whereas
```math
L_t(B)\le(1-\sqrt\epsilon)^t |U|\log 2
```
since one occurrence of $`\{U\}`$ fixes the entire output. Choose
$`T\ge3`$ large enough for this upper bound at $`T`$ to be strictly
less than $`L_1(B)`$ simultaneously for all modified laws. The same
bound applies for any $`t\ge T`$ by considering only the event of a
top symbol among the first $`T`$ draws.

The convex hull of the vectors
$`(L_1(B)-L_t(B))_{2\le t<T}`$ does not meet the strictly positive
orthant. Otherwise use the corresponding finite mixture, with each
modified law in a separate group of copies. Approximate the mixture
proportions and all symbol probabilities by rationals retaining the
strict marginal bounds, the finitely many strict inequalities on
averages and the bound from the top event at $`T`$. Within each group
use all words of its type with a common sufficiently large length so
that sampling positions without replacement preserves these strict
inequalities. Take group sizes in the mixture proportions. As in the
linked product construction, each position now specifies a product
of union-closed families and all these products have the same size.
Unions involving any two or more distinct positions have exponentially
fewer possible outputs than one product when the multiplicities of
all copies are repeated together. This also controls overlaps.
The limiting frequencies are therefore the averages specified in the
individual groups, all below $`c`$. The top symbols guarantee nonempty
union. This is impossible.

Finite-dimensional separation thus gives a probability vector
$`\beta^\epsilon`$ on $`2\le t<T`$ with
$`\sum_t\beta_t^\epsilon L_t(B)\ge L_1(B)`$ for every modified law.
For the auxiliary family $`F`$, the unmodified output always has size
at most $`|F|`$ even with any number of empty singleton symbols. Hence
```math
\sum_t\beta^\epsilon_t[1-(1-\rho)^t]
 \le \frac{\rho+2\epsilon}{c+\epsilon}                    \tag{3}
```
throughout the allowed interval of $`\rho`$. Along any sequence
$`\epsilon\downarrow0`$ this gives tightness, by taking a fixed
$`\rho>0`$ small and then the tail index large. Pass to a subsequence
converging in total variation to a probability law $`\beta`$.
Divide the limiting inequality (3) by $`\rho`$ and let
$`\rho\downarrow0`$. Monotone convergence gives $`\sum t\beta_t\le1/c`$.
For the fixed list of original laws take $`\rho=\sqrt\epsilon`$.
For each fixed $`t`$, $`L_t(B)\to L_t(A)`$ by continuity, and all these
numbers are bounded by $`|U|\log2`$. Thus (1) holds for every listed law.

Finally, the probability laws on the integers $`t\ge2`$ with first
moment at most $`1/c`$ form a compact space in total variation by the
uniform tail bound, diagonal subsequences and lower semicontinuity of
the first moment. Each inequality (1) is a closed condition on this
space. The finite intersection property proved above gives a single
$`\beta`$ satisfying all the inequalities.

## A constraint from one point

On a one-point ground the universal condition (1) for laws with
$`a(A)\le c`$ is exactly $`G'(1-c)\ge1`$, where
$`G(z)=\sum_{t\ge2}\beta_t z^t`$. Indeed assign probabilities $`u,v-u,1-v`$
to the empty singleton, the two-member power set and the top singleton,
respectively. The constraint is $`(u+v)/2\ge1-c`$, and the values are
$`L_t=(v^t-u^t)\log2`$. The secant slopes of $`G`$ on such intervals
have infimum $`G'(1-c)`$ by convexity and monotonicity of $`G'`$ and
by shrinking intervals about $`1-c`$. The same test suffices when
each realization of the random family is a Cartesian product of
one-point families, since all log sizes add. Thus these tests alone
do not force $`\beta`$ to be concentrated at two if $`c<1/2`$. A sufficiently
small positive mass at three and the rest at two obeys both this
constraint and the moment bound.

## Recovering the infimum

In fact $`c`$ is the **largest** $`b\in(0,1)`$ for which some distribution
on $`t\ge2`$ satisfies (1) for all $`A`$ with $`a(A)\le b`$, even if the
moment bound is dropped. For $`b>c`$ there is an ordinary family of
abundance below $`b`$ and size at least two. Use it with probability
$`u<1`$ sufficiently close to one and take the top singleton otherwise.
Then $`a(A)\le b`$, while $`L_t(A)`$ is $`u^t`$ times the log size of the
ordinary family. This contradicts (1) for every distribution on $`t\ge2`$.

## A pair bound without the unknown distribution

Writing $`a=a(A)`$, one always has
```math
\frac{L_2(A)}{L_1(A)}\ge
 \begin{cases}
 2c(1-a)/(1-c)&0\le a\le c,\\
 \displaystyle\frac{2(2u-1)}{1/c-2(1-u)},\quad u=c/a & c\lt a<2c,
 \end{cases}                                             \tag{4}
```
when $`L_1(A)>0`$ and $`a<2c`$. The [frequency bound](pair-frequency.md)
gives $`c\ge0.4000032`$ here. In particular all laws with $`a\le0.4`$
satisfy $`L_2(A)\ge0.8000064 L_1(A)`$.

To see this, use the semigroup projection bound of
[BB07](../references.md), Theorem 7. Given $`t`$ particular families,
represent each output union by the first tuple producing it, in
lexicographic order from fixed orders on the families. Restricting a
representative to any two positions gives the first representative
for that pair's union, since a smaller choice could replace the pair
in the full tuple. Thus on sampling a representative uniformly,
each pair of entries has entropy at most the log size of its family of
unions. The sum of the pair entropies bounds $`t-1`$ times the entropy of
the full tuple from above, by conditioning on all earlier entries at
each step of the chain rule. Averaging gives
```math
L_t(A)\le \tfrac{t}{2} L_2(A) \qquad(t\ge2).
```

If $`a\le c`$, take $`A`$ with probability $`v=(1-c)/(1-a)`$ and the top
singleton otherwise. By (1) and this projection bound,
$`v L_1(A)\le v G'(v)L_2(A)/2`$. Here $`G'(v)\le v/c`$ by the
moment bound and $`t\ge2`$. If $`c<a<2c`$, take $`A`$ with probability
$`u`$ as in (4) and the empty singleton otherwise. Apply (1) and
condition on the number of appearances of $`A`$. The single-appearance
term contributes $`u G'(1-u)L_1(A)`$. The terms with two or more
appearances contribute at most $`u[G'(1)-G'(1-u)]L_2(A)/2`$. Hence
```math
\frac{L_2(A)}{L_1(A)}
 \ge\frac{2(1-G'(1-u))}{G'(1)-G'(1-u)}.
```
Use $`G'(1)\le1/c`$ and $`G'(1-u)\le2(1-u)<1`$, the latter by
$`t x^{t-1}\le 2x`$ for $`0\le x\le1/2`$, to finish (4).

## Two frequent columns

Let $`B,C`$ be two nonempty union-closed families on a common
nonempty ground with $`B\vee C\subseteq C`$. If $`|B|>|C|`$, then for
every $`0<s<1`$,
```math
\max_i \big[(1-s)p_i(B)+s p_i(C)\big]>c.                 \tag{5}
```
Indeed take $`A`$ equal to $`C`$ with probability $`s`$ and to $`B`$
otherwise. Then
```math
L_t(A)\le(1-s)^t\log |B|+[1-(1-s)^t]\log|C|
 < L_1(A)\qquad(t\ge2)
```
because any occurrence of $`C`$ restricts the output to $`C`$.
This gives (5) by (1).

In particular any counterexample to Frankl's union-closed sets conjecture
has at least two **distinct incidence columns** of frequency strictly
greater than $`c`$. Choose a most frequent point $`i`$. Its frequency
$`s`$ exceeds $`c`$ by [nonattainment](nonattainment.md). Split the family
into the rows missing and containing $`i`$ and delete the entire class of
columns identical to that of $`i`$. Within each part no rows coalesce,
so the two sizes are in ratio $`(1-s):s`$ and the first exceeds
the second. At least one column remains since a family with just
one distinct column cannot form a counterexample. Both parts are
union-closed, and their mixed unions are in the second part. Apply (5)
with the original $`s`$ to obtain another column of frequency greater
than $`c`$.


---

[References](../references.md) · [Reproducible certificates](../code/README.md)
