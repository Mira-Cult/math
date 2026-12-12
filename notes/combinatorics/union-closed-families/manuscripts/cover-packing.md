# Covering by more rows than the universal inequality tests

[Back to the collection overview](../README.md)


Assume the [abundance infimum](nonattainment.md) satisfies
$`c<1/2`$. Take a sequence of union-closed families $`F`$ on grounds
$`V`$ with $`L=\log|F|\to\infty`$, using natural logarithms. Let
$`X`$ have any law on $`F`$ of entropy $`L-o(L)`$ and maximum marginal
at most $`c+o(1)`$. Write $`G_t`$ for the union of $`t`$ independent
copies $`X^1,\ldots,X^t`$, and $`\beta`$ for the
[universal distribution](random-families.md).

**Theorem.** Fix an arbitrary $`t\ge3`$, without assuming $`\beta_t>0`$.
Let $`S\subseteq V`$ be any set of $`O(L)`$ labels and let $`r=o(L)`$.
Except for an event of probability $`o(1)`$, whenever
$`|S\setminus G_t|\le r`$ there are disjoint sets
```math
T_i\subseteq S\cap X^i\quad(1\le i\le t),\qquad
 |S\setminus\bigcup_i T_i|=o(L)
```
such that for every $`I\subseteq[t]`$ with $`|I|=1`$ or $`\beta_{|I|}>0`$,
```math
\log|\{y\in F:y\supseteq\bigcup_{i\in I}T_i\}|=L-o(L).     \tag{1}
```
All errors may be taken deterministic and sublinear in $`L`$.
In particular, write
```math
\Gamma(S)=L-\log|\{x\setminus S:x\in F\}|.
```
If the covering probability is bounded below by a positive constant,
then for each $`j<t`$ with $`\beta_j>0`$,
```math
|S|\ge \frac{t}{t-j}\frac{\Gamma(S)}{\log2}-o(L).           \tag{2}
```
This last conclusion holds even without $`|S|=O(L)`$, since otherwise
it is automatic on terms with $`|S|\ge tL/\log2`$.

For example $`\beta_2>0`$ by the [two-fifths bound](pair-frequency.md)
and the bound on the first moment of $`\beta`$. If three independent
rows cover all but $`o(L)`$ labels with probability bounded below,
there must be at least $`(3-o(1))\log_2 |F|`$ labels. And when
$`|V|=O(L)`$, with $`S=V`$, (1) requires three disjoint sets each
supporting $`\exp(L-o(L))`$ different traces, obtained by fixing
the other two sets to ones and varying the remaining set.
In contrast to [the pattern estimate](small-balls.md), this applies
even if $`\beta`$ is concentrated at two.

## Proof

By a diagonal choice it suffices to prove the statement with errors
at most $`\epsilon L`$ and exceptional probability at most $`\epsilon`$
for every fixed $`\epsilon>0`$ and sufficiently late terms. We give
a partition argument for $`|S|\le KL`$ with fixed $`K`$.

If $`|S|=o(L)`$ we may take all $`T_i`$ empty. Otherwise it suffices
to work along subsequences with $`|S|\ge b L`$ for a fixed $`b>0`$,
since any subsequence admits a further subsequence of one of
these two kinds.

Choose small fixed $`\eta>0`$. Partition the single-row space by
a bounded number of label tests so that except on an event of
probability at most $`\eta`$, every successful tuple lies in a
product cell in which
```math
\mathbb E(|S\setminus G_t|\mid\text{product cell})\le\eta |S| . \tag{3}
```
Indeed sample $`d`$ independent uniform labels of $`S`$ and test them
in every row. A successful tuple fails to cover a tested label
with probability at most $`dr/|S|`$. The probability that a tuple
missing at least $`\eta^2 |S|`$ labels covers every tested label
is at most $`(1-\eta^2)^d`$. Thus the expected mass of successful
tuples failing the tests plus the expected mass of tuples missing
at least $`\eta^2|S|`$ labels and passing the tests is at most
$`dr/|S|+(1-\eta^2)^d`$. Choose $`d`$ fixed large, then $`L`$ large,
to make this at most $`\eta^2/4`$. Fix tests attaining the bound.
Among the passing cells those violating (3) have total mass at
most $`(\eta^2/4)/(\eta-\eta^2)`$ by the conditional mean bound.
This proves the assertion for small $`\eta`$.

Write $`C`$ for the resulting single-row cell. Let $`p_\ell(C)`$ be
the inclusion probability of $`\ell`$ on this cell. Refine $`C`$ to
a symbol $`Z`$ by recording the actual bits on those $`\ell\in S`$
with $`p_\ell(C)>1-\theta`$ for small fixed $`\theta>0`$. Then
```math
H(Z)\le d\log2+KLh(\theta),
```
where $`h`$ is binary entropy. In a product cell satisfying (3)
each label for which none of the $`t`$ inputs records a bit by this
rule is missed with conditional probability at least $`\theta^t`$
by independence. For the other labels, a recorded input gives a
one except with conditional probability at most $`\theta`$.
Hence the mean number of labels with no recorded one is at most
```math
KL(\eta/\theta^t+\theta).                                  \tag{4}
```
Assign each label with a recorded one to the first row recording
a one there. Its assigned set $`T_i`$ lies in $`X^i`$. By (4) and
Markov's inequality the required almost-covering property holds
apart from a probability made arbitrarily small by first taking
$`\theta`$ small and then $`\eta`$ small.

Take $`B_Z`$ to be all rows of $`F`$ matching the recorded bits and
tests. It is union-closed and contains the conditional support.
The mean deficit of conditional entropy from $`\log|B_Z|`$ is at
most $`L-H(X)+H(Z)`$. Apply the
[negative-cylinder bound (15)](equal-readings.md#large-upper-sets-for-laws-of-nearly-full-entropy)
with fixed tolerance $`\lambda>0`$ to the conditional law at each
symbol. The resulting random subfamily $`A\subseteq B_Z`$ has
mean frequencies at most $`c+\lambda+o(1)`$ and
```math
\mathbb E\log|A|\ge L-(1+1/\lambda)(K Lh(\theta)+o(L)).
```
Use the added empty singleton with probability $`O_c(\lambda)+o(1)`$
to bring the mean frequencies down to $`c`$. The mean input log count
can thus be made at least $`(1-\zeta)L`$ for arbitrarily small
$`\zeta>0`$ by choosing $`\lambda`$ small, then $`\theta`$ small, then
$`\eta`$ small, then taking a sufficiently late term.

All union log counts are at most $`L`$. Hence by the universal
inequality for every $`j\le t`$ with $`\beta_j>0`$, the mean log
count for $`j`$ independent ordinary draws of $`A`$ is at least
$`(1-O_t(\zeta/\beta_j))L`$, using the event of no added symbols.
The one-input bound holds as well. Couple each $`X^i`$ to an
ordinary draw $`A_i`$ by using its symbol and independent extra
randomness. In every tuple, for any $`I`$ as in (1), all unions
from the corresponding $`A_i`$ contain every assigned label of
the rows in $`I`$. Consequently Markov's inequality and the union
bound give (1) simultaneously for all $`I`$ except on a probability
as small as desired with errors at most $`\epsilon L`$. This
completes the diagonal argument.

Finally for a $`j`$-set $`I`$, the log count in (1) is at most
```math
L-\Gamma(S)+\big(|S|-\sum_{i\in I}|T_i|\big)\log2.
```
Average this over $`I`$ and use $`\sum |T_i|=|S|-o(L)`$ to obtain
(2).


---

[References](../references.md) · [Reproducible certificates](../code/README.md)
