# An upper bound on list concentration at every arity

[Back to the collection overview](../README.md)


Assume the [abundance infimum](nonattainment.md) is $`c<1/2`$,
and write $`\beta`$ for the [universal distribution](random-families.md).
Consider a sequence of union-closed families $`F`$ on grounds $`V`$ with
$`L=\log|F|\to\infty`$, using natural logarithms. Suppose $`X`$ has any
law on $`F`$ with entropy $`L-o(L)`$ and maximum marginal at most $`c+o(1)`$.

**Theorem.** There is a constant $`0<b<c`$ depending only on $`c`$ with
the following property. Take a set $`S\subseteq V`$ with
```math
\Gamma=L-\log|\{x\setminus S:x\in F\}|=\Omega(L).
```
Let $`\alpha_t`$ be the probability that the union of $`t`$ independent
copies of $`X`$, restricted to $`S`$, is within Hamming distance $`o(L)`$
of one of $`\exp(o(L))`$ prescribed patterns. For every fixed $`t\ge3`$,
```math
\limsup\alpha_t\le 1-(1-b)^{t-2},\qquad
 \limsup\alpha_3\le 2b^2 .                                    \tag{1}
```
More generally $`t-2`$ in the first bound can be replaced by $`t-j`$
for each $`2\le j\le t`$ with $`\beta_j>0`$.

In particular the upper bound for three rows is strictly below
one half. This applies also to covering the ground up to $`o(L)`$
omissions, by setting $`S=V`$ and specifying the all-ones pattern.
The [vanishing bound](small-balls.md) when $`\beta_t>0`$ is stronger.
The point of (1) is that it applies even if $`\beta`$ is concentrated
at two.

## Predictable labels

There exists $`d>0`$ depending only on $`c`$ such that whenever a finite
signal $`Z`$ about the row has $`I(X;Z)=o(L)`$,
```math
D=\{i:H(X_i\mid Z)\le d\}
 \quad\Longrightarrow\quad H(X_D)=o(L).                     \tag{2}
```
Indeed use the [record estimates (5) and (6)](record-entropy.md#comparing-the-entropies-of-records)
for the projection onto $`D`$. In the
[chain rule lower bound](record-entropy.md#the-projection-and-sparse-estimates)
for the union entropy, condition also on the independent copies of
$`Z`$ accompanying the input rows. The omission forecasts $`Y_i`$ are
now conditional on $`Z`$ as well as earlier labels in $`D`$, but their
means stay unchanged. Put
```math
e_i=\mathbb E h(Y_i),\qquad
 d_i=\sum_{k\ge2}\frac{(\mathbb E[Y_i-Y_i^k])^2}{k(k-1)}
```
with $`h`$ binary entropy. Thus with $`u=1-2c`$ the same calculation gives
```math
(1+u/4)\sum_{i\in D}e_i\le H(X_D)+15\sum_{i\in D}d_i+o(L).
```
Here $`e_i\le d`$, so the uniform estimate $`d_i=o(e_i)`$ as $`e_i\to0`$
allows us to take $`15d_i\le(u/8)e_i`$. Since
$`\sum_{i\in D}e_i=H(X_D\mid Z)\ge H(X_D)-o(L)`$, this proves (2).

Choose $`b<c`$ sufficiently close to $`c`$ that $`h(c-b)<d`$. In particular
if $`X`$ is formed by choosing equally among $`k`$ laws indexed by $`Z`$,
and $`I(X;Z)=o(L)`$, the labels fixed to one by more than $`bk`$ of
these laws have joint entropy $`o(L)`$. Indeed, for such a label set
its bit to zero on all indices fixing it to one. This leaves the
conditional entropy unchanged and gives an unconditional marginal
at most $`c-b+o(1)`$, so (2) applies.

## The sample with forced bits

Use [compression and the final sample](plateau.md#a-last-sample-with-component-labels-retained)
as in the proof of the quantitative pattern estimate. We recall the
precise consequences needed here. They precede the use of $`\beta_t`$
in (5) of that estimate, and hold for every fixed $`t`$.

The construction yields random data, including a projection onto
$`J\subseteq V`$, $`k`$ conditional row laws $`\xi_1,\ldots,\xi_k`$ on the
projected family, and a set of ordered $`t`$-tuples of distinct indices
called successful. Write $`W=J\cap S`$. The following statements hold.

* The mixture $`\mu=k^{-1}\sum_j\xi_j`$ has maximum marginal at most
  $`c+o(1)`$, and $`\mathbb E\,k^{-1}\sum_j H(\xi_j)\ge L-o(L)`$.
* The expected number of successful tuples divided by $`k^t`$ is
  at least $`\alpha_t-o(1)`$.
* For a successful tuple, the union bits on $`W`$ are fixed for all
  separate choices from the corresponding conditional supports,
  except on some exceptional labels. The mean number of exceptions,
  taking zero on other tuples and sampling the indices independently
  and uniformly, is $`o(L)`$.

Indeed, with radius $`r`$, list length $`M`$ and $`v=r+\log(2M)`$ use the
[parameter choices](plateau.md#choosing-the-parameters) there.
Then $`B_0,k\to\infty`$, $`s=o(1)`$ and $`Q=o(L)`$. Keep the labels
surviving the final erasure as $`J`$. The first assertion follows from
(2)–(4) there and the final marginal cutoff. The second uses event
preservation and $`(k)_t/k^t\to1`$, recording the actual union pattern
on projected success before the final erasure. The third follows
from the [description of forced bits](finite-pattern.md#the-sample-and-its-conditional-laws),
since $`\delta |J_{\rm before}|=o(L)`$ for the projection before the
last erasure. Passing to a further projection preserves these
forced bits.

## Which labels can vary on one or two draws?

By Markov's inequality we can discard data of probability $`o(1)`$
and take $`k^{-1}\sum_j H(\xi_j)\ge L-o(L)`$. In particular the
projected family has log size $`L-o(L)`$, and the mutual information
of a mixture row with its index is $`o(L)`$. By (2) erase also all
labels fixed to one by more than $`bk`$ indices. This reduces the
average entropy by $`o(L)`$ by the entropy chain rule and concavity.
All asymptotic conclusions here are uniform on the retained data,
since otherwise one could take a sequence of exceptions and apply
(2) to that sequence. Continue to use $`J,W,\xi_j`$ after this erasure.

Let $`A_j`$ be the full projected family with every constant bit
of $`\xi_j`$ imposed. It is union-closed and contains the conditional
support. On every remaining label at most $`bk`$ indices have
$`A_j`$ fixing the bit to one. We claim that for all but $`o(k^2)`$
ordered pairs $`(i,j)`$,
```math
\log|A_i\vee A_j|\ge L-o(L),                                \tag{3}
```
where $`\vee`$ takes all unions. Likewise for any fixed number of
indices of positive mass in $`\beta`$, the corresponding assertion
holds on all but a vanishing fraction of tuples.

Indeed draw a uniform index and apply the
[negative-cylinder bound (15)](equal-readings.md#large-upper-sets-for-laws-of-nearly-full-entropy)
to $`\xi_j`$ in $`A_j`$. The mean deficit from $`\log|A_j|`$ is $`o(L)`$,
so taking the tolerance to zero sufficiently slowly gives random
subfamilies of mean log size $`L-o(L)`$ and maximum mean frequency
at most $`c+o(1)`$. Mix in the empty singleton with probability $`o(1)`$
to attain the cap $`c`$. All union log counts are at most $`L`$.
Consequently the universal inequality forces mean log count
$`L-o(L)`$ at each fixed arity of positive mass, also conditional on
using no added singletons. This gives (3) by Markov's inequality
since $`\beta_2>0`$ by the [two-fifths bound](pair-frequency.md) and
$`\sum_l l\beta_l\le1/c`$. The one-index version follows directly
from the entropy estimate.

For any such typical list, its family of possible unions varies on
at least $`\gamma L`$ labels of $`W`$, with $`\gamma>0`$ fixed. Indeed
outside $`W`$ the log count is at most $`L-\Gamma`$, and each variable
label adds at most $`\log2`$. A label is variable here exactly when
no input family fixes it to one and some input family allows both
values. This criterion is identical for the conditional supports,
because $`A_j`$ and the support of $`\xi_j`$ have the same constant bits.

## Completing the tuple

Discard successful tuples with more than $`o(L)`$ exceptional labels,
at cost $`o(1)`$ in their mean density, by Markov's inequality and
a sufficiently slow choice of the error. Sample the indices
independently and uniformly. Fix a typical list in any $`j`$ positions as
above, where $`j=1`$ or $`\beta_j>0`$, and $`j<t`$. On each of its variable
labels in $`W`$ the output still varies unless at least one remaining
index fixes the bit to one. The probability of such a fix is at
most $`1-(1-b)^{t-j}`$ per label. On success all but $`o(L)`$ of the
at least $`\gamma L`$ variable labels require a fix. Comparing the
expected proportion fixed therefore bounds the conditional success
probability by $`1-(1-b)^{t-j}+o(1)`$. For $`j=t`$ a typical tuple
cannot succeed. Averaging proves the first bound of (1) and its
extension.

For $`t=3`$ fix a typical first index and a variable label for it.
The probability that the second index fixes that label to one
and the tuple succeeds with a typical first pair is at most
$`b(b+o(1))`$, by the bound for a fixed typical pair. The same holds
with second and third interchanged, using the first and third as
the pair. Restrict to tuples where both pairs are typical, a loss
of $`o(1)`$ in mean density. On success all but $`o(L)`$ variable labels
of the first index need one of these two fixes. Averaging over
these labels and then over the first index gives the bound $`2b^2`$.


---

[References](../references.md) · [Reproducible certificates](../code/README.md)
