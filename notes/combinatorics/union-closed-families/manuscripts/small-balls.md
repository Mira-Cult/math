# Independent unions cannot concentrate on few prescribed patterns

[Back to the collection overview](../README.md)


Assume the [abundance infimum](nonattainment.md) satisfies $`c<1/2`$.
Let $`X`$ have law $`\nu`$ on a union-closed family $`F`$ on $`V`$,
$`L=\log|F|`$, using natural logarithms. Suppose along a sequence that
```math
L\to\infty,\qquad H(\nu)=L-o(L),\qquad
 \max_i\Pr(i\in X)\le c+o(1).
```
Write $`G_t=X^1\cup\cdots\cup X^t`$ for the union of independent
copies. Let $`\beta`$ be the distribution in the
[random family theorem](random-families.md).

**Theorem.** Fix $`0<\gamma\le1`$ and any positive integer $`t`$ such
that $`\sum_{j\ge t}\beta_j>0`$. For all $`S\subseteq V`$ satisfying
```math
\log |\{x\setminus S:x\in F\}|\le(1-\gamma)L,              \tag{1}
```
and all nonempty $`\mathcal Y\subseteq 2^S`$ with $`\log|\mathcal Y|=o(L)`$,
we have
```math
\Pr\big(\min_{y\in\mathcal Y}|(G_t\cap S)\mathbin\triangle y|\le o(L)\big)=o(1).   \tag{2}
```
This means any nonnegative sequence of radii sublinear in $`L`$
is allowed. In particular the theorem applies to two copies, where
$`\beta_2\ge3-1/c>0`$ by the mean bound and the
[two-fifths bound](pair-frequency.md). Taking $`\mathcal Y=\{V\}`$ and $`S=V`$ shows that
two independent rows have probability tending to zero of covering
all but $`o(L)`$ of the ground. No restriction on the ground size is
required. This gives a necessary condition if
Frankl's union-closed sets conjecture fails.

In particular, for any event $`D`$ of probability at least $`\alpha>0`$,
possibly depending on the full tuple, we have
```math
H(G_t\cap S\mid D\text{ occurs})=\Omega_{c,t,\beta,\gamma,\alpha}(L).
```
Otherwise, on some subsequence this entropy is $`o(L)`$. Markov's
inequality on the conditional negative log probability then gives
a set of $`\exp(o(L))`$ patterns of conditional mass at least $`1/2`$,
contradicting (2) at radius zero.

We first record a consequence of the proof of
[compression to linearly many labels](compression.md).

## Keeping a positive-probability event

Fix an integer $`t`$ and $`\alpha>0`$. Suppose $`E\subseteq F^t`$ is any
event of probability at least $`\alpha`$ under $`\nu^{\otimes t}`$.
For each $`\epsilon>0`$, sufficiently late in the sequence, there
is a law $`\sigma`$ on $`F`$ and a set $`J\subseteq V`$ of at most
$`KL`$ labels for a constant $`K=K(c,t,\alpha,\epsilon)`$ such that
```math
\sigma^{\otimes t}(E)\ge\alpha/2,\qquad
 H_\sigma(X_J)\ge(1-\epsilon)L,\qquad
 \max_{i\in J}\Pr_\sigma(i\in X)\le c+\epsilon.              \tag{3}
```

Indeed consider a single refinement in
[the construction](compression.md#tracking-possible-unions).
Write $`\mu`$ for the mixture of the current symbol laws, and $`\mu'_W`$
for the mixture after the data $`W`$ are observed. These are laws of
rows on the original ground. We have
```math
\mathbb E_W (\mu'_W)^{\otimes t}(E)\ge\frac{(k)_t}{k^t}\mu^{\otimes t}(E),
```
where $`(k)_t`$ is the falling factorial. In sampling from the new
mixture take $`t`$ independent uniform indices among the $`k`$ draws.
On distinct indices the conditional row laws are independent given
$`W`$, so after averaging they give the old product law. The possible
collisions only contribute a nonnegative term. Duplicate columns
deleted at the outset can be restored deterministically when testing
$`E`$.

In each stage of that construction there are five refinements with
$`k=\lceil x^{1/16}\rceil`$ and the sum over stages of $`x^{-1/64}`$
is $`O(B_0^{-1/64})`$ for the stopping parameter $`B_0`$. Hence the
expected event probability in the final state is at least
$`\alpha-o_{B_0\to\infty}(1)`$ by the collision bound
$`\binom t2/k`$. The retained set $`J`$ has at most $`e^{B_0}L`$ labels.
By [the final estimates](compression.md#one-application-of-the-universal-inequality),
the marginal cap on $`J`$ tends to at most $`c`$, and the expected
entropy deficit $`L-H_\sigma(X_J)`$ for the final mixture $`\sigma`$
is $`o(L)`$, taking first the sequence limit and then $`B_0\to\infty`$.
Here entropy of a mixture is at least the mean component entropy.
Thus first choosing $`B_0`$ large, then taking a sufficiently late term,
makes the expected event probability at least $`7\alpha/8`$ and the
probability of failing either other inequality in (3) at most
$`\alpha/4`$. Some realization gives (3).

## A partition with small rectangle discrepancies

It suffices to treat $`\beta_t>0`$. Indeed if $`j\ge t`$ has
$`\beta_j>0`$, draw $`j`$ independent rows. Test the event in (2)
at radius $`r`$ on the first $`t-1`$ rows together with each remaining
row in turn. The probability that all tests pass is at least
the original probability raised to the power $`j-t+1`$, by conditional
independence given the first $`t-1`$ rows and Jensen's inequality.
Then the union of all $`j`$ rows on $`S`$ is within $`(j-t+1)r`$ of
a union of $`j-t+1`$ targets. There are still only $`\exp(o(L))`$
such targets.

Suppose on a subsequence the event in (2) with radius $`r=o(L)`$
has probability at least $`\alpha>0`$. Apply (3) to this event with
a small fixed $`\epsilon<\gamma/2`$. Put
```math
B=\{x\cap J:x\in F\},\qquad W=J\cap S,\qquad
 \mu=\operatorname{law}_\sigma(X_J).
```
If $`G`$ is the union of $`t`$ independent rows of law $`\mu`$, then
```math
E=\{G\cap W\in\mathcal D\},\qquad \Pr(E)\ge\alpha/2 ,
```
where $`\mathcal D`$ consists of all patterns on $`W`$ within radius $`r`$
of some projected target. Since $`|W|\le KL`$ the binary entropy bound
on Hamming balls gives $`\log|\mathcal D|=o(L)`$ for fixed $`K`$.
We may also take $`E`$ to be any subevent of that condition with
the stated probability.

For any $`\eta>0`$ there is a partition $`C`$ of the **single-row**
space into a bounded number of cells depending only on $`t,\eta`$
with the following property. In all but $`\eta`$ total mass of cells
$`R`$ of the product partition $`C^t`$, write $`\Pr_R`$ for the
conditional product law on $`R`$ and $`d_R=\Pr_R(E)`$. Then
```math
|\Pr_R(E\cap Q)-d_R\Pr_R(Q)|\le\eta                       \tag{4}
```
for every rectangle $`Q\subseteq R`$, that is, every product of
subsets of the respective cells. We omit null cells.

Indeed start with a trivial partition. If exceptional cells have
mass greater than $`\eta`$, choose one violating rectangle in each
such cell and refine the single-row partition by **all** their side
sets. Each new product cell inside such a rectangle now lies entirely
in it. On each old exceptional cell, by Cauchy--Schwarz the mean
square change in the conditional probability of $`E`$ exceeds
$`\eta^2`$, since its mean change against the rectangle indicator
has absolute value above $`\eta`$. Hence the mean square conditional
probability increases by more than $`\eta^3`$ overall. It cannot
exceed one, and a step starting from $`b`$ cells produces at most
$`b2^{t b^t}`$ cells. This proves the assertion.

Take $`\eta<\alpha/8`$. Call a product cell good if (4) holds and
$`d_R\ge\alpha/4`$. These cells have total mass at least $`\alpha/8`$,
since the contribution to $`\Pr(E)`$ of all the others is at most
$`\eta+\alpha/4`$.

## Revealing bits at low entropy cost

Write $`p_i(C)`$ for the conditional inclusion probability of label
$`i`$ in a single-row cell. Take $`0<\theta<1/2`$. Refine the single-row
symbol $`C`$ by revealing the actual bits at the labels $`i\in W`$
with $`p_i(C)>1-\theta`$. This costs at most $`KL h(\theta)`$
in mean conditional entropy by subadditivity, where $`h`$ is binary
entropy. For a good product cell $`R=C_1\times\cdots\times C_t`$
put
```math
T_R=\{i\in W: p_i(C_j)\le1-\theta\text{ for all }j\}.
```
At every bit of $`W\setminus T_R`$ at least one side is revealed
and gives a one except with conditional probability at most
$`\theta`$, under the product law on $`R`$.

For each good cell $`R`$ and each side $`j`$, we make an additional
refinement on $`C_j`$. Draw $`k`$ independent tuples of the other
$`t-1`$ rows from their conditional laws on the other sides.
Treat these tuples as fixed parameters of the refinement.
For $`x\in C_j`$ and each tuple, reveal whether inserting $`x`$ as
the $`j`$th input gives $`E`$. If it does, also reveal the union
pattern on $`W`$. For fixed parameters this costs at most
$`k\log(1+|\mathcal D|)`$ in entropy. It identifies $`x_i`$ whenever
one such successful tuple omits $`i`$ in every other input.

Fix $`i\in T_R`$. For $`x\in C_j`$ write $`v(x)`$ for the probability
under one random tuple that $`E`$ holds and all other inputs omit $`i`$.
Let $`b=\alpha\theta^{t-1}/8`$. The exceptional set $`A`$ of $`x`$ with
$`v(x)<b`$ has conditional mass at most $`\eta/b`$ on $`C_j`$.
Indeed take the rectangle in (4) with $`j`$th side $`A`$ and all
other sides omitting $`i`$. Its product mass is at least
$`\Pr_{C_j}(A)\theta^{t-1}`$, so
```math
b\Pr_{C_j}(A)\ \ge\ \Pr_R(E\cap Q)
 \ \ge\ 2b\Pr_{C_j}(A)-\eta .
```
Consequently, averaging over the parameters and the row,
the probability that no tuple identifies $`x_i`$ in this way is
at most $`\eta/b+(1-b)^k`$.

Use all these refinements simultaneously, for every good cell
and every side, to give a common single-row symbol $`Z`$.
For each realized symbol take the family $`B_Z`$ of **all** rows
of $`B`$ agreeing with the bits revealed or identified by the symbol.
This family is nonempty, union-closed and contains the conditional
support. We need not impose the cell membership or the tests for
$`E`$ on this family. For fixed $`\theta,\eta,k`$ there are boundedly
many good cells, so uniformly in the parameters,
```math
H(Z)\le KL h(\theta)+o(L).                                \tag{5}
```
For a tuple of symbols call a bit determined if the indicated
bits alone determine that union bit on the product of their families
$`B_Z`$. On $`W\setminus T_R`$ one revealed one suffices, and on
$`T_R`$ it suffices to identify the bit in every input. By the
bounds above, averaging over the parameters, the mean number of
undetermined bits on $`W`$ conditional on a good product cell is
at most
```math
KL\big[\theta+t(\eta/b+(1-b)^k)\big].                     \tag{6}
```
Fix parameters attaining this bound averaged over all good cells
with their conditional weights. This uses only a finite random
choice and does not change (5).

## Applying the universal inequality

Put $`\lambda=\sqrt\epsilon`$. For the law of a row conditional on $`Z`$
let $`d_Z`$ be the deficit of its entropy from $`\log|B_Z|`$.
Apply the [negative-cylinder estimate (15)](equal-readings.md#large-upper-sets-for-laws-of-nearly-full-entropy)
to this law with tolerance $`\lambda`$. It gives a random nonempty
union-closed subfamily $`A`$ of $`B_Z`$ with mean frequencies at most
the conditional frequencies plus $`\lambda`$, and mean log size
at least $`\log|B_Z|-(1+1/\lambda)d_Z`$. Since
$`\mathbb E d_Z\le L-H(\mu)+H(Z)`$, choose $`\theta`$ so small that
$`K h(\theta)\le\epsilon`$. Then (5) gives
```math
\mathbb E\log|A|\ge L-(1+1/\lambda)(2\epsilon L+o(L)).
```
The mean frequencies are at most $`c+\epsilon+\lambda`$. Mix in the
singleton family of the empty row with probability
$`u=(\epsilon+\lambda)/(c+\epsilon+\lambda)`$ to reduce them to
at most $`c`$.

In any number of independent draws from the resulting law the log
count of possible unions is at most $`L`$. Indeed they lie in $`B`$
unless every draw is the added symbol, when the count is one.
For $`t`$ draws, if the added symbol never occurs and the symbols
select a good product cell, the number of undetermined bits bounds
the log count on $`W`$ in units of $`\log2`$. Off $`W`$ the log count
is at most $`(1-\gamma)L`$ by (1). Make $`\theta`$ smaller if needed,
then choose $`\eta`$ small and $`k`$ large enough that
```math
K[\theta+t(\eta/b+(1-b)^k)]\log2\le\gamma/2 .
```
By (6) the conditional mean log count on this event is at most
$`(1-\gamma/2)L`$. The event has probability at least
$`(1-u)^t\alpha/8`$.

The [universal inequality](random-families.md) now gives
```math
(1-u)\big[1-(1+1/\lambda)(2\epsilon+o(1))\big]
 \le 1-\beta_t(1-u)^t\alpha\gamma/16 .
```
Choose $`\epsilon`$ small enough in terms of $`c,t,\beta_t,\alpha,\gamma`$
to contradict this as $`L\to\infty`$. All choices involving $`K`$,
$`\theta`$, $`\eta`$, $`k`$ and the bounded partition are made after fixing
$`\epsilon`$. This proves (2).


---

[References](../references.md) · [Reproducible certificates](../code/README.md)
