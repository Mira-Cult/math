# Predicting unseen bits from columns whose frequencies rise

[Back to the collection overview](../README.md)


Write $`c<1/2`$ for the [abundance infimum](nonattainment.md),
assumed strictly below half. Use natural logarithms. On a
union-closed family $`F`$ let $`X`$ have any law, and put
```math
L=\log |F|,\quad D=L-H(X),\quad p_i=\Pr(i\in X).
```
Fix $`0<u\le v<1/2`$ and a set $`S`$ of $`s>0`$ points whose
probabilities belong to $`[u,v]`$. Write
```math
C=\sum_{i\in S}h(p_i)-H(X_S),\qquad r=\frac1{2(1-v)}.
```
Here $`h`$ is binary entropy and $`C`$ is the total correlation on $`S`$.
Include each point of $`S`$ in $`R`$ independently with probability
$`r`$, independently of $`X`$, and reveal $`W=(R,X_R)`$.

**Theorem.** Consider any sequence with $`s\to\infty`$,
$`s=\Omega(L)`$, $`C=o(s)`$ and $`D=o(L)`$.
There exist $`\eta,\delta>0`$ depending only on $`c,u,v`$ and the
constant in $`s=\Omega(L)`$ such that both conclusions below
hold eventually.

1. Let $`J`$ consist of the points outside $`S`$ whose inclusion
   probability given $`W`$ exceeds $`c+\eta`$. Then
   ```math
   H(X_J\mid W,X_S)\ge\delta s .                          \tag{1}
   ```
   This is entropy still present after giving the entire pattern
   on $`S`$.
2. Starting from $`W`$, query points outside $`S`$ in any adaptive
   order, stopping when all remaining points outside $`S`$ have
   conditional probabilities at most $`c+\eta`$. For example one
   may always query a remaining point above this bound until none
   exists. Let $`T`$ record the queried points and their answers.
   Then
   ```math
   I(T;X_{S\setminus R}\mid W)\ge\delta s .              \tag{2}
   ```
   Thus the answers predict a linear amount of information about
   the *unseen* part of the pattern. The query rule may be any
   deterministic function of the data so far.

The assertion applies in particular to laws of nearly full entropy
with all marginals at most $`c+o(1)`$. In that setting the points
selected in (1), and all points queried by the example rule in (2),
must have undergone a rise in their conditional probabilities.
The result does not assert existence of such an $`S`$.

## A finite bound

Take any $`\eta\ge0`$. Allow a query tree as in (2) starting from
$`W`$ but with arbitrary stopping rule. At its end let $`J=J(W,T)`$
be the remaining points outside $`S`$ whose conditional probabilities
given $`W,T`$ exceed $`c+\eta`$. Put
```math
I=I(T;X_{S\setminus R}\mid W),\qquad B=H(X_J\mid X_S,R,T).
```
Use the [universal distribution](random-families.md) $`\beta`$
on integers $`t\ge2`$, with $`m=\sum_t t\beta_t\le1/c`$. Define
```math
\begin{aligned}
 g&=\min_{1-v\le q\le1-u}
       \big[h(rq+(1-r)q^2)-h(q)\big]>0,\\
 b&=\log((1-u)/u),\\
 \Delta&=m C+(m-1)I.
 \end{aligned}
```
Indeed $`1/2\le rq<rq+(1-r)q^2<q`$. For every $`\xi>0`$ we have
```math
gs+C\le B+(m-1)I+\Delta+b\sqrt{s\Delta/2}
        +(1+1/\xi)D+(m+1)\frac{\eta+\xi}{c+\eta+\xi}L .     \tag{3}
```
For (1) take no queries, so $`I=0`$. For (2) the stopping criterion
gives $`B=0`$. Taking $`\eta,\xi`$ small fixed and then $`\delta`$ small
proves both conclusions. For uniform $`X`$ one can let $`\xi\downarrow0`$
in (3). More generally the conclusions also follow for $`s=o(L)`$
if $`D=o(s^2/L)`$ and $`\eta`$ is a sufficiently small constant times
$`s/L`$, by taking $`\xi`$ of the same order.

## Conditioning on common data

Given $`(W,T)`$, take $`t`$ independent rows with the conditional law
of $`X`$, and let $`Y_t`$ denote the union of their patterns on $`S`$.
In particular $`(Y_t)_R=X_R`$. We show
```math
\begin{aligned}
 \sum_t\beta_t H(Y_t)-H(X_S)
 \le B+(m-1)I
     +(1+1/\xi)D+(m+1)\frac{\eta+\xi}{c+\eta+\xi}L .
 \end{aligned}
\tag{4}
```
Apply the universal inequality **separately** for each realization
of $`(W,T)`$. First sample the remaining pattern on $`S`$ and the
bits on $`J`$ from their joint conditional law. Consider the fibre of
$`F`$ matching these values, $`X_R`$ and all query answers. It is
nonempty and union-closed. At fixed $`R`$ these fibres are cells
of a partition, since the adaptive choices are determined by the
answers. Rules on null histories may be extended arbitrarily.
Thus the mean deficit of conditional entropy from the log fibre
size is at most $`D`$, by the chain rule for divergence from the
uniform law on $`F`$.

In each fibre use the [negative-cylinder estimate (15)](equal-readings.md#large-upper-sets-for-laws-of-nearly-full-entropy)
with tolerance $`\xi`$. This gives a random union-closed subfamily
whose mean frequencies are at most the conditional frequencies plus
$`\xi`$, and whose mean log size is at least the conditional entropy
minus the fibre deficit divided by $`\xi`$. Set to zero the fixed points
in $`S`$, in the transcript and in $`J`$. This is injective within
each fibre and keeps the original ambient ground. After averaging over the pattern and the bits on $`J`$,
all mean frequencies at fixed $`(W,T)`$ are at most $`c+\eta+\xi`$.
Mix in the singleton family of the empty row with probability
$`\sigma=(\eta+\xi)/(c+\eta+\xi)`$ to bring this bound down to $`c`$.
Averaged over the common data, the single-family log size has
expectation at least
```math
L-H(X_S)-H(T\mid X_S,R)-B-(1+1/\xi)D-\sigma L.
```

For $`t`$ draws without the extra singleton, all pre-erasure unions
belong to the fibre of $`(Y_t,T)`$ at fixed $`R`$, imposing no
condition on $`J`$. Indeed the query path depends only on $`R,X_R`$
and earlier answers, which all inputs share. Erasure is on the
same set for every draw, so the output count is bounded by this
fibre size. Write $`P`$ for the pattern and transcript probabilities
under the uniform row with the same query rule and with $`R`$
independent. The log count is at most
```math
L+\log P(X_S=Y_t)+\log P(T\mid X_S=Y_t,R),
```
where the last term is evaluated at the realized transcript.
Both probabilities are positive by union closure. Averaging the two
logarithms separately gives at most $`-H(Y_t)-H(T\mid Y_t,R)`$ by
the entropy inequality. If any extra singleton appears we use $`L`$,
since the actual output is still a projection of a union in $`F`$
unless all draws are the extra singleton. This costs at most
$`t\sigma L`$ on average. Apply the universal inequality and use
```math
\begin{aligned}
 H(T\mid X_S,R)-H(T\mid Y_t,R)
 &= I(T;Y_t\mid W)-I\le (t-1)I.
 \end{aligned}
```
The inequality follows by revealing all $`t`$ input patterns in place
of their union and using their conditional independence given
$`(W,T)`$. This gives (4).

## Entropy of the union pattern

Put $`q_i=1-p_i`$ and $`v_{it}=rq_i+(1-r)q_i^t`$ for $`i\in S`$.
Compare our experiment to taking a product row on $`S`$ with
the original one-point probabilities, sharing the bits on $`R`$
and independently resampling all other bits for the $`t`$ inputs.
After forgetting $`R`$ the reference union law $`Q_t`$ is product
with omission probabilities $`v_{it}`$.

The relative entropy of the actual union law to $`Q_t`$ is bounded
by
```math
D(\operatorname{law}(Y_t)\Vert Q_t)\le t C+(t-1)I=:D_t .
```
Indeed retain $`R`$ and all input patterns. The shared bits on $`R`$
cost their divergence from the product law. Each of the $`t`$
remaining patterns, conditional on $`W`$, costs the conditional
divergence from the corresponding product law. By the chain rule
the sum of these costs is at most $`t C`$. There is also the
conditional total correlation among the remaining patterns given
$`W`$. This is at most $`(t-1)I`$, since in the chain rule each pattern
after the first has mutual information with its predecessors at
most its mutual information with $`T`$ given $`W`$. Now use data
processing.

Since $`Q_t`$ is product, the sum of the squared differences between
the actual and reference omission probabilities is at most $`D_t/2`$
by the entropy chain rule and Pinsker's inequality. The log odds
of all $`v_{it}`$ lie in $`[0,b]`$. Consequently the cross entropy
against $`Q_t`$ differs from $`H(Q_t)`$ by at most $`b\sqrt{sD_t/2}`$
by Cauchy--Schwarz. Thus
```math
H(Y_t)\ge\sum_{i\in S}h(v_{it})-D_t-b\sqrt{sD_t/2}.
```
For every $`t\ge2`$, $`1/2\le v_{it}\le rq_i+(1-r)q_i^2`$, so
$`h(v_{it})\ge h(p_i)+g`$. Average over $`\beta`$, use concavity
of the square root and apply (4). This proves (3).

### An alternative linear error

The term $`b\sqrt{s\Delta/2}`$ in (3) can also be replaced by
$`b(m-1)(C+I)`$. To see this, write $`z_i=\Pr(i\notin X\mid W,T)`$
and use binary divergence $`d(x\Vert q)`$. For $`t\ge2`$ the function
```math
x\longmapsto(t-1)d(x\Vert q)-x^t
```
is convex for $`0<q<1`$, since $`t x^{t-1}(1-x)\le1`$ on $`[0,1]`$
by the binomial theorem. Thus the increase in omission probability
over $`v_{it}`$ is
```math
\mathbb E[1_{i\notin R}(z_i^t-q_i^t)]
 \le (t-1)\mathbb E[1_{i\notin R}d(z_i\Vert q_i)].
```
Indeed the linear term of the tangent at $`q_i`$ has zero mean,
since $`R`$ is independent of the original row. The sum over $`i`$
of the expected divergences on the right is at most $`C+I`$.
This follows by bounding the sum by the conditional divergence
of the full pattern outside $`R`$ from its product reference, first
conditioning on $`W`$ at cost at most $`C`$ and then on $`T`$ at extra
cost $`I`$. The loss in cross entropy is at most $`b`$ times the
sum of the increases in omission probabilities, which are
nonnegative by Jensen. This gives the claimed replacement
after averaging.


---

[References](../references.md) · [Reproducible certificates](../code/README.md)
