# Full exchange from a constant number of central levels

Let $`A=X+F,\ B=Y+V`$ be disjoint bases partitioning a finite
matroid $`M`$, where $`|X|=|Y|=m`$ and $`|F|=|V|=3`$. For $`R\subseteq X`$,
$`T\subseteq Y`$ of equal size $`r`$, call $`(R,T)`$ feasible if
```math
 (X-R)+T+F,\qquad (Y-T)+R+V
```
are bases. We use no assumption on individual exchanges involving
the six distinguished elements.

**Theorem.** There is an absolute positive integer $`C`$ such that for
all sufficiently large $`m`$ the following holds. Put
$`k=\lfloor m/2\rfloor-C`$. If every $`(R,T)`$ with $`k\le r\le m-k`$
is feasible then a [full serial symmetric exchange](../README.md#the-open-problem)
exists. Under this promise a verified exchange can be found in
expected polynomial time with an independence oracle.

The assumption requires no orderings leading to those levels or
matching between the marker sets $`X,Y`$. We can contract common
elements before applying the theorem and restore their exchanges
separately.

## A family of targets near the center

Order $`X`$ and $`Y`$ separately, and for any $`S\subseteq[m]`$ consider
the target $`(R,T)`$ given by the positions in $`S`$ in these orders.
Use the strict sign patterns of
```math
 \big((-1)^j p(j)\big)_{j=1}^m,\qquad
 p(t)=\sum_{h=0}^4 u_h t^h,\quad u\in S^4 ,
```
taking the positive positions. Such a pattern alternates except at
at most four adjacent pairs, so there are at most
$`2\sum_{h=0}^4\binom{m-1}h=O(m^4)`$ patterns. Splitting into at most
five alternating intervals shows that every target size $`r`$ satisfies
```math
 r_0=\lfloor m/2\rfloor-2\le r\le m-r_0,\qquad |m-2r|\le5.
```

It suffices to reach every target by serial exchanges using only
the markers in $`X+Y`$. The prefixes may use different matchings.
Indeed the sign patterns are closed under complementation, so every
target then gives a vertex of the
[index complex](cube-three.md#an-index-condition-without-a-fixed-matching).
The [clipping construction](cube-three.md#the-faces-used) gives an
odd map of $`S^4`$ into that complex, this time multiplying each clipped
coordinate by $`(-1)^j`$. Interpolation at up to four zeros still
allows arbitrary signs there. Each resulting face is a cube of the
complex using pairs given by the two orders. The index criterion
therefore gives a full exchange. Given the paths, the local searches
are polynomial, since it suffices to enumerate cubes with at most four
free positions, one of the target patterns as a vertex and the
matching of the two orders.

## Searching for the prefixes

Put $`d=m-2k+2`$. Choose the two orders independently and uniformly.
For a fixed pattern the target $`(R,T)`$ is a pair of independent
uniform $`r`$-subsets. We refer to the labels of those subsets as
positives, with all other markers negative. A test of whether a
label is positive is a membership probe. This terminology concerns
only the choice of a target, separate from the matroid independence
tests.

After $`i<k`$ exchanges, each remaining row of $`X`$ has at least $`d+i`$
possible partners among remaining columns of $`Y`$, and conversely.
Indeed the current marker set in the first basis is a common basis of
```math
 (M/F)|(X+Y),\qquad (M^*/F)|(X+Y).
```
Remove the chosen row. In either test the resulting hyperplane
contains at least $`m-k`$ markers of $`X`$, so it contains at most
$`k-1`$ of $`Y`$ by the hypothesis at size $`k`$. As $`i`$ of the latter
have already moved, the two tests together leave at least
$`m-i-2(k-1-i)=d+i`$ choices. Interchanging the bases proves the
column assertion, now contracting $`V`$ in both tests.

We alternate the following two roles between the sides at every step.

* On one side choose a uniformly random remaining positive label
  directly.
* On the other side probe untested possible partners of that label
  in a fixed order until the first positive, and use it. Declare
  failure if there is none.

Only negative answers in the second operation are recorded for future
steps. Each positive found by either operation is immediately used.
For the direct choices, take the first remaining positive in a fresh
uniform priority order for that side and step. Use the **same** list
of priorities for all target patterns. For a fixed pattern,
conditional on the exchanges and recorded answers so far, the
unrevealed positives on each side remain uniform among untested
labels, independently between sides. A direct choice selects a
uniform positive while revealing no information about the rest, as
its fresh priority order is independent and the skipped labels
are ignored. Ordinary probes have the same conditional uniformity
by sampling without replacement.

At failure on a side at step $`i+1`$ at least $`d+i`$ recorded negatives
have accumulated there. This counts all recorded negatives, including
the new ones at the failed step. After $`k`$ successful exchanges,
any pairing of the remaining target labels works by the band
hypothesis. We take $`C`$ a sufficiently large constant, in particular
$`C\ge 10^4+1`$, so $`r_0-k+1\ge10^4`$.

## Early steps for all sign patterns at once

Consider failure at step $`i+1`$ for $`0\le i<m/10`$. Here $`d\ge1`$
is fixed independently of $`m`$. We bound the probability that any
alternating pattern fails this early by
```math
 o(1)+O\left(\sum_{i\ge0}(i+d)^4\rho^{i+d}\right)
```
for an absolute $`\rho<1`$. The sum tends to zero as $`d`$ increases.

First take one pattern, or more generally independent uniform target
sets of a given size $`r`$ with $`|m-2r|\le5`$. On the side probed at
step $`i+1`$, failure requires at least $`i+d`$ negative answers to
ordinary probes. There have been only $`\lfloor i/2\rfloor`$
positive ordinary probes on this side, by alternation. Throughout
these steps at least $`0.39m`$ positives remain unexposed on this
side, and there are at most $`0.51m`$ negatives for large $`m`$.
Thus the conditional probability of a negative at an ordinary
probe is at most $`0.57`$. Failure requires $`i+d`$ negatives in at
most $`3(i+d)/2`$ ordinary probes. Count up to this many probes,
padding by positives upon termination. If $`N`$ counts the negatives,
iterating conditional expectations gives
```math
 \Pr(N\ge i+d)
 \le (3/2)^{-(i+d)}\mathbb E(3/2)^N
 \le \left(\frac{1.285^{3/2}}{1.5}\right)^{i+d},
```
with base strictly below one. For $`i+d>B\log m`$, a union bound
over the $`O(m^4)`$ patterns and a geometric sum give $`o(1)`$ on
choosing the absolute constant $`B`$ sufficiently large.

For $`i+d\le B\log m`$ we account for all patterns together.
Use fresh independent priority permutations for the direct positive
choices, sharing them across all patterns. A direct choice takes the
first remaining positive in its priority order. The algorithm learns
only this choice. In particular all negatives skipped in finding it
remain unexposed in the algorithm unless previously exposed.
The ordinary probes use fixed label orders. Use no information about
the random marker orders or the pattern beyond membership queries,
and no outcomes from the other runs.

For the analysis, fix the priorities. This gives a deterministic
decision tree, now recording every membership queried in implementing
the choices, including skipped negatives. Record each label just once,
reusing its answer on repeat queries without changing the algorithm.
A transcript of $`t`$ answers therefore specifies $`t`$ distinct queried
labels and their required memberships. We may truncate a transcript
even during a direct choice. Under independent fair membership bits
a specified transcript has probability $`2^{-t}`$.

For $`t\le8B\log m`$ the probability over the two random marker
orders that **some** pattern realizes a specified transcript is
```math
 O((t+1)^4\,2^{-t}).
```
Indeed after removing the alternating signs, at most four switches
remain. On the queried positions alone the same values can be realized
by placing every switch just before a queried position. Choose a
starting sign and at most four queried labels to mark these positions,
in $`O((t+1)^4)`$ ways. Condition on the positions of these $`a\le4`$
labels. This fixes a pattern, with at most $`m/2+3`$ occurrences of
either sign after restoring alternation. The remaining positions are
sampled without replacement in each order, independently across
orders. The conditional probability of the other $`t-a`$ requirements
is at most
```math
 \left(\frac{m/2+3}{m-t}\right)^{t-a}
 \le 2^{a-t}\exp(O((t+1)^2/m)).
```
Labels from the two orders may occupy the same position. A single
label suffices to mark any such switch. This proves the bound.

Stop the analysis at $`T=8(i+d)`$ distinct queries or the end of
step $`i+1`$, whichever comes first. On reaching $`T`$, at most
$`2i+2\le T/4`$ answers are positive, since each positive found is
used immediately in a choice. Under independent fair bits this has
probability exponentially small in $`T`$. Indeed if $`Z`$ is the number
of positives in $`T`$ independent trials, use
$`\Pr(Z\le T/4)\le2^{T/4}\mathbb E2^{-Z}=2^{T/4}(3/4)^T`$.
Summing the transcript bound over these truncated leaves therefore
handles this possibility.

For failure leaves shorter than $`T`$, compare the fair bits with
independent uniform target sets on the two sides, each of size
$`\lfloor m/2\rfloor`$. For fixed priorities each transcript of length
$`t<T`$ has probability at least
```math
 \left(\frac{\lfloor m/2\rfloor-T}{m}\right)^t
 \ge 2^{-t}/2
```
under this comparison law for all sufficiently large $`m`$. Hence
twice the failure probability under that law bounds the total fair
probability of these leaves. Now average over priorities, returning
to the algorithmic history where each direct choice reveals only
one uniformly sampled remaining positive. The single-pattern bound
at the start of this section therefore applies. Combining it with
the transcript bound and summing over the early steps proves
the claim.

## The last part of the random search

We bound the probability of a failure when $`i\ge m/10`$, first
for a single target and one side. Here $`r`$ is its target size,
$`n=m-r`$ the initial number of negatives, and $`q=r-i`$ the number
of positives still needed at the start of the step. The algorithm
is probing that side at this step, so the positive counts at its
successive probing steps so far, listed in reverse order, are
$`q,q+2,\ldots,r'`$ with $`r'\le r`$. Extend each probing step if
necessary, after a failure using arbitrary untested labels until
a positive has been found. Extend the schedule of probing and
direct choices through step $`i+1`$ even if the algorithm halted
earlier. The law of positive and negative counts is unaltered
up to a first failure.

Write $`N`$ for the number of remaining negatives after this extended
probe. At failure at least $`d+i`$ negatives must have been revealed,
so
```math
 N\le n-d-i=q+(m-2r)-d\le q.
```
We have $`q\ge r_0-k+1`$, which we take to be at least $`10^4`$,
and $`q/r\le 0.81`$ for large $`m`$.

There is a useful description of the law of $`N`$. Take independent
exponential random variables $`E_p`$ of rate $`p`$ for
$`p=q,q+2,\ldots,r'`$, and put $`T=\sum_p E_p`$. Then
```math
 N\mid (E_p)_p\sim\mathrm{Binomial}(n,e^{-T}).
```
Indeed a probing step starting with $`p`$ positives reveals a uniform
permutation up to its first positive, as one sees by assigning
independent rate-one exponential clocks. The first positive clock
has rate $`p`$, independent of all negative clocks. The remaining
negatives are independently retained with probability $`e^{-E_p}`$
conditional on this time. Clocks can be sampled afresh at each
probe since membership on the untested labels remains uniform.
A direct choice of a positive removes no negative.

Set $`\lambda=q/100`$. By independence,
```math
 \log\mathbb E e^{\lambda T}
 \le \frac{\lambda}{0.99}\sum_p \frac1p
 \le \frac{\lambda}{0.99}\left(\frac1q+\frac12\log(r/q)\right).
```
The first inequality uses $`-\log(1-x)\le x/(1-x)`$ and the second
an integral comparison. Thus
```math
 \Pr[T>\tfrac34\log(r/q)]\le
 \exp\{1-0.002q\log(r/q)\}=O(m^{-10}).
```
Indeed $`q\log(r/q)`$ is concave, so its minimum on
$`[10^4,0.81r]`$ is at an endpoint. Otherwise the conditional mean
of $`N`$ is at least
```math
 n(q/r)^{3/4}=q(n/r)(r/q)^{1/4}\ge1.04q ,
```
and is at least a positive constant times $`m^{1/4}`$.
The binomial lower tail gives $`\Pr[N\le q\mid(E_p)_p]\le \exp(-\Omega(m^{1/4}))`$ on this event. For instance apply Markov's
inequality to $`e^{-N/50}`$, whose conditional expectation is at most
$`\exp(-(1-e^{-1/50})\mathbb E[N\mid(E_p)_p])`$.
A union bound over both sides, all steps and all $`O(m^4)`$ target
patterns gives probability $`o(1)`$ of any such late failure.

## Conclusion

Take $`C`$ large enough that the early failure bound is below $`1/3`$
for both possible values of $`d`$ and all sufficiently large $`m`$.
The late failure probability is then below $`1/3`$ as well.
Consequently all the target paths exist simultaneously with
probability at least $`1/3`$. Resample the two orders and the
priorities independently after a failure. Every trial uses only
polynomially many operations and independence queries, and we can
verify the resulting full exchange directly. This proves the theorem.

The same proof needs only the following conditions.

1. Every reachable marker state after $`i<k`$ steps gives at least
   $`d+i`$ unused marker partners for each unused marker on either
   side.
2. At each $`r_0\le r\le m-r_0`$, for independent uniform $`r`$-subsets
   the probability that some subpair of equal sizes between $`k`$
   and $`r`$ fails feasibility is $`o(m^{-4})`$.

Here reachability uses only marker exchanges, and both assumptions
refer to the fixed initial instance. The second condition costs
$`o(1)`$ in the union bound over the target patterns. It suffices,
for instance, if among all equal-sized pairs at each level from
$`k`$ to $`m-r_0`$ the infeasible fraction is $`o(m^{-2C-10})`$.
Indeed a uniformly random subpair of a given size is uniform at its
own level, and there are $`O_C(m^{2C+6})`$ subpairs to test at the
indicated sizes. No verification of these sufficient hypotheses is
included in the algorithmic bound.

## The levels below and above the band can fail

Here are real examples for all sufficiently large $`m`$, written
$`[I\mid H]`$ as in the [signed-minor argument](signed.md).
Let $`K=H^{-T}`$, so feasibility tests the two minors on $`R,T`$
of $`H,K`$. Write $`F=\{f_1,f_2,f_3\}`$ and $`V=\{v_1,v_2,v_3\}`$.
We prescribe rows of $`H,K`$ indexed by $`F`$ and by one member
$`x\in X`$, in the coordinates $`Y+V`$.

Choose $`P,Q\subseteq Y`$ of size $`m-k+1`$ with union $`Y`$.
Choose distinct $`z_1,z_2,z_3\in P-Q`$ and two further distinct
markers $`y_1,y_2\in Y`$ outside those three. Set
```math
 H_{f_j}=e_{v_j}+e_{y_j}\quad (j=1,2),\qquad
 K_{f_j}=e_{v_j}+e_{z_j}\quad(j=1,2,3).
```
Take $`H_{f_3}`$ with support of size $`m-k+1`$ inside $`Y`$, containing
$`z_3`$ and avoiding $`z_1,z_2`$, with entries all one there.
These three pairs of rows have the required dual dot products.

Give $`H_x`$ ones on $`P`$, zeros on $`Y-P`$, and $`-1`$ on $`V`$.
Give $`K_x`$ support $`Q`$ on $`Y`$ with entries summing to zero
on the support of $`H_{f_3}`$. This is possible since the
intersection has size at least $`d`$. Set its $`v_1,v_2`$ entries
to make it orthogonal to $`H_{f_1},H_{f_2}`$, then its $`v_3`$
entry to give $`H_x\cdot K_x=1`$.

Complete the remaining rows of $`H`$ by a generic ordered basis of
the orthogonal complement of the four specified $`K`$ rows. The
remaining $`K`$ rows are then a generic basis of the orthogonal
complement of the specified $`H`$ rows. Indeed these complementary
spaces pair nondegenerately and taking dual bases in them is
an invertible rational map. Here generic means avoiding finitely
many proper polynomial zero sets.

Both spaces project onto all coordinates of any $`T\subset Y`$ of
size at most $`m-k`$. This is equivalent to the corresponding four
prescribed rows spanning no nonzero vector supported on $`T`$.
For the prescribed $`H`$ rows the only combinations vanishing on $`V`$
are multiples of $`H_{f_3}`$, since $`H_x`$ is the only row meeting $`v_3`$.
For the prescribed $`K`$ rows those combinations form a line whose
nonzero vectors all have support containing $`Q`$, since every
$`z_j`$ lies outside $`Q`$.

For $`k\le|T|\le m-k`$ the restrictions of $`H_x,K_x`$ to $`T`$
are both nonzero. Thus in either test any indicated minor is
generically nonzero. One can complete the possible specified row
on $`T`$ to independent rows by surjectivity, lift the added rows
and extend them to a basis of the corresponding space. The
finitely many conditions therefore hold simultaneously.

At every positive level below $`k`$, taking $`x\in R`$ and
$`T\subseteq Y-P`$ gives failure. At every level above $`m-k`$
take $`T`$ containing the support of $`H_{f_3}`$. The rows of $`K`$
indexed by $`X`$ annihilate this vector, so the indicated minor
is singular. In particular exchanging all the markers fails.
The row $`x`$ has exactly $`|P\cap Q|=d`$ partners among the markers
initially. The example also has triangles and triads, since the
rows indexed by $`f_1,f_2`$ have support of size two in both tests.
