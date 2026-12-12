# Serial exchange with linearly many independence queries

This manuscript gives an algorithm for
[Gabow's two-block problem](../README.md#the-open-problem) under the
[quarter-rank girth deficit bound](quarter-deficits.md#theorem-and-setup). We
use its definitions of states, intervals and exceptions, as well as the uniform
subset operators of
[dense exchange graphs](dense-exchanges.md#uniform-subset-operators).

**Theorem.** Let $`A,B`$ be disjoint size-$`n`$ sets and $`M_1,M_2`$ rank-$`n`$
matroids on their union in which both are bases. Assume
```math
 \max\{d(M_1^*),d(M_2)\}+\max\{d(M_1),d(M_2^*)\}\le n/4 ,
```
where $`d(N)=n+1-g(N)`$ and $`g(N)`$ denotes the smallest circuit size. A randomized
algorithm finds a monotone path from $`A`$ to $`B`$ through common bases with
probability $`1-o(1)`$ uniformly as $`n\to\infty`$. It uses polynomial time and
$`O(n)`$ independence queries, with a deterministic cap even on failure. The
absolute constants are very large.

For $`M_1=M`$, $`M_2=M^*`$ this gives the complementary prefixes using only the
independence oracle of $`M`$. Every query checks a set of size $`n`$, so a dual
query is answered by testing its complement. In this case the leading constant
can be taken to be two up to $`o(1)`$ if an upper bound $`k=o(\sqrt n)`$ on
$`d(M)+d(M^*)`$ is supplied. We prove a matching lower bound even when the inputs
are sparse paving.

We give details of how the algorithm controls the effect of conditioning on its
earlier cuts. Each recursive split produces two short outer intervals and a long
middle interval. Only an outer interval shares an endpoint with its parent. We
check levels near the endpoints by sampling and control the other levels in
expectation over the split. Allowing a second trial after a failed recursive
call gives a linear query budget.

## Input estimates

We use these two [estimates](quarter-deficits.md#theorem-and-setup).

* For either direction in the entire instance, at a level with $`t`$
  labels remaining per side the fraction of all states that are
  exceptions at threshold $`\gamma_0=0.294`$ is at most $`e^{-ct}`$ for
  an absolute $`c>0`$ and all sufficiently large $`t`$.
* In a length-$`m`$ interval with feasible endpoints, suppose in each
  direction, at each level with at least $`m/100`$ remaining labels per
  side in that direction, this fraction at threshold $`\gamma=0.295`$
  is at most $`m^{-16}`$. Then for sufficiently large $`m`$ a full path
  exists. Also, for fixed $`0<\theta<1/10`$, choose a uniform integer
  distance in $`[\theta m,2\theta m]`$ from either endpoint and a
  uniform state at that distance. The probability of feasibility is
  at least $`1/400`$ for sufficiently large $`m`$.

We also record the variance bound for subset averaging. For $`1\le t\le l<m`$,
take independent uniform $`l`$-subsets on the two sides of an $`m`$-interval and
average a function of two $`t`$-sets over their corresponding independent uniform
$`t`$-subsets. The variance of this conditional average is at most
```math
 \frac{t(m-l)}{l(m-t)}
```
times the variance of the original function. Indeed the operator on one side is
$`U_{l-1}\cdots U_t`$, with squared norm on nonconstant modes at most
```math
 \prod_{k=t}^{l-1}\left(1-\frac{m}{(k+1)(m-k)}\right)=\frac{t(m-l)}{l(m-t)} .
```
On the product, every nonconstant mode has a nonconstant factor on at least one
side.

## Three-way cuts and two ranges of levels

Take the fixed constants
```math
 \theta=10^{-200},\quad K=\theta^{-2},\quad H=20K,\quad
 \delta=1/(100K),\qquad b=1/20 .
```
In a length-$`m`$ interval and one direction, write $`F_t`$ for the fraction of all
states with $`t`$ remaining positions per side that are feasible and have more
than a $`\gamma(t)=\gamma_0+t^{-1/4}`$ fraction of neighbors missing at some
vertex in that interval. Define
```math
 S=\sum_{T\le t\lt m^\delta} t^H F_t,\qquad
 \Phi_{\rm dir}=m^{1/8}\sum_{m^\delta\le t\le m} t^K F_t .
```
Here $`T`$ is a sufficiently large fixed integer. Let $`\Phi`$ be the sum of
$`\Phi_{\rm dir}`$ in both directions. Call the interval admissible if
$`S\le1+m^{-b}`$ in both directions. All estimates below are uniform as the
interval length grows. We need them only for lengths sufficiently large that
$`m^\delta>T`$.

For large $`n`$ the root interval is admissible by the global estimate, increasing
$`T`$ if needed, and $`\Phi`$ there decays faster than any inverse power of $`n`$. For
any sufficiently large admissible interval with $`\Phi\le1`$ we have
$`F_t\le t^{-K}`$ at $`t\ge m/100`$, and $`\gamma(t)\le\gamma`$ there. Hence the walk
estimates apply if its endpoints are feasible.

In an admissible parent of length $`m`$ with feasible endpoints and $`\Phi\le1`$,
draw two lengths $`l_1,l_3`$ independently uniformly among integers in
$`[\theta m,2\theta m]`$. Put $`l_2=m-l_1-l_3`$. Split independent uniform orders of
the two sides into consecutive intervals of these lengths, defining two cut
states. For fixed lengths, the indicators of their feasibility have covariance
of absolute value at most
```math
 \sqrt{\frac{l_1l_3}{(m-l_1)(m-l_3)}}\le3\theta .
```
Indeed the second cut uses subsets of size $`m-l_3`$, and the first cut is uniform
among their pairs of $`l_1`$-subsets. Apply the variance bound and Cauchy–Schwarz.
The marginal probabilities for fixed lengths depend only on $`l_1`$ and only on
$`l_3`$, respectively. Thus by averaging over lengths both cuts are feasible with
probability at least
```math
 c_0=10^{-7}.
```

For each child, the endpoint in a direction means the endpoint towards which
that direction moves. We check the two quantities above for a child of length
$`l`$ at fixed lengths, without conditioning on feasibility. Write primes for its
quantities.

### A direction with a new endpoint

Let $`r`$ steps lie beyond the child's endpoint in this direction, so
$`r\ge\theta m`$. Averaged over the cuts, a uniform child state with $`t`$ labels
remaining is a uniform parent state with $`t+r`$ labels remaining, and the
remaining child labels are independent uniform $`t`$-subsets of the remaining
parent labels. This follows by splitting independent uniform permutations. We
have
```math
 \gamma(t)-\gamma(t+r)\ge c_\theta t^{-1/4},\qquad
 c_\theta=1-(1-\theta)^{1/4}>0
```
since $`t/(t+r)\le1-\theta`$. The hypergeometric moment estimate gives
```math
 \mathbb E F'_t\le F_{t+r}+2t\exp(-c_\theta^2\sqrt t/2),\qquad t\ge T.
```
Indeed outside the parent exception at a feasible state the number $`Z`$ of
missing neighbors at a given sampled vertex satisfies
$`\mathbb E(1+a)^Z\le(1+\gamma(t+r)a)^t`$ by expanding and using sampling without
replacement. Take $`a=c_\theta t^{-1/4}`$ and use $`\log(1+a)\ge a-a^2/2`$, with $`T`$
large enough that $`\gamma(t)\le1`$. Sum over $`2t`$ positions.

Since $`t+r\ge\theta m>m^\delta`$ for large $`m`$, $`F_{t+r}\le(\theta m)^{-K}`$. We
obtain
```math
 \mathbb E S'\le o(1)+
 \sum_{t\ge T}2t^{H+1}\exp(-c_\theta^2\sqrt t/2)\le c_0/100
```
for large enough $`T,m`$, using $`\delta(H+1)<1`$. In the other range,
$`t\ge l^\delta`$ implies that even after multiplication by the polynomial weights
the exponential error sums to $`o(m^{-1})`$. Thus
```math
 \mathbb E\Phi'_{\rm dir}\le (1-\theta)^K\Phi_{\rm dir}+o(m^{-1}),
```
since $`t^K\le(1-\theta)^K(t+r)^K`$.

### An outer child towards its shared endpoint

Here $`l\in[\theta m,2\theta m]`$. The child states at $`t`$ remaining positions
come from choosing $`t`$-subsets of the random $`l`$-sets, counting back from the
shared endpoint. Available moves at such a state are identical in parent and
child, as all $`t`$ remaining labels are in the child. Thus $`\mathbb E F'_t=F_t`$
and
```math
 \mathrm{Var} F'_t\le\frac{2t}{\theta m}F_t
```
by subset averaging. We have $`\mathbb E S'\le1+m^{-b}`$, and by the triangle
inequality on centered functions and Cauchy–Schwarz,
```math
 \mathrm{Var} S'
 \le \frac{2}{\theta m}
 \left(\sum_{T\le t\lt l^\delta}t^H F_t\right)
 \left(\sum_{T\le t\lt l^\delta}t^{H+1}\right)
 =O(m^{-1+\delta(H+2)})=o(m^{-2b}).
```
So $`S'\le 1+3m^{-b}/2`$ with probability $`1-o(1)`$. Also
```math
 \mathbb E\Phi'_{\rm dir}
 \le (2\theta)^{1/8}\Phi_{\rm dir}
     +l^{1/8-\delta(H-K)}(1+m^{-b})
 \le (2\theta)^{1/8}\Phi_{\rm dir}+O(m^{-0.065}).
```
The second term accounts for the range $`l^\delta\le t<m^\delta`$ that changes
sums.

### Checking the small levels

In one attempt at a split, draw cuts as above and test both cuts for
feasibility. For each child in both directions, estimate each $`F'_t`$ in $`S'`$ by
the mean of $`\lceil m^{0.7}\rceil`$ independent samples. A sample draws a uniform
state at this level, checks feasibility, and if feasible checks its whole graph
for the direction, with at most $`2+2t^2`$ queries. Accept the attempt if both
cuts are feasible and the estimates of $`S'`$ are at most $`1+2m^{-b}`$ in the two
shared directions and at most one in the four new directions.

For every split the probability of error greater than $`m^{-0.3}`$ in any
individual sample mean is at most $`2\exp(-m^{0.1}/4)`$. To see this, a centered
Bernoulli variable $`W`$ satisfies $`\mathbb E e^{aW}\le e^{a^2}`$ for $`|a|\le1`$, by
the exponential series and $`|W|\le1`$. Apply the product bound at
$`a=\pm m^{-0.3}/2`$. A union bound shows that except with probability
$`o(m^{-10})`$ all estimates of $`S'`$ have error at most
```math
 m^{-0.3+\delta(H+1)}=o(m^{-b}).
```
In a shared direction $`l^{-b}\ge(2\theta)^{-b}m^{-b}>3m^{-b}`$, so in every
direction accepting an inadmissible child has probability $`o(m^{-10})`$.
Conversely the probability of acceptance in a single attempt is at least $`c_0/2`$
for large $`m`$. Indeed the two shared directions satisfy their stricter bounds
with probability $`1-o(1)`$, while for the four new directions the probability any
$`S'>1/2`$ is at most $`8c_0/100`$ by Markov's inequality. These estimates are
unconditional, so the cut feasibility lower bound suffices.

A round draws up to $`10^{10}\lceil\log_2(2m)\rceil`$ independent attempts, taking
the first accepted split. The probability of no accepted split or an
inadmissible child in the accepted split is $`O(m^{-9})`$. Call either outcome
defective. The law of a selected split, counting no output if none is accepted,
is dominated by $`2/c_0`$ times the original law of one split, by summing the
rejection probabilities. In particular for two independent rounds at the same
parent,
```math
 \mathbb E\sum_i\Phi_i\le10^{-6}\Phi+O(m^{-0.065}),\qquad\text{(1)}
```
where the sum ranges over all six children, using zero for missing splits. This
follows from the bounds on $`\mathbb E\Phi'_{\rm dir}`$ in each direction, since
$`24((2\theta)^{1/8}+(1-\theta)^K)/c_0<10^{-6}`$. Drawing and testing both rounds
costs $`O(m^{0.7+3\delta}\log m)=o(m^{0.8})`$ queries, including if a split is
never found.

## The algorithm and the linear cap

Put
```math
 e=1/1000,\qquad d=1/100,\qquad L=10/\theta .
```
Take a sufficiently large fixed integer $`m_0`$ and put $`C=10\cdot4^{m_0}`$. At
every call of length $`m`$, count all queries including descendants against a
local budget
```math
 \lfloor L B_m\rfloor,\qquad B_m=Cm(1-m^{-e}).
```
A query that would exceed a budget terminates the corresponding call with
failure, interrupting any active descendants. Only lengths $`m\ge\theta m_0`$
occur for large original $`n`$.

* For $`m\le m_0`$, use a table of at most $`4^m`$ states. Test feasibility
  and mark states reachable from the lower endpoint in increasing order
  of level, storing a predecessor for each new mark. Recover a path if
  the upper endpoint is marked. Otherwise return failure.
* For $`m>m_0`$, draw a round. If there is an accepted split, solve
  the three children recursively, stopping on the first failure. If
  all succeed, return the concatenated path. Otherwise, including if
  the round had no split, try once more with a fresh independent round
  and recursive calls. If this too fails, return failure.

All reported paths are valid. To verify the success probability we use the cost
of a call run with no ancestor budgets. Independent rounds and recursive calls
may always be sampled in advance for the analysis, even if the actual algorithm
stops early.

For any split with $`a_i=l_i/m`$,
```math
 B_m-\sum_i B_{l_i}
 = C m^{1-e}\left(\sum_i a_i^{1-e}-1\right)
 \ge c_2 C m^{1-e}
```
for a fixed $`c_2>0`$ by compactness, since $`a_i\in[\theta,1-2\theta]`$ and
$`\sum a_i=1`$. This covers all testing costs at the node with at least half the
displayed lower bound to spare, by increasing $`m_0`$. In particular a round with
three successful children always fits within the parent cap when tried first, by
summing child caps.

Let $`Q`$ be the number of queries in a call, and define its normalized positive
excess
```math
 D=\frac{(Q-B_m)_+}{Cm},\qquad 0\le D\le L.
```
For a sufficiently large fixed $`A_0\ge L^2`$ we prove by induction on lengths
that on admissible intervals with feasible endpoints,
```math
 \Pr(\mathrm{failure})\le\Phi+m^{-2d},\qquad
 \mathbb E D^2\le A_0(\Phi+m^{-d}).\qquad\text{(2)}
```
We include the auxiliary estimate
```math
 \Pr(D>0)\le m^{-d/2}\qquad\text{if }\Phi\le m^{-d}.\qquad\text{(3)}
```
Fix $`A_0`$ before choosing $`m_0`$ sufficiently large. For $`\Phi>1`$ the assertions
are trivial. For table calls with $`\Phi\le1`$, the walk estimates ensure
existence and $`2\cdot4^m\le B_m`$ for sufficiently large $`m_0`$ and
$`m\ge\theta m_0`$. The same upper bound applies to table cost in any case.

For an internal call with $`\Phi\le1`$, discard the event that either round is
defective, counting its probability $`O(m^{-9})`$ against the desired estimates
and its possible excess at most $`L`$. For the remaining analysis condition on
both selected splits and their admissibility, before drawing any child calls.
Write $`\Phi_i,D_i`$ for the respective child quantities. All six calls have
feasible endpoints and independent internal randomness, so (2)–(3) apply to
each. We average over the original good outcomes of the rounds using (1),
without renormalization. All asymptotic estimates are uniform.

### Failure

If the first round has no child failure then it succeeds. Suppose exactly one
first-round child fails, and all other children in the two rounds succeed with
cost at most $`2Cl_i`$ each. Then the parent also succeeds. Indeed the failed
child costs at most $`LCm(1-2\theta)`$ and all others together at most $`4Cm`$.
Including tests, this fits within the parent budget for large enough $`m`$, since
$`2\theta L=20`$. This verifies the statement even with nested caps.

For each first-round child $`i`$ let a large outcome in another child $`j`$ mean
failure or cost exceeding $`2Cl_j`$. By (2) its probability is at most
$`(1+A_0)(\Phi_j+l_j^{-d})`$. Parent failure therefore requires some first-round
failure and a large outcome in a different call. By conditional independence and
the union bound its probability is at most
```math
 \sum_{i\ {\rm first}}\left[
 \Phi_i+l_i^{-2d}\sum_{j\ne i}(1+A_0)(\Phi_j+l_j^{-d})
 \right].
```
Here the $`\Phi_i`$ part was multiplied by the trivial upper bound one. The result
is at most $`(1+o(1))\sum_i\Phi_i+O(m^{-3d})`$. Averaging with (1) and restoring
defective rounds proves the first bound in (2).

### Second moment

A first-round failure of any child contributes at most
$`L^2\sum_{i\ {\rm first}}(\Phi_i+l_i^{-2d})`$ to the conditional second moment.
Otherwise $`D\le\sum_{i\ {\rm first}}a_i D_i`$ by the budget slack. For each
first-round child the inductive estimates imply
```math
 (\mathbb E D_i)^2\le 2A_0\Phi_i+2A_0 l_i^{-3d/2}.
```
Indeed if $`\Phi_i>l_i^{-d}`$ use (2) directly, and otherwise use Cauchy–Schwarz
with (3). When expanding the second moment of $`\sum_i a_iD_i`$, each mixed term
factors by independence, and
$`2\mathbb E D_i\,\mathbb E D_j\le(\mathbb E D_i)^2+(\mathbb E D_j)^2`$. Hence
this second moment is at most
```math
 3A_0\sum_{i\ {\rm first}}\Phi_i+
 A_0 m^{-d}\sum_{i\ {\rm first}} a_i^{2-d}+O(A_0 m^{-3d/2}).
```
The sum of powers is at most $`(1-2\theta)^{1-d}<1`$. Adding the possible
first-round failures, averaging by (1) and restoring defective rounds gives
```math
 \mathbb E D^2\le
 4A_0\cdot10^{-6}\Phi+
 A_0 m^{-d}\bigl((1-2\theta)^{1-d}+o(1)\bigr).
```
This proves the second bound in (2).

Finally in the absence of first-round failure, $`D>0`$ requires
$`\sum_i a_iD_i>(c_2/2)m^{-e}`$ by the same budget slack. The second moment
estimate for this sum, (1) and Markov's inequality bound this event by
$`O(m^{2e}(\Phi+m^{-d}))`$. First-round failures and defective rounds contribute
$`O(\Phi+m^{-2d})`$. If $`\Phi\le m^{-d}`$ these bounds sum to at most $`m^{-d/2}`$
for sufficiently large $`m`$, proving (3). This completes the induction.

At the root (2) gives success probability $`1-o(1)`$ and the budget is at most
$`LCn`$. The constants are absolute but very large. For bounded smaller original
sizes one may use a table at the root directly, with no asymptotic effect. Each
internal round tests feasibility of at least one cut, so the number of calls and
attempts is polynomial. All threshold computations involve fixed rational powers
and can be made exactly by integer arithmetic. For example a test of $`S'`$
compares a rational sample average to a rational number plus one fixed-degree
radical, which can be done by clearing the radical after a sign check. Uniform
permutations and subsets can be sampled by drawing bounded integers. To make the
bit-time bound deterministic, abort if any draw needs more than
$`100\lceil\log_2(2n)\rceil`$ attempts using rejection from the least number of
fair bits covering its range. Each rejection attempt succeeds with probability
at least $`1/2`$. There are at most $`O(n^2)`$ integer draws, since each sampled
state or cut pair entails a query and uses $`O(n)`$ integers. The additional
failure probability is $`o(1)`$.

## A sharp leading term for smaller girth deficits

Suppose the two complementary blocks are given with an integer bound
$`d(M)+d(M^*)\le k`$, where $`k=o(\sqrt n)`$. There is a polynomial-time randomized
algorithm with success probability $`1-o(1)`$ and a deterministic cap of $`2n+o(n)`$
independence queries.

Choose independent uniform orders and test both blocks at all $`n-1`$ interior
levels. Let $`Q_j`$ be the maximum of $`n-r_M(C)`$ over the two current blocks $`C`$
at level $`j`$. Up to halfway, conditional on the orders so far,
```math
 Q_{j+1}=(Q_j-1)_+
 \quad\text{except with probability at most }\rho=4k/n .
```
Indeed a deficient block contains a circuit of size at least $`n+1-d(M)`$, so at
most $`d(M)`$ removals can drop its rank. After any removal from either block, its
$`n-1`$ remaining elements span a proper flat contained in a hyperplane of size at
most $`n-1+d(M^*)`$. Thus at most $`d(M^*)`$ additions fail to increase the rank.
Each move uses uniform labels among at least $`n/2`$ possibilities and the two
orders are independent. A union bound proves the assertion.

Always $`Q_{j+1}\le Q_j+1`$. Thus for $`\rho\le1/6`$,
```math
 \mathbb E(2^{Q_{j+1}}-1\mid Q_j)
 \le \tfrac34(2^{Q_j}-1)+\rho .
```
For $`Q_j\ge1`$ use $`(1+3\rho)2^{Q_j-1}-1`$, and for $`Q_j=0`$ use $`\rho`$. Starting
from $`Q_0=0`$ gives $`\Pr(Q_j>0)\le4\rho`$. Reading the random orders backwards
covers the remaining levels. Hence the expected number of infeasible levels is
$`O(k)`$.

Cover each infeasible level strictly inside an interval of
$`h=4k+\lceil\log_2(2n)\rceil`$ consecutive steps, merging intersecting intervals.
For large $`n`$ this is possible, and the resulting endpoints are feasible. The
expected total length is $`O(kh)`$. A merged interval of length $`m`$ asks for a
monotone common-basis path in two rank-$`m`$ minors of $`M,M^*`$. In each contract
the $`n-m`$ labels fixed in the first block and delete those fixed in the second.
Each minor and its dual have girth deficits at most the corresponding original
deficits, since any circuit after contraction lifts to a dependent set by
adjoining the contracted labels. Thus the sum of the two maxima in the theorem
is at most $`k\le m/4`$.

Apply the linear-query construction for two matroids on each interval
independently, repeating on failure. Begin each trial by rechecking one endpoint
so the query budget also limits the number of trials. Its hypotheses hold and
its success probability is uniformly at least $`1/2`$ for large $`n`$, since
$`m\ge h\to\infty`$. Each minor query uses one original query, by testing the
corresponding full block or its complement at size $`n`$. Thus the uncapped
expected extra cost is $`O(kh)=o(n)`$. Aborting after
$`\lceil\sqrt{n(k+1)h}\rceil=o(n)`$ extra queries adds failure probability $`o(1)`$
by Markov's inequality. This gives the required cap. The construction tests
feasibility only on full candidate blocks, so dual queries require no separate
dual oracle.

## A matching lower bound on the order of growth

For the complementary prefix problem in the independence oracle model, any
randomized algorithm that succeeds with probability $`1-o(1)`$ uniformly over
sparse paving instances must use at least $`(2-o(1))n`$ queries in expectation
even on the rank-$`n`$ uniform matroid on $`A\sqcup B`$. Thus the linear order of
the query bound is optimal. We assume the algorithm must output one chain and
receives only the labeled blocks and independence oracle access. The same fixed
upper bound $`k=2`$ may be supplied for all these instances. An oracle query in
the dual costs one query as well. The same argument below applies if those dual
queries are allowed.

Fix an integer $`R>2`$. Assign the $`2n`$ labels distinct elements of
$`\mathbb Z/(Rn)\mathbb Z`$ by a uniformly random injection, and independently
choose a uniform residue $`c`$. Remove from the uniform bases all $`n`$-sets other
than $`A,B`$ whose labels sum to $`c`$.

No two removed sets differ by a single exchange. Consequently the remaining sets
satisfy basis exchange. For a fixed removal from one basis towards another, at
most one proposed addition is forbidden, and if there is only one proposed
addition it gives the other basis. Every $`(n-1)`$-set still extends to a basis,
since at most one of its extensions was removed. The same applies to the dual by
complementation. Thus the resulting matroid is sparse paving, with both girth
deficits at most one. Its independence answers differ from the uniform ones only
at removed $`n`$-sets, and the analogous dual answers differ only at their
complements.

Each fixed $`n`$-set other than $`A,B`$ is removed with probability $`1/(Rn)`$. Two
distinct such sets are both removed with probability at most
```math
 \frac1{Rn(Rn-2n+1)} .
```
Indeed expose all labels except one in the symmetric difference. At most one
value of that label can make the sums equal, among at least $`Rn-2n+1`$ possible
values. The independent choice of $`c`$ gives the remaining factor.

Fix the algorithm's coins and run it against the uniform oracle. If it outputs a
valid chain there, that chain has $`N=2(n-1)`$ distinct interior blocks including
the complements. The first blocks are distinct by their numbers of exchanged
labels, and likewise for the second blocks. A first block at level $`i`$
intersects the second block at level $`j`$ in $`|i-j|<n`$ elements by nesting. Thus
by the first two inclusion-exclusion terms, the probability at least one
required block is removed is at least
```math
 \frac{1}{Rn}\left(N-\frac{\binom N2}{Rn-2n+1}\right).
```
If the uniform output was invalid, it is invalid for every instance in this
distribution and the same lower bound applies. The transcript can change only if
one of its queries has a changed answer. With $`q`$ queries in this uniform run
the probability of such a change is at most $`q/(Rn)`$ by the union bound, even
for adaptive queries.

Writing $`\eta_n`$ for the worst-case failure probability, average over the
algorithm's coins and the random instances. The preceding two bounds imply
```math
 \mathbb E_{\rm uniform}q
 \ge N-\frac{\binom N2}{Rn-2n+1}-Rn\eta_n .
```
For every fixed $`R`$ the limit inferior after division by $`n`$ is therefore at
least $`2-2/(R-2)`$. Letting $`R`$ tend to infinity proves the claim.
