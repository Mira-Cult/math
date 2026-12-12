# Shorter thresholds for general exchange families

Use the [prefix framework](long-prefixes.md#framework) on the disjoint
occurrence bases of a finite matroid. This argument combines the
[pending-row construction](pending.md) with the
[overlap argument](bounded-overlap.md). Neither the matroid nor its
dual needs a bound on the number of points on a line.

**Theorem.** Fix $`2\le k\le n`$ and define
```math
 b=2^{60}k^{16},\quad D=\lceil\log_2 b\rceil,\quad
 a=\frac{\lfloor\log_2 D\rfloor}{10^7D},\qquad
 R=b^{9000},\quad \tau=b^{-50000}.
```
Suppose $`|X|=t-1`$, $`|Y|=t`$, $`1\le t\le k`$, and every state $`(X+x,Y)`$
for $`x\in S`$ is reachable, where $`S`$ consists of permitted rows
outside $`X`$. If
```math
 |S|\ge E_*=\left\lceil R(2/\tau)^2 k^{1/a}\right\rceil
 =\exp\!\left(O\!\left(\frac{\log^2 k}{\log\log k}\right)\right),
```
some such state admits $`k-t`$ further steps using only rows of $`S`$.
Given the initial paths, an independence oracle suffices to construct
the path in expected polynomial time, verifying it before return.

We begin by retaining exactly $`E_*`$ rows. Write $`d=\lceil\log_2 k\rceil`$.
In particular $`D\ge76`$, $`D\le76d`$ and
```math
 \log_2 E_*\le 10^7(d+1)D,\qquad
 \lceil\log_2(2E_*)\rceil\le b/(2^{20}k^2).
```

## Calls and charges

We use [pending rows](pending.md#pending-rows), writing $`U`$ for the
union of the $`p`$ pending sets and $`T`$ for a uniform independent choice
of one row from each. Thus for each $`x\in S`$ there is a proposed path
to $`(X+T+x,Y)`$ with $`t=|Y|=|X|+p+1`$. All earlier moves are fixed
except for the indicated row choices. In particular the proposals
exist before verifying all the tests.

There is a change in the charge convention. Group successive steps
after the given family into segments. For each test, charge one for
each failed state after a step of the segment if the test passed at
the start of that segment. If the test failed at the start, its charge
in that segment is zero. A path with zero charge is feasible. Each
charge is still a sum of at most $`2k`$ indicators, each concerning
two basis tests. For each $`x\in S`$ the expected charge over $`T`$ of
the proposed path so far is bounded by $`e`$. Initially $`p=e=0`$.

Use the [two projections](pending.md#the-two-projections) $`N_P,N_Q`$
and their row matroids $`L_P,L_Q`$, with
```math
 r_P=r_{L_P}(S),\qquad r_Q=r_{L_Q}(S),\qquad r=r_P+r_Q .
```
Write $`V=B-Y`$ for the unused columns. Each $`L_P,L_Q`$ has rank $`p+1`$
on $`S+U`$, and $`T+x`$ must be a basis of each for the current state
to pass. We use the projections only for $`e<1`$, so some choice
is feasible and the rank and projection statements there apply.

Put
```math
 v_r(s)=\left(\frac{s}{R(2/\tau)^r}\right)^a,\qquad
 \sigma=b^{-1},\qquad W(h)=100k\sigma h^2 .
```
A call asks for $`h`$ further steps, with
```math
 t+h\le k,\qquad h\le v_r(|S|),\qquad e+W(h)\le1/4.
 \tag{1}
```
The call either obtains an actual path of length $`k`$ from the original
family or makes fixed choices of $`x\in S`$ and $`h`$ further steps,
using only rows in $`S`$, with **additional** expected charge at most
$`W(h)`$. In this second outcome all choices are independent of $`T`$.
At the root $`r=2`$ and $`h=k-t`$. Without pending rows an expected charge
less than one is zero, so this suffices for the theorem.

We use induction on $`h`$. For $`h=0`$ choose any $`x`$. Otherwise restrict
to a proper flat of $`L_P|S`$ or $`L_Q|S`$ of size at least $`\tau |S|/2`$
whenever a proper flat of either contains more than $`\tau |S|`$ rows.
Every such restriction lowers $`r`$ and preserves (1). Afterwards
write $`s=|S|`$, with $`r_P,r_Q,r`$ referring to the restricted ranks.
In particular $`s\ge R(2/\tau)^r`$.

## Columns and large classes

For a set $`C\subseteq V`$ write
```math
 L^+_P(C)=(N_P|(S+U+C))^*
```
and similarly for $`Q`$. This row matroid has rank $`p+1+|C|`$ and
contracts $`C`$ to give $`L_P`$. The set $`C`$ is independent since $`S+U`$
spans in $`N_P`$. When a segment appends the columns $`C`$ and removes
the row set $`Z`$ of size $`1+|C|`$ including the starting row, the
first test asks whether $`T+Z`$ is a basis in $`L^+_P(C)`$.

Set
```math
 \delta=D^{-2},\qquad \epsilon=b^{-5000},\qquad
 \eta=b^{-10000},\qquad \alpha=b^{-2000},\qquad
 \theta=4(k+2)\epsilon .
```
For each column $`c`$ use the heavy sets in the first test, namely
intersections of $`S`$ with flats of $`L^+_P(\{c\})`$ missing $`c`$ with
at least $`\eta s`$ rows. Use the same definition in the second test.
As in the [splitting argument](pending.md#splitting-despite-pending-choices),
every heavy set spans the old row restriction in that test and has
rank $`r_P`$ or $`r_Q`$ respectively in the new one. If $`c`$ is outside
the closure of $`S`$ then $`S`$ itself is the only heavy set. Otherwise
the heavy sets are hyperplanes on $`S`$. In each test their pairwise
intersections have size at most $`\tau s`$ and there are at most
$`\lceil2/\eta\rceil`$ of them.

Let $`F_c`$ be the complement in $`S`$ of a largest first heavy set, using
$`F_c=S`$ when none exists. Define $`G_c`$ similarly in the second test.
The dual closure rule gives
```math
 c\in\operatorname{cl}_{N_P}(U+F_c),\qquad
 c\in\operatorname{cl}_{N_Q}(U+G_c).                           \tag{2}
```
When $`F_c\ne S`$ and $`x\in F_c`$, the point $`x`$ lies outside the
closure of $`S-F_c`$ in $`L^+_P(\{c\})`$. The analogous rule applies
in the second test.

## One large support

Suppose some $`c`$ has both supports of size at least $`\epsilon s`$
and one of size at least $`\delta s`$. We find disjoint sets $`I,J`$,
with no heavy set of either test meeting both, of sizes at least
```math
 |I|\ge \epsilon\delta^2s/1024,\qquad |J|\ge\delta^2s/1024.     \tag{3}
```
First discard the pairwise intersections within each test, fewer
than $`\epsilon s/10`$ rows altogether since
$`2\binom{\lceil2/\eta\rceil}{2}\tau<\epsilon/10`$. The heavy sets
now give a partition in each test, using singleton classes on the
remaining uncovered rows. Of the $`s'`$ surviving rows let $`f,g`$ be
the fractions outside the largest first and second classes. Name
the tests so $`f\ge g`$ for this argument. Then
$`f\ge9\delta/10`$, $`g\ge\epsilon/2`$ and $`s'\ge 9s/10`$.

If $`g<f/2`$, take as candidates for $`I`$ all rows outside the largest
second class and for $`J`$ all rows inside it. Each candidate for $`I`$
has at least $`(f-g)s'`$ candidates for $`J`$ in different first classes.
Assign each first class independently to one of the two groups with
equal probabilities, retaining only candidates assigned to their
own group. For some assignment
```math
 |I||J|\ge g(f-g)(s')^2/4 .
```
Using $`|I|\le gs'`$ and $`|J|\le s'`$ gives (3).

Otherwise $`g\ge9\delta/20`$. By the
[ordered pair count](bounded-overlap.md#a-column-with-one-large-support)
with $`9\delta/10`$ in place of $`\delta`$, at least
$`(9\delta/10)^2(s')^2/16`$ ordered pairs differ in both tests.
Assign the classes of each partition independently to the two groups
with equal probabilities, keeping each row whose two assignments
agree in its assigned group. The expected product of the sizes is
at least $`(9\delta/10)^2(s')^2/256\ge\delta^2s^2/1024`$, proving (3).

Use a one-step segment, starting at $`x\in I`$ and appending $`y\in J`$
with $`c`$. For every fixed $`T,x`$ and uniform $`y`$, the expected
additional charge is at most $`2\eta s/|J|\le\sigma`$. Indeed when
$`T+x`$ is a basis in $`L_P`$, its span in $`L^+_P(\{c\})`$ misses $`c`$.
If its intersection with $`S`$ is heavy then it misses $`J`$, and
otherwise it contains fewer than $`\eta s`$ rows. Repeat for $`Q`$.

This segment has two groups $`I,J`$ to process in that order after
the segment, by the recursion below. For all other cases assume
that whenever both supports have size at least $`\epsilon s`$, both
have size less than $`\delta s`$.

## A test for paths and cycles with pending choices

We give the rank argument used to bound the charge for longer
segments. Use the first test, omitting its subscript in this paragraph.
Let $`C`$ be a list of $`j-1`$ distinct columns and let $`A_1,\ldots,A_j`$
be disjoint sets of size at least $`b^{-6000}s`$ each. Suppose the
columns can be ordered as $`c_1,\ldots,c_{j-1}`$ with
```math
 A_i\subseteq F_{c_i},\qquad
 A_\ell\subseteq S-F_{c_i}\quad (\ell>i).                   \tag{4}
```
The group order in this test can be chosen separately from the
order in which the path is constructed.

First, any set $`Z\subseteq S`$ lying in all of the chosen dominant
classes $`S-F_c`$, $`c\in C`$, has the same rank in $`L^+(C)`$ as in $`L`$.
Indeed in $`L^+(C)/(C-c)=L^+(\{c\})`$ the span of $`Z`$ misses $`c`$.
Thus $`c`$ lies outside the span of $`Z+(C-c)`$ in $`L^+(C)`$ for every $`c`$,
so contracting $`C`$ does not change the rank of $`Z`$.

Apply this to $`A_j`$. In $`L^+(C)`$ its rank is $`r_P`$ and every subset
of size greater than $`\tau s`$ spans it, by the flat bound in $`L|S`$.
Take any $`x_i\in A_i`$ for $`i<j`$. Together with $`A_j`$ these points
have rank $`r_P+j-1`$. In fact, adjoining the $`x_i`$ in decreasing
order increases rank each time since $`x_i`$ is outside the closure
of the later groups even in $`L^+(\{c_i\})`$, a contraction.
This also gives $`r_{L^+(C)}(S)=r_P+j-1`$ by the rank bound for
contracting $`C`$.

Fix any $`T`$ for which $`T+x`$ is a basis of $`L`$ for some $`x\in S`$.
Then $`S+T`$ spans $`L^+(C)`$ since $`C`$ is spanned by $`S`$ there and
$`S+T`$ spans $`L`$. It follows that
```math
 T+\{x_i:i<j\}+A_j
 \quad\text{spans }L^+(C).                                  \tag{5}
```
For independent uniform representatives $`x_i\in A_i`$, the probability
that $`T+x_1+\cdots+x_j`$ fails to be a basis of $`L^+(C)`$ is at most
$`j\tau b^{6000}`$. To see this, the same hypotheses (4) hold for
each initial part of the list with the corresponding initial part of
the columns. Start with the test on $`x_1`$ in $`L`$. At length $`\ell`$
the preceding $`\ell-1`$ representatives together with $`T`$ are independent
in the new matroid if the preceding test succeeded, since that test
used a contraction of the new one. By (5) their span can contain at
most $`\tau s`$ members of $`A_\ell`$. The conditional failure probability
is therefore at most $`\tau b^{6000}`$ at each step, including the first.

The same result holds for $`Q`$ with $`G`$ instead of $`F`$ and possibly a
different order of the groups and columns. For every actual prefix of
a segment we use the two estimates separately. If a fixed $`T`$ admits
no old basis $`T+x`$ in a particular test, that test contributes zero
charge by definition. Thus whenever (4) holds in appropriate orders
for each test at each prefix, the expected segment charge for uniform
independent representatives is at most
$`2k(k+1)\tau b^{6000}\le\sigma`$.

## Finding the segments

Use the directed graph of the [overlap argument](bounded-overlap.md#a-directed-cycle)
on $`V`$, putting a weak arc $`c\to e`$ when $`|G_c\cap F_e|\ge\epsilon s`$
and a strong arc when $`|G_c\cap F_e|\ge\theta s`$.

If there is a weak cycle on at most $`k+2`$ columns, use the same
shortening and certification argument there. On the surviving cycle
of length $`q`$ with columns $`c_1,\ldots,c_q`$ in cyclic order there are
disjoint sets $`A_1,\ldots,A_q`$, each of size at least
$`\epsilon s/(k+2)^2`$, such that $`A_i`$ meets exactly the supports
$`F_{c_i}`$ and $`G_{c_{i-1}}`$ of the cycle and is contained in them.
We use the certifying rows directly, without dividing them by
partition classes. Each surviving column has both supports smaller
than $`\delta s`$, since it originally had an incoming and an outgoing
weak arc.

Start with $`x_1\in A_1`$ and append $`x_{i+1}\in A_{i+1}`$ with $`c_i`$
for $`1\le i<q`$. Each prefix has (4) in the displayed order in the
first test and in reverse order in the second test. There are two
cases.

* For $`q<D`$ let $`A_0`$ be the rows outside the supports of all
  surviving columns. Then $`|A_0|\ge(1-2q\delta)s\ge s/2`$.
  Append $`x_0\in A_0`$ with $`c_q`$. The full list verifies (4) in the
  first test as written with $`A_0`$ last. For the second use
  $`A_1,\ldots,A_q,A_0`$ with the columns $`c_q,c_1,\ldots,c_{q-1}`$.
  The two groups to process after this segment are $`A_1,A_0`$.
* For $`q\ge D`$ use just the $`q-1`$ steps. Take
  $`m=2\lceil D^{1/8}\rceil\le q-2`$ of the internal groups
  $`A_2,\ldots,A_{q-1}`$ to process after this segment, in their
  order along the path.

When the segment provides at least $`h`$ steps, truncate after $`h`$ and
no groups need to be processed. This convention applies to every
segment, including the one-step case.

Suppose instead there is no such short weak cycle. If a strong path
on $`k+2`$ columns exists, use the [long path argument](bounded-overlap.md#a-long-path-or-a-sparse-restriction).
With its notation let $`A_i`$ be the entire set of choices for $`x_i`$,
of size at least $`(\theta-(k+2)\epsilon)s`$. These sets are disjoint
and (4) holds at each prefix in the forward order in the first test
and the reverse order in the second. Use the first $`h`$ steps.

Otherwise the same [level and covering construction](bounded-overlap.md#a-long-path-or-a-sparse-restriction)
gives a set $`S'\subseteq S`$ of size at least $`s/(k+2)`$ meeting one of
$`F_c,G_c`$ in at most $`\alpha s`$ rows for each $`c`$. It uses only the
support sets, $`\theta/\alpha\le\alpha`$ and the absence of long paths
or short cycles. Restrict the current pool to $`S'`$. In one test for
each column, by (2) the column is spanned by $`U`$ together with an
exception set of size at most $`\alpha s\le b^{-1600}|S'|`$.
Every proper flat of either restricted row matroid has size at most
$`\tau s\le b^{-1600}|S'|`$ as well. Since $`|S'|\ge b^{3200}`$ this
is the [small-support case](cleanup.md), subject to the parameter
details below. It gives a full path of length $`k`$.

## Processing the groups

A segment uses $`\ell\ge1`$ columns and $`\ell+1`$ representatives
including its starting row. We now fix every representative except
those in the groups to be processed. This includes the starting row
if its group is not to be processed. For the moment assume all
estimates of expected charges have absolute error at most
$`\sigma^2`$. Fix one representative at a time minimizing the estimated
conditional expectation of the segment charge. Each choice increases
the true conditional expectation by at most $`2\sigma^2`$. Starting
at most at $`\sigma`$, we finish with at most $`2\sigma`$ in expectation
over $`T`$ and the remaining representatives. When $`\ell=h`$ all the
choices are now fixed and this completes the call.

Otherwise write $`B_1,\ldots,B_m`$ for the groups still to be processed,
in the order specified above. They are either two groups, the second
of size at least $`\delta^2s/1024`$, or $`m=2\lceil D^{1/8}\rceil`$
internal groups of a path. Each has size at least
$`\epsilon\delta^2s/1024`$ or $`\epsilon s/(k+2)^2`$.
Put $`\rho=1+1/(10m)`$. Just before processing $`B_i`$ we retain
$`\lceil |B_i|/(10m+1)\rceil`$ of its rows, as specified below. All
subsequent groups are new pending sets, separate from the original
pending sets in $`U`$. After processing a group, all the rows chosen
in it are fixed. Thus the pool of a child call has size at least
$`b^{-6000}s`$, and the second group when $`m=2`$ retains at least
$`\delta^2s/2^{16}`$ rows.

### Ranks in the child calls

Write $`r'_P,r'_Q`$ for the child ranks. For $`m=2`$, the first call
has one additional pending set, and the second has no additional
pending set. By the [nullity bound](pending.md#the-two-projections),
$`r'\le r+2`$ in the first call and $`r'\le r`$ in the second.

For internal groups of a longer path, $`r'\le r+2`$ at every child.
Here is why even a large number of new pending groups is allowed.
Let $`C`$ consist of all $`\ell`$ columns of the segment. In the first
test the rank in $`L^+_P(C)`$ of any union of $`u`$ groups of the path
is at most $`r_P+u`$. Indeed at most $`u`$ markers have a first support
meeting those groups. Contract those markers, which costs at most
$`u`$ in the rank bound. The groups lie in the chosen dominant classes
of all remaining markers, so contracting the remaining markers leaves
their rank unchanged, as in the argument preceding (5). The second
test has the same bound using $`r_Q`$.

At the start of a child call let $`g`$ be the number of representatives
of the path already fixed, including representatives fixed before any
child call. Write $`C'`$ for the columns used in all preceding internal
extensions and $`Z`$ for all rows fixed since the start of the segment.
Then $`|Z|=g+|C'|`$. In the initial projection the child's row matroid
in the first test is a restriction of $`L^+_P(C+C')/Z`$ by duality.
Here $`Z`$ is independent since some tuple gives a successful path
to the child. This will follow from the charge bound below before
invoking the child. The new pool together with $`Z`$ lies within
$`g+1`$ groups of the path, because the internal extensions use only
rows from the corresponding groups. Thus
```math
 r'_P\le r_P+(g+1)+|C'|-|Z|=r_P+1,
```
where adding the columns $`C'`$ before taking the dual increases the
rank of any row set by at most $`|C'|`$. The second test is the same.

### Allocation of moves

A retained pool of size $`s'\ge b^{-6000}s`$ with $`r'\le r+2`$ gives
```math
 v_{r'}(s')\ge D^{-1/16} v_r(s).
```
Indeed the loss inside the power is at most $`b^{106002}`$, and
$`106002a\log_2 b\le(\log_2 D)/16`$. When $`m=2`$ the second pool gives
at least $`(1-D^{-1/16})v_r(s)`$ since $`r'\le r`$ and
```math
 1-(\delta^2/2^{16})^a
 \le a\ln(2^{16}D^4)
 \le D^{-1/16}.
```
Here one may use $`\log_2 D\le2D^{1/3}`$.

Choose integers $`h_i\ge0`$ with $`\sum_i h_i=h-\ell`$ as follows.
When $`m=2`$ take
```math
 h_1=\min\{\lfloor(h-\ell)/2\rfloor,\ \lfloor hD^{-1/16}\rfloor\},
 \qquad h_2=h-\ell-h_1 .
```
These fit the two bounds because $`\ell\ge1`$ and the second capacity
is also at least $`h/2`$, using $`(\delta^2/2^{16})^a\ge1/2`$.
In particular $`h_1\le h_2`$. In the longer path case distribute
$`h-\ell`$ as evenly as possible. Here $`\ell\ge m`$ and each request
is at most $`h/m\le h D^{-1/16}`$. These bounds ensure the size
condition in (1) whenever the child has the stated charge bound.

### Incremental charge

Before child $`i`$, estimate for each choice of its representative in
$`B_i`$ the expected charge **added since the start of the segment**.
Average over $`T`$ and the still later groups. Retain the required
number of rows of smallest estimates. If the true average over $`B_i`$
is at most $`A`$, a fraction at least $`1/(10m+1)`$ of its rows have
true expectation at most $`\rho A`$, by nonnegativity. Thus every
retained row has true expectation at most $`\rho A+2\sigma^2`$.

Starting with $`A_0=2\sigma`$ put
```math
 B_i^*=\rho A_{i-1}+2\sigma^2,\qquad A_i=B_i^*+W(h_i).
```
For each retained row the total expected charge so far is at most
$`e+B_i^*`$. Indeed the earlier charge, before this segment, only
depends on the original $`T`$ and the starting row. That row is either
the current representative in the first call or already fixed.
In the absence of a full path output, the induction hypothesis for
child $`i`$ gives an additional expected charge at most $`W(h_i)`$ and
fixes the chosen row and internal steps. Thus $`A_i`$ bounds the
average additional charge, as required for the next group.

To justify all these invocations it remains to check $`A_m\le W(h)`$,
because the $`A_i`$ are nondecreasing. We have
```math
 A_m\le 10k\sigma+\sum_i\rho^{m-i}W(h_i),
 \qquad \rho^m\le \exp(1/10)<6/5.
```
For two groups, $`\rho h_1^2+h_2^2\le(h_1+h_2)^2\le(h-1)^2`$.
For a longer path, $`m\ge4`$ and $`h_i\le h/m`$, so
$`\sum_i\rho^{m-i}h_i^2\le(6/5)h^2/m\le(h^2-1)`$, as $`h>\ell\ge m`$.
The definition of $`W`$ gives the assertion. In particular, before
each child the expected total charge for every retained row is
less than one. This justifies the feasibility used in the rank
calculation and proves (1) for the child.

## Small supports and implementation

We detail how the [small-support construction](cleanup.md) applies
in the case of the set $`S'`$ above. The projected rank inequality
there is unchanged, as is the nullity formula
$`r_P=p+1-(|U|-r_{N_P}(U))`$. The new bounds are $`p\le k`$ instead of
$`p\le d`$, pool size at most $`E_*`$ instead of $`E`$, and the ranks of
the two row restrictions on $`S'`$ have sum at most $`r`$.

Fix a pending tuple by the same conditional expectations, allowing
error at most $`\sigma^2`$ per estimate. This leaves average charge
at most $`1/4+2k\sigma^2<1/2`$. In each test $`U-T`$ is independent,
being part of a basis for some successful row. The rank of $`T`$
in $`N_P/(U-T)`$ on this pool is thus
```math
 r_{N_P}(U)-(|U|-p)=r_{L_P}(S')-1
```
where the projections in this formula are taken after restriction
to $`S'`$. Similarly in the second test. These ranks can only decrease
when further rows are contracted. Hence at most $`r`$ changes in the
[rank reduction](cleanup.md#reducing-the-ranks-of-the-pending-tuple)
are possible. The size bound $`8^{-r}\ge b^{-80}`$ used there follows
from $`s\ge R(2/\tau)^r`$ and $`s\le E_*`$. More explicitly,
```math
 r\le 2+\frac{1+(\log_2 k)/a}{\log_2(2/\tau)}
 \le 3+\frac{204\log_2 k}{\lfloor\log_2 D\rfloor},
```
so $`3r\le80\log_2 b`$. For the fixed numerical bounds on the final
rank comparison in that proof one may use $`p\le k`$ and count at most
$`2k`$ changes, as the sum of ranks of $`T`$ is also at most $`2p`$.
For example the last lower bound on $`|R'|`$ there becomes
$`b^2-6kb`$ and the upper bound at most $`8k+1`$.

In the density estimates and enumerations of that construction
replace the flat rank bound $`d+1`$ by $`r`$ and the history length
bound $`2d`$ by $`r`$. There are at most $`(2E_*)^{10r+8}`$ sets in the
estimates. The same probability bounds apply since
$`b\ge 2^{20}k^2\log_2(2E_*)`$ and $`r\le 2(p+1)\le 2(k+1)`$.
All preliminary column selections, sample sizes, allowed errors
and other numerical tests are unchanged. The count for running
time is a polynomial in $`n`$ times $`b^{O(r+1)}`$, polynomial in $`n`$
since $`n\ge s\ge R(2/\tau)^r`$. This proves the needed full-path
alternative in the small-support case.

For all other flat computations one may likewise use the
[deterministic list construction](pending.md#deterministic-operations-in-the-recursion)
with list depth $`1+\lceil\log_2(2E_*)\rceil`$ and the current ranks on
$`S`$, at most $`r+1`$ even with one column added. The list lengths for
errors $`\tau/4`$ and $`\eta/8`$ are $`b^{O(1)}`$. Its closure enumeration
detects the required restrictions and all heavy sets as before.
At a call before restriction the size hypothesis in (1) already
gives the same polynomial time bound with the incoming ranks. The
assignments of the classes for (3) may be chosen by conditional
expectations on the count of separated ordered pairs. The overlap
graphs and cycle shortenings are polynomial constructions. The
integer comparisons in allocating the requests can use sixteenth
powers and the one for $`E_*`$ can use the numerator and denominator
of $`a`$. They have polynomial bit length.

For completeness, all estimates of expected charges can be made
deterministically by enumerating tuples, giving a finite construction.
For expected polynomial time use independent sampling for these
estimates. A single sample chooses the remaining representatives
independently, checks the proposed states by independence queries
and counts the indicated charge, a number between zero and $`2k`$.
There are at most a fixed polynomial $`P(n)`$ estimates in a run.
Indeed the positive child requests sum to at most one less than
the parent request, and each call uses polynomially many representative
choices and tests. Impose the stated size and operation bounds in every
run and abandon the run if any required construction fails. One may
take $`P(n)=100(n+1)^6`$, since there are at most $`k`$ positive calls,
and each has at most $`k+1`$ representatives to fix or restrict or
at most $`k`$ pending coordinates in the small-support case, each
with at most $`n`$ alternatives.

Use $`\lceil 32k^2P(n)/\sigma^4\rceil`$ independent samples per estimate.
By the variance bound and Chebyshev's inequality, even conditional on
all preceding choices the probability of error exceeding $`\sigma^2`$
is at most $`1/(8P(n))`$. With probability at least $`7/8`$ all estimates
meet the assumed error bounds, so the construction succeeds. Verify
the output directly and retry independently if necessary. This gives
the claimed expected polynomial time.
