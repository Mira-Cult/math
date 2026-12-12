# Exchange families with unrestricted lines

Use the [prefix framework](long-prefixes.md#framework). Write $`P=M`$,
$`Q=M^*`$ on the union of the two disjoint occurrence bases $`A,B`$, each
of size $`n`$. Rows must come from the given permitted pool in $`A`$.
All matroids are finite. Fix $`2\le k\le n`$ and set
```math
 d=\lceil\log_2 k\rceil,\quad b=2^{60}k^{16},
 \quad \lambda=b^{-1600},\quad R=b^{3200},
```
```math
 \tau=(\lambda/(100k))^{20},\quad
 \eta=\lambda/(10^6 k^2),\quad
 L=\frac{100(k+1)}{\lambda},
 \qquad E=R L^d (2/\tau)^{2+2d}.
```

**Exchange family theorem.** Let $`|X|=t-1`$, $`|Y|=t`$, $`1\le t\le k`$,
and suppose $`(X+x,Y)`$ is reachable for every $`x`$ in a set $`S`$ of
permitted rows outside $`X`$. If $`|S|\ge E`$, some such state admits
$`k-t`$ further steps using only rows of $`S`$. Given the paths to the
initial states the construction is deterministic and polynomial time
with an independence oracle.

We start by retaining exactly $`E`$ rows of the given family. This is
an integer, and the invocation needs $`n\ge E`$. Throughout the proof
every variable row group has size at most $`E`$. The bounds
$`L\le b^{1601}`$ and $`2/\tau\le b^{32100}`$ give
```math
 \log_2 E\le 300000(d+1)\log_2 b,\qquad
 \lceil\log_2(2E)\rceil\le b/(2^{20} k^2).
```
For the second inequality use $`d\le k`$ and $`\log_2 b\le76d`$.

## Pending rows

To construct a sequence, sometimes we choose a set of possible rows for
a step and settle which one to use later. Let $`U_1,\ldots,U_p`$ be the
sets of alternatives for the pending rows, $`U`$ their union, and $`T`$
a tuple viewed as a set, choosing one element of each $`U_i`$ independently
and uniformly. These sets, the current row pool $`S`$ and the fixed row set
$`X`$ are pairwise disjoint and consist of permitted rows. The columns
$`Y\subseteq B`$ are fixed and
```math
 t=|Y|=|X|+p+1 .
```
For each $`x\in S`$ and $`T`$, there is a proposed sequence to
$`(X+T+x,Y)`$. All steps from the initial family to this state are fixed
except for the row choices indicated by the pending sets and $`x`$.
They need not be feasible for every choice.

For each step after the given family and each test $`P,Q`$, charge one
failure if the test was true just before the step and false just after
it. If the total charge is zero then the proposed path is feasible.
We keep an upper bound $`e`$ on the expected charge over $`T`$, separately
for every $`x\in S`$. Initially $`p=e=0`$.

A call asks for $`h`$ additional steps, with
```math
 t+h\le k,\qquad p+j\le d,\qquad j=\lceil\log_2(h+1)\rceil,
 \qquad |S|\ge R L^j (2/\tau)^{r_P+r_Q+2j}.
\qquad\text{(1)}
```
Here $`r_P,r_Q`$ are the ranks on $`S`$ of the two row matroids defined
below. Initially each is one, so $`|S|\ge E`$ suffices for $`h=k-t`$.
Put $`\zeta=1/(1000k^2)`$, $`\rho=1+1/k`$. The call either obtains a full
path of length $`k`$ from the given family, or fixes a starting row $`x\in S`$
and $`h`$ additional row and column choices, using only rows of $`S`$, with
expected total charge at most
```math
 \rho^h(e+2h\zeta).
\qquad\text{(2)}
```
These choices are independent of $`T`$. We require (2) to be at most
$`1/4`$. This holds initially since $`(1+1/k)^k<3`$ and remains true in
the recursion below. With no pending rows, a charge less than one
is zero. Thus the assertion for a call proves the theorem. The case
$`h=0`$ follows by choosing any row in $`S`$.

## The two projections

In each test contract $`A-(X+S+U)`$ and $`Y`$, and restrict
to $`S+U+V`$, where $`V=B-Y`$. Denote the results by $`N_P,N_Q`$. In
either test the contracted set is independent and $`S+U`$ spans, since
some tuple choice has zero charge. In each test define
```math
 L_P=(N_P|(S+U))^*,\qquad L_{P,c}=(N_P|(S+U+c))^*
 \quad(c\in V),
```
and likewise for $`Q`$. The first matroid has rank $`p+1`$, the second
$`p+2`$, and $`L_{P,c}/c=L_P`$. By complementation, the current state
passes the first test precisely when $`T+x`$ is a basis in $`L_P`$, and
adding row $`y`$ and column $`c`$ passes the new test precisely when $`T+x+y`$
is a basis in $`L_{P,c}`$. In particular the first condition makes
$`T+x+c`$ a basis of the latter.

Define $`r_P=r_{L_P}(S)`$ and $`r_Q=r_{L_Q}(S)`$. By dual rank,
```math
 r_P=p+1-\big(|U|-r_{N_P}(U)\big),
```
and similarly for $`Q`$. This gives a bound on ranks in a recursive call
with parameters denoted by primes. Both calls below keep $`U\subseteq U'`$,
use only labels from $`X+S+U`$ for $`X'+S'+U'`$, and keep $`Y\subseteq Y'`$.
Consequently $`N'_P`$ is obtained from $`N_P`$ by more contractions and
deletions retaining $`U`$. The nullity $`|U|-r_{N_P}(U)`$ cannot decrease
under those operations or upon enlarging $`U`$ to $`U'`$. Hence
```math
 r'_P\le r_P+p'-p,\qquad r'_Q\le r_Q+p'-p.\qquad\text{(3)}
```
In particular a call retaining the same pending groups cannot increase
either rank, even if many more columns have been fixed.

For later use, contract $`U`$ and $`S-Z`$ in each $`N_P,N_Q`$ for
$`Z\subseteq S`$. For any partition of $`V`$ the sum of ranks of the parts,
one in each resulting test, is at least $`|Z|-t-p-1`$. Indeed use
the rank inequality in [the framework](long-prefixes.md#framework)
on $`X+Z`$, assigning $`Y`$ to one side, adding $`Y`$ to both and then
contracting it in both. The loss is at most $`2t`$. If we contract
$`U-T`$ instead of $`U`$, apply the same argument on $`X+T+Z`$ to obtain
$`|Z|-t-1`$.

For $`h>0`$, first shrink $`S`$ so that every proper flat of $`L_P|S`$ and $`L_Q|S`$
has at most $`\tau|S|`$ elements. Whenever this fails we may restrict
to a proper flat with at least $`\tau|S|/2`$ elements. The sum of the
two ranks decreases, so at most $`2(d+1)`$ restrictions are needed.
The two row matroids and their extensions are just restricted as
$`S`$ shrinks, by duality. Each restriction costs at most a factor $`2/\tau`$
in size and reduces the exponent in (1) by at least one, preserving (1).
The charge bound still holds per row. Write $`s=|S|`$, and let $`r_P,r_Q`$
now denote the ranks on this reduced pool.

## Splitting despite pending choices

Suppose some $`c\in V`$ has the following property in **both** tests.
In the first test, for every $`D\subseteq S`$ with $`|D|\le\lambda s`$,
```math
 c\notin \mathrm{cl}_{N_P}(U+D),
```
and similarly in the second. Equivalently $`c`$ lies in the closure of
$`S-D`$ in $`L_{P,c}`$ for every such $`D`$, and likewise in $`L_{Q,c}`$.
This is the complementary closure rule for dual matroids.

Call an intersection of $`S`$ with a flat of $`L_{P,c}`$ missing $`c`$
heavy if it contains at least $`\eta s`$ rows. Such a set $`J`$ spans
$`L_P|S`$ by the flat bound. Since $`c`$ is outside its closure in
$`L_{P,c}`$, its rank there is $`r_{L_P}(S)`$. Thus $`J`$ is a hyperplane
of $`L_{P,c}|S`$, where the rank is $`r_{L_P}(S)+1`$. Distinct heavy
sets intersect in at most $`\tau s`$ rows, since their intersection
cannot span $`L_P|S`$. Each heavy set has fewer than $`(1-\lambda)s`$
rows by the assumption on $`c`$. There are at most $`\lceil2/\eta\rceil`$
heavy sets, as otherwise the union of just that many would have
size at least
```math
 \lceil2/\eta\rceil\eta s-
 \binom{\lceil2/\eta\rceil}{2}\tau s>s .
```
The same conclusions hold for the second test.

Discard pairwise intersections of heavy sets within each test, in total
fewer than $`\lambda s/10`$ rows by the constants above. On the others,
the heavy sets of each test now form disjoint classes, completed to a
partition by giving all remaining rows singleton classes in that test.
We can find disjoint $`I,J`$ of size at least $`\lambda s/16`$ each,
with no class in either partition meeting both.

Indeed group whole first classes into two parts of size at least
$`\lambda s/4`$ each, by accumulating classes until first passing this
threshold. This is possible by the upper bound on class sizes. If some
second class contains at least $`\lambda s/16`$ rows of the first part,
take these and the rows outside this class in the other part. If
there are too few of the latter, use instead the rows of this class
in the other part and the rows outside it in the first. This works
since the class misses at least $`9\lambda s/10`$ rows altogether.
If all second classes meet the first part in fewer than $`\lambda s/16`$
rows, divide the first part into two groups of size at least
$`\lambda s/16`$ each without splitting its second classes. For at least
one group the second classes used miss at least half of the other part.

Fix $`x\in I`$ and any pending choices $`T`$. When $`T+x`$ is a basis in
$`L_P`$, the choices of $`y\in J`$ that fail the new first test are in
the flat spanned by $`T+x`$ in $`L_{P,c}`$. This flat misses $`c`$, so its
intersection with $`S`$ either is heavy and avoids $`J`$ or has fewer than
$`\eta s`$ rows. The same holds in $`Q`$. Hence for each $`x\in I`$ the
expected additional charge of appending $`y,c`$ with $`y`$ uniform in $`J`$
is at most $`32\eta/\lambda\le\zeta`$, even conditional on $`T`$.

Make a call for $`h_1=\lfloor(h-1)/2\rfloor`$ steps, with $`X`$ unchanged,
$`Y+c`$ as columns, $`I`$ as current pool and $`J`$ as an additional pending
group. Its initial charge bound is $`e+\zeta`$. Unless it finishes a full
path, the call fixes $`x`$ and those additional steps and has bound
```math
 e_1=\rho^{h_1}(e+\zeta+2h_1\zeta).
```
For at least a $`1/(k+1)`$ fraction of $`y\in J`$, the expected charge
over the original $`T`$ with this $`y`$ is at most $`\rho e_1`$, by averaging.
Keep $`\lceil |J|/(k+1)\rceil`$ rows with smallest such expectations,
allowing additive estimation error $`\zeta/2`$ for each. Each retained
row has expected charge at most $`\rho e_1+\zeta`$.

Now these retained rows are the current pool, and the pending groups
are the original ones. The fixed rows and columns include all choices
already made, except $`y`$ and the pending rows. Call for
$`h_2=h-1-h_1`$ additional steps with initial bound $`\rho e_1+\zeta`$.
In each call $`j'\le j-1`$ and $`p'\le p+1`$, so $`p'+j'\le d`$.
By (3) we have $`r'_P+r'_Q+2j'\le r_P+r_Q+2j`$. The new pool has size
at least $`\lambda s/(16(k+1))\ge s/L`$, which proves (1) for that call.
The two charge requirements hold since
```math
 \rho^{h_2}(\rho e_1+\zeta+2h_2\zeta)
 \le \rho^h(e+2h\zeta).
```
This proves (2) in the splitting case. In the other case every column
$`c`$ lies in $`\mathrm{cl}_{N_P}(U+D_c)`$ or
$`\mathrm{cl}_{N_Q}(U+D_c)`$ for some $`|D_c|\le\lambda s`$.
The [small-support argument](cleanup.md) finishes a full path in this case.

## Deterministic operations in the recursion

Here are details enabling polynomial time even when $`p`$ is variable.
One may find approximate densities for all flats of a matroid of rank
at most $`r`$ on a list of at most $`E`$ labels, or for differences of flats
from two such matroids, by constructing a single small list sampled with
repetition. Include the empty and full sets as possible ranges as well.
For error $`0<\epsilon<1`$, write $`l=1+\lceil\log_2(2E)\rceil`$ and use
a list of size
```math
 m=\left\lceil(100(r+1)l/\epsilon)^4\right\rceil.
```
Arrange the original labels in a balanced binary tree. At a leaf keep its
label. At each merge take the mixture of the two child lists weighted by
the counts of original leaves below them. Replace this mixture by a uniform
list of $`m`$ samples approximating its masses on all the ranges to error
$`\epsilon/l`$. Errors add along a branch, giving the claim.

For the merge, all relevant intersections with the current support can
be enumerated by closures of lists of at most $`r`$ labels in each matroid.
Each intersection is a flat of the corresponding restriction. There are
at most $`(2m+2)^{2r+4}`$ ranges. Under independent sampling, the probability
of error exceeding $`a=\epsilon/l`$ on one range is at most
$`2\exp(-2ma^2)`$. Indeed for a Bernoulli variable of mean $`u`$ the logarithm
of the moment generating function of its centered version vanishes with
its derivative at zero and has second derivative at most $`1/4`$, the
variance of a Bernoulli variable under exponential tilting. Thus the moment
generating function is bounded by $`\exp(v^2/8)`$ at any real argument $`v`$.
Apply the exponential moment bound at $`v=4a,-4a`$ to the sum.
The expected number of bad ranges is less than one by the choice of $`m`$.
Choose each next label minimizing that conditional expectation, which can
be computed exactly from binomial probabilities for the remaining draws.
All probabilities here have polynomial bit length in $`m`$ and $`n`$.

For the flat restriction step use error $`\tau/4`$ and enumerate the
closures of subsets of size at most $`p+1`$ of the resulting list.
If a proper flat has more than $`\tau s`$ rows, the closure of its
intersection with the list is proper and has at least $`\tau s/2`$
rows by the two error bounds. For each column and test use error
$`\eta/8`$ for flats of $`L_{P,c}|S`$ or $`L_{Q,c}|S`$. This also controls the flats of $`L_P|S`$ or
$`L_Q|S`$ respectively by contraction of $`c`$. Every heavy flat
intersection missing $`c`$ spans $`L_P|S`$ or $`L_Q|S`$ as appropriate,
and the sampled points in it still do, since no proper flat of the
latter can contain so many sampled points. Thus taking closures of
sampled subsets enumerates every heavy intersection exactly. This
works also when $`c`$ lies outside the closure of all of $`S`$, in which
case $`S`$ itself is found. One can therefore detect a class covering
all but $`\lambda s`$ rows or perform the split. In the former case the
complement gives $`D_c`$, which may be reduced to an inclusion-minimal
choice by deletion.

For estimating a charge with a row fixed, use additivity over the
at most $`2k`$ possible failures. Each single event is an old basis test
and a new failed basis test in one matroid. With all but one pending
coordinate fixed it is a difference of two flats or a constant or
one of their complements, on that coordinate's group. Indeed each
basis test with its fixed rows and columns is independence of its
variable rows in a matroid of rank at most $`p`$. For columns $`Y'`$,
take the dual of the restriction to $`A+Y'`$ and contract the rows
already fixed at that step. If those rows are dependent the test is
constantly false, and a coordinate absent at that step does not
affect the test. Approximate each coordinate distribution separately
for the two matroids of this event, using error $`\zeta/(4k(d+1))`$.
Replacing one distribution at a time changes the event probability
by at most that error per coordinate. Evaluate the resulting product
of small lists by enumeration. The sum of errors is at most $`\zeta/2`$.
The same computation also permits fixing a pending tuple of low average
charge by conditional expectations with smaller errors if needed.

Each of these list computations and product enumerations uses at most
a polynomial in $`n`$ times $`m^{O(d+1)}`$ operations for its list size.
The initial size hypothesis gives
$`n\ge E\ge(2/\tau)^{2(d+1)}`$. All list sizes used here are
$`(1/\tau)^{O(1)}`$, so this is polynomial in $`n`$. The recursive calls
split the requested number of steps into two summing to one less.
The number of calls is at most $`2k+1`$.

## Serial prefixes

Thus in the absence of a path of length $`k`$, at each reachable state
an unused column has fewer than $`E`$ simultaneous unused permitted
partners. Otherwise append this column separately with each such
partner and apply the theorem. Since $`E=2^{O((\log k)^2)}`$ is independent
of $`n`$, the [displaced row argument](token.md) yields
$`2^{\Omega(\sqrt{\log s})}`$ serial symmetric exchanges from any
permitted pool of $`s`$ rows.
