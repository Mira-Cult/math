# Low rank plus a small support in either test

Use the [prefix framework](long-prefixes.md#framework), with tests
$`P=M`$, $`Q=M^*`$ on the two disjoint occurrence bases $`A,B`$. Fix
integers $`k\ge2`$, $`d\ge1`$, $`L\ge1`$. Let $`S`$ be a prescribed pool
of $`s`$ rows. Write $`P^T=P/(A-T)`$ and similarly $`Q^T`$ for
$`T\subseteq S`$. In the two tests allow rank-preserving extensions
by sets $`U_P,U_Q`$ of auxiliary elements with
```math
 r_{P^S}(U_P)+r_{Q^S}(U_Q)\le d.
```
For each column $`c`$ suppose one can designate a test, say $`P`$,
and a set $`D_c\subseteq S`$, $`|D_c|\le L`$, with
```math
 c\in\operatorname{cl}_{P^S}(U_P+D_c).
```
For a column designated $`Q`$ the analogous condition uses $`Q,U_Q`$.
In representations normalized at $`A`$ this allows the columns to
be partitioned between two tests, so that on the rows indexed by $`S`$
the designated columns in each test are sums of vectors in a common
subspace and vectors supported on the respective $`D_c`$. The two
dimensions sum to at most $`d`$.

**Theorem.** Put
```math
 K=4096(k+d),\qquad W=8^d K^{70},\qquad M_0=K^{10}W^2=64^d K^{150}.
```
If $`s\ge L M_0`$, there are $`k`$ serial symmetric exchanges using only
rows of $`S`$. Given independence oracles for the extensions and the
designations and sets, a deterministic polynomial-time algorithm
finds a path. For fixed $`d`$ and $`0<\gamma\le1`$, exceptional sets
of size at most $`s^{1-\gamma}`$ give $`\Omega_d(s^{\gamma/150})`$
steps as $`s`$ grows. We build on the [sparse case](either.md).

Reduce each $`D_c`$ to an inclusion-minimal set. Thus, for example,
if $`c`$ has type $`P`$ then for every $`x\in D_c`$,
```math
 x\in\operatorname{cl}_{P^S}(U_P+c+(D_c-x)).                 \tag{1}
```
This follows by exchange in the closure operator.

## Growing or restricting a family

In one run use any pool $`S'\subseteq S`$ of at least $`s/2`$ rows.
We either find $`k`$ steps or produce disjoint $`I,Z\subseteq S'`$ with
```math
 |I|\le3k,\qquad |Z|\ge s/W.                               \tag{2}
```
The type $`P`$ columns with $`D_c`$ meeting $`Z`$ and avoiding $`I`$ will
have total rank at most $`2k`$ in $`Q^Z`$, and likewise with $`P,Q`$
interchanged.

Apply the [polynomial reduction](polynomial.md) with
$`\Delta=\lfloor s/K^{64}\rfloor`$. Its size condition holds since
$`k^2(4096k)^{60}\Delta\le s/2`$. Unless the target is reached, append
the resulting column with each of its possible partners. This gives
a reachable family $`(X+x,Y)`$ for all $`x\in T`$, where $`X+T\subseteq S'`$,
$`|Y|=|X|+1<k`$ and $`|T|>s/K^{64}`$. Always stop at total length $`k`$.

Use the [projected pair](exchange-families.md#the-projected-pair)
$`N_P,N_Q`$ obtained by contracting $`A-(X+T)`$ and $`Y`$ and keeping
$`T+(B-Y)`$, here retaining also the auxiliary labels in their respective
tests. In each projection $`T`$ is a spanning circuit. Call a column
$`c`$ available when $`c\in B-Y`$ and $`D_c\cap X=\varnothing`$.
For such a column of type $`P`$, put $`D=D_c\cap T`$. Then
```math
 c\in\operatorname{cl}_{N_P}(U_P+D).
```

Suppose an available column has both of its partitions nontrivial
on $`T-D`$, taking its designated type to be $`P`$ by symmetry. Thus
$`c`$ is a nonloop in $`N_P/D`$, spanned there by $`U_P`$. We reduce
the sum of projected auxiliary ranks in one of two ways.

* If some first class on $`T-D`$ has at least $`|T|/4`$ rows, restrict
  the family to that class $`T'`$. This contracts $`T-T'`$ in each
  projection. In $`N_P/(T-T')`$ the column $`c`$ is a loop, by the
  partition support rule. The rank of $`U_P`$ has therefore fallen
  by at least one. Indeed after contracting $`D`$, we have a nonloop
  in its span which becomes a loop under the further contractions.
* Otherwise take $`y`$ in a smallest second class on $`T-D`$. At least
  $`|T-D|/2-|T|/4\ge |T|/8`$ other rows differ from $`y`$ in both
  partitions. Use these rows as $`T'`$, adding $`y`$ to $`X`$ and $`c`$ to
  $`Y`$. The new states are reachable by appending $`c`$ with each of
  the chosen rows to the state using $`y`$. In the projections we
  contract $`T-(T'+y)`$ and $`c`$, and delete $`y`$. Just before contracting
  $`c`$ it is spanned by $`U_P`$ in the first test and is a nonloop
  there since it separates $`y`$ from a chosen row. Again the first
  auxiliary rank drops by one.

The other rank cannot increase. The initial sum is at most $`d`$
since $`X+T\subseteq S`$. Thus there are at most $`d`$ such reductions,
and throughout
```math
 |T|\ge s/(8^dK^{64})=K^6s/W\ge 4L,
```
justifying the size comparisons. At termination each available
column can be assigned locally to a test in which all rows in
$`T-D_c`$ lie in one class. Its exception set in that test is a
subset of $`D_c\cap T`$. The local assignment may differ from the
original type.

## Extracting a set with small ranks

Build a [block and directed graph](exchange-families.md#blocks-and-acyclic-graphs)
for each of the two local assignments using these available columns,
with the indicated test in the sparse role. As in the
[one-run argument](either.md#one-run), enlarge each block by shortest
directed cycles until its graph is acyclic. A block of at least
$`k`$ markers or a directed path on more than $`k^2+1`$ vertices in
a final graph suffices by the
[long path construction](exchange-families.md#lifting-a-long-path).
This uses only the selected classes and the spanning circuit $`T`$.

Otherwise put in $`I`$ all rows of $`X`$ and of both blocks, including
their unmarked rows, so $`|I|\le3k`$. The graphs have at least
$`|T|-2k-2kL`$ common vertices. Group these by the pair of lengths
of longest directed paths starting there in the two graphs,
counting vertices. The largest group $`R`$ has no internal arc
in either graph and satisfies
```math
 |R|\ge (K^6s/W-2k-2kL)/(k^2+1)^2\ge 2s/W.
```

Partition the columns with $`D_c\cap I=\varnothing`$ into
$`C_P+C_Q`$ with
```math
 r_{P^R}(C_P),\quad r_{Q^R}(C_Q)\le 2k.                    \tag{3}
```
Members of $`Y`$ may be assigned arbitrarily. For any other such
column locally assigned to $`P`$, if its current exception set
misses $`R`$, the column is a loop in $`N_P/(T-R)`$ by the partition
rule. Assign it to $`C_P`$. Otherwise take $`x\in R`$ in its current
exception set. That set misses the block rows since it is contained
in $`D_c`$, so the column can witness arcs from $`x`$ in the first graph.
Its support at that block basis in $`N_Q`$ misses $`R`$, since there
is no arc, even a loop, inside $`R`$. Thus the column is spanned in
$`N_Q`$ by $`T-R`$ and the markers of the first block. Assign it to
$`C_Q`$. Interchange the tests for columns locally assigned to $`Q`$.
Undoing contractions, in each projection on $`R`$ the assigned columns
are spanned by $`Y`$ and the markers of one block. This proves (3).

For the original type $`P`$ columns in $`C_P`$, the union of their
$`D_c\cap R`$ has size at most $`(2k+d)L`$. Indeed take such columns
greedily while each chosen set introduces a new row in $`R`$.
Choose one newly introduced row at each step. In $`P^R`$ this row
is spanned by $`U_P`$, the current column, the previously covered
rows and any other rows introduced at the same step, by (1).
Thus if there are $`j`$ steps, all covered rows are spanned by
$`U_P`$, the chosen columns and the covered rows except the $`j`$
chosen ones. Independence of the rows in $`P^R`$ and (3) give
$`j\le d+2k`$. Each step introduces at most $`L`$ rows.

Delete this union from $`R`$, and likewise the sets for the original
type $`Q`$ columns in $`C_Q`$, leaving $`Z`$ of size at least
$`2s/W-2(2k+d)L\ge s/W`$. Every type $`P`$ column with $`D_c`$ meeting
$`Z`$ and avoiding $`I`$ now belongs to $`C_Q`$ and hence these columns
have rank at most $`2k`$ together in $`Q^Z`$. Likewise in the other
test. This proves the promised properties of a run.

## Choosing the rows and the run

As in the [sparse argument](either.md#choosing-the-rows-and-the-run),
perform $`N=\lfloor s/(20k)\rfloor`$ runs, each time excluding from
$`S`$ all earlier sets $`I_i`$. They are therefore disjoint, and the
input pool always has size at least $`s/2`$. Let
```math
 h=\left\lfloor s/(LK^3W)\right\rfloor.
```
Take $`H`$ consisting of the $`h`$ rows lying in the most sets $`Z_i`$.
By averaging, $`\sum_i |H\cap Z_i|\ge Nh/W`$.

For each $`x\in H`$ take a basis in $`Q^H`$ of all type $`P`$ columns
with $`x\in D_c`$, and similarly in $`P^H`$ for type $`Q`$. Discard an
incidence $`x\in H\cap Z_i`$ if any of the at most $`2h`$ columns
selected at $`x`$ has $`D_c`$ meeting $`I_i`$. Since the $`I_i`$ are
disjoint, each such column costs at most $`L`$ incidences at this
row. The total loss is at most
```math
 2h^2L\le 2hs/(K^3W)<Nh/(2W).
```
For some run the set $`R'`$ of surviving rows has size at least
$`h/(2W)\ge s/(4LK^3W^2)>4k+d`$.

The type $`P`$ columns selected at these rows have total rank at
most $`2k`$ in $`Q^{Z_i}`$ and hence in $`Q^{R'}`$. By contraction
from $`Q^H`$ they span there all type $`P`$ columns whose $`D_c`$ meet
$`R'`$. The same holds with the tests interchanged. In the
[rank inequality](long-prefixes.md#framework) on $`R'`$ assign
all columns whose $`D_c`$ meet $`R'`$ opposite to their original type,
at total cost at most $`4k`$. The others are spanned in their original
tests by their auxiliary sets, costing at most $`d`$. This contradicts
$`|R'|>4k+d`$ and proves the theorem.

All searches, basis selections, rank and closure operations use
deterministic polynomial time by the cited constructions and the
rank formulas for contraction and duality. The powers in the
threshold can be capped at $`s+1`$.

## Using just the original oracle

The auxiliary sets and the designations need not be supplied.
In fact their existence need only hold on small sets of columns.

**Local theorem.** Let $`d\ge1`$, $`L\ge1`$ be integers and retain
$`K,M_0`$ as above. Suppose
```math
 s\ \ge\ (d+1)^2 L M_0 .
```
Suppose also that on every set of at most $`2^{d+1}-1`$ columns
the extension and designation hypothesis of the theorem holds
with $`|D_c|\le L`$. The extensions, designations and exceptional
sets may all depend on the set of columns. Then $`k`$ serial
symmetric exchanges are possible. The construction takes deterministic
polynomial time with an independence oracle for the original
matroid alone. If the size bound holds but the construction does
not find the exchanges, it returns a set of columns violating the
local hypothesis.

We search for two sets of actual columns $`V_P,V_Q`$ of total size
at most $`d`$ to use in place of the auxiliary sets. Start with both
sets empty. At each node test every column in both orientations.
In the test for $`P`$, if $`c\in V_P`$ it is already covered. Otherwise
put
```math
 N=P^S|(S+V_P+c),\qquad l=(d+1)L.
```
Since $`S`$ is a basis, $`N^*`$ has rank $`|V_P|+1\le d+1`$.
For any $`D\subseteq S`$ duality gives
```math
 c\in\operatorname{cl}_N(V_P+D)
 \quad\Longleftrightarrow\quad
 c\notin\operatorname{cl}_{N^*}(S-D).
```

Begin with $`D=\varnothing`$. While $`c`$ lies in the dual closure
on the right, greedily find an inclusion-minimal set
$`W\subseteq S-D`$ spanning $`c`$ in $`N^*`$. It has size at most $`d+1`$.
Add $`W`$ to $`D`$. If we have found $`l+1`$ such sets, report failure
for this orientation. Indeed any exception set giving the primal
closure must meet every one of these disjoint sets and so cannot
have size at most $`l`$. If $`W`$ is empty, failure follows immediately.
Otherwise if the loop ends without failure, $`D`$ certifies coverage
in this orientation and $`|D|\le(d+1)l`$. Use the identical test for $`Q`$.

If every column is covered in at least one orientation, use parallel
copies of $`V_P,V_Q`$ in their respective tests as auxiliary labels
(with loops copied as loops). Their total projected rank is at most
$`d`$. The certificates give the required hypotheses of the theorem
above with exception sets of size at most $`(d+1)^2L\le s/M_0`$.
The extension oracles are simulated by substituting original
labels and checking for repetitions.

Otherwise choose a column failing both tests. Record it and branch
by adding it to $`V_P`$ in one child and to $`V_Q`$ in the other.
When the total size is already $`d`$, record the column and close
that branch. If every branch closes, return the union of the
recorded columns, of size at most $`2^{d+1}-1`$.

To verify this obstruction, suppose the returned set had a
decomposition as in the local hypothesis. Follow the branch
choosing the designated test for each recorded column, including
the final choice at depth $`d`$. Put $`Z`$ equal to the union of the
original exceptional sets on these $`d+1`$ choices, so $`|Z|\le l`$.
In each test the columns chosen for that test are independent
after contracting $`(A-S)+Z`$. Indeed when each was recorded it lay
outside the closure of the earlier columns in that test together
with *any* set of at most $`l`$ rows in the projection onto $`S`$.
But in these contractions the columns are spanned by their respective
auxiliary sets. Their two ranks sum to $`d+1`$, exceeding the total
auxiliary rank bound. This contradiction proves the assertion.
The size condition bounds the entire search tree by a polynomial
in $`s`$, and the dual closure operations use the matroid rank
formula and greedy independence queries.

## Testing the smallest nontrivial sets of columns

There is a sharper alternative with a slightly larger pool size.
Set
```math
 q=(d+1)L,\qquad l=2^{d+2}(d+1)q.
```
If $`s\ge (d+1)l M_0`$, the algorithm can find $`k`$ steps or produce
a set $`C`$ of $`d+1`$ columns such that
```math
 C\text{ is independent in both }P^S/Z,\ Q^S/Z
 \quad\text{for every } Z\subseteq S,\ |Z|\le q.            \tag{4}
```
This keeps the deterministic polynomial running time with just the
original oracle. Consequently the local theorem with this size bound
needs the decomposition hypothesis only on sets of $`d+1`$ columns.
Indeed the union of the exceptional sets in a decomposition of $`C`$
would have size at most $`q`$, and contracting that union would make
the two designated subsets have total rank at most $`d`$. Every set
of at most $`d`$ columns has the required decomposition trivially,
using parallel copies in just one test.

In particular, put $`u=s/L`$. The threshold for this alternative is
```math
 u\ge 4\cdot 128^d(d+1)^3(4096(k+d))^{150}.
```
Consequently the condition on $`d+1`$ columns gives $`\Omega(u^{1/300})`$
steps even for $`1\le d\le (\log_2 u)/16`$, as $`u`$ grows.
Indeed $`128^d(d+1)^3\le\sqrt{u}`$ for all sufficiently large $`u`$ in
this range. We may take $`k`$ a sufficiently small constant multiple
of $`u^{1/300}`$ rounded down, since $`d=o(u^{1/300})`$.

Run the preceding search using the larger value of $`l`$ in the dual
test. Its certificates use sets of size at most $`(d+1)l\le s/M_0`$,
so any covered node gives $`k`$ steps. If every branch closes, let
$`F`$ be the union of the recorded columns. For every $`D\subseteq S`$,
$`|D|\le l`$, and every partition $`F=F_P+F_Q`$, we have
```math
 r_{P^S/D}(F_P)+r_{Q^S/D}(F_Q)\ \ge\ d+1.                    \tag{5}
```
Indeed follow the branch assigning each recorded column according
to the partition. Just as above the $`d+1`$ choices are independent
in their respective tests after contracting $`D`$.

Start with $`D=\varnothing`$. By the matroid intersection theorem,
(5) gives a set $`C\subseteq F`$ of $`d+1`$ columns independent in both
current contractions. For each $`c\in C`$ apply the dual test to $`c`$
against $`C-c`$ in each current contraction with row basis $`S-D`$,
using threshold $`q`$ in place of $`l`$. If each of these tests
reports failure of coverage, $`C`$ stays independent after contracting
any at most $`q`$ more rows in either test. Indeed dependence would
put some $`c`$ in the closure of $`C-c`$ after such a contraction.
This gives (4), since removing earlier contractions can only
increase rank.

Otherwise a certificate provides $`Z\subseteq S-D`$, $`|Z|\le(d+1)q`$,
whose contraction makes $`C`$ dependent in one of the current tests.
Enlarge $`D`$ by $`Z`$ and repeat. The sum
```math
 r_{P^S/D}(F)+r_{Q^S/D}(F)
```
decreases strictly at every enlargement. In the affected test,
$`C`$ loses rank, so its superset $`F`$ loses at least as much rank
by submodularity. The sum starts at most $`2|F|<2^{d+2}`$.
Thus $`|D|\le l`$ throughout, justifying every use of (5), and
the procedure must produce (4). All matroid intersection calls
use the usual polynomial independence-oracle algorithm.
