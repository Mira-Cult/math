# A polynomial reduction to a large family from a clean pool

Use the [prefix framework](long-prefixes.md#framework), with tests
$`P,Q`$ in either order. Call a pool of unused permitted rows **clean**
at a reachable state if every already displaced row has support
missing the pool in at least one test. The test may depend on the
displaced row. Such an absence persists through arbitrary pivots using
only rows of the pool, by preservation of the fundamental circuit.

Fix integers $`k\ge2`$, $`\Delta\ge1`$. Write
```math
 K=4096k,\qquad \tau=K^{-10},\qquad R=K^{60}\Delta .
```

**Theorem.** From any pool of at least $`k^2 R`$ permitted rows we can
deterministically find one of the following in polynomial time with
an independence oracle.

* A path of $`k`$ serial symmetric exchanges.
* A reachable state of length less than $`k`$ with an unused column
  simultaneously available to more than $`\Delta`$ rows forming a
  clean pool there.

The second outcome gives an [exchange family](arbitrary-overlap.md)
by appending that column with any of these rows. The cleanliness
condition concerns the state immediately before this step. In
particular a polynomial threshold for such families alone would
give a power of the pool size in arbitrary matroids. The construction
also works starting at any reachable state with a clean pool of the
indicated size, counting the earlier moves toward $`k`$.

In the proof stop with either outcome wherever it arises, including
on auxiliary paths explored only to bound sizes. Thus we assume the
bound $`\Delta`$ whenever we test the partners of one unused column on
a clean pool.

## Using the small support theorem

The [small support theorem](sparse.md) applies starting at any
reachable state with a clean pool $`S`$, under just this modified
partner bound. Here and below the starting state counts toward
the target length $`k`$. Indeed every previously displaced row stays
unavailable on the remaining rows of $`S`$ throughout the construction
and all returns to earlier states. This suffices for its symmetric
exchange arguments. Moreover, each use of the partner bound there
can be restricted to a clean pool, as follows.

In that proof's notation, at the state just before pivoting $`i`$ the
rows still under consideration form a clean pool since all earlier
displacements in the construction have first support missing them.
Estimate (1) there needs the post-pivot bound only on rows outside
the first support of the pivot, where the pool stays clean.
In the proof of (2) the later application with $`i`$, after pivoting
$`y,x`$, needs only the part of $`J`$ outside the original
$`F_x\cup F_y\cup G_x\cup G_y`$. It is still clean since the two
newly displaced rows have first support missing that part.
In the proof of (3) the later application only uses the indicated
group outside all the original first supports of the path. This
again keeps the group clean. Thus the estimates hold as stated.

We record a consequence. At a reachable state let $`E`$ be clean,
and for each $`w\in E`$ designate a current unused partner $`b_w`$.
Such partners exist by symmetric exchange, and labels may repeat.
Consider a pivot $`i,b_i`$ on a different unused permitted row.
Suppose that after this pivot $`E`$ is covered by two clean pools
and at most $`k\Delta`$ additional rows. Then at most
```math
 C=1024 k^4\Delta                                           \tag{1}
```
rows of $`E`$ lose their designated partners, counting use of the same
label as a loss.

Indeed, use supports $`F_w,G_w`$ of $`b_w`$ on $`E+i`$ before the pivot,
and similarly for $`b_i`$. In the first test a loss requires both
$`w\in F_i`$ and $`i\in F_w`$, since otherwise the hyperplane omitting
$`w`$ or the circuit of $`b_w`$ is unchanged. Let $`H`$ collect all rows
of $`E`$ satisfying these two conditions. For each $`w\in H`$ we have
```math
 |F_i\cap G_w\cap E|\le (k+4)\Delta .
```
Discard $`F_i\cap G_i`$ and $`F_w\cap G_w`$ on $`E`$, costing at most
$`2\Delta`$. Every remaining row counted gains $`b_w`$ in the first
test because $`i\in F_w`$, and keeps it in the second since it is
outside $`G_i`$. In the case $`b_i=b_w`$ no rows remain to count.
This gives the bound by the hypothesis on the pool after the pivot.
Thus $`|H\cap G_w|\le(k+4)\Delta`$ for each $`w\in H`$. Use the small
support theorem on $`H`$ before pivoting, with the second test first,
to get $`|H|<128 k^3(k+4)\Delta`$. Interchanging the tests proves (1).
The pivot row need not be clean together with $`E`$ before pivoting.

## Paths from a center

Fix a starting reachable state with a clean pool $`S`$ of size $`s>R`$
and designated current partners $`b_x`$. All unqualified supports
$`F_x,G_x`$ refer to the starting state and are restricted to $`S`$.
Choose $`y`$ with $`|F_y|,|G_y|\ge s/K^4`$. Otherwise at least $`s/2`$
rows have the same side of size at most $`s/K^4`$, giving the target
by the small support theorem with $`L=s/K^4`$.

A first path $`a_1,\ldots,a_m`$ uses the respective partners $`b_{a_i}`$.
It avoids $`G_y`$. Set $`a_0=y`$, which is not pivoted. Require that

* every contiguous part of the path is feasible in the given order
  from the starting state, and
* for $`0\le i<m`$, $`F_{a_i}`$ contains $`a_{i+1}`$ but none of
  $`a_{i+2},\ldots,a_m`$.

We allow an empty path. A second path $`z_1,\ldots,z_n`$ with $`z_0=y`$
satisfies the interchanged conditions, avoiding $`F_y`$ and using
$`G`$ in place of $`F`$.

For the first path set
```math
 W_i=F_{a_i}-\bigcup_{l\lt i} F_{a_l}\qquad(0\le i\le m).
```
These are the rows reached for the first time at index $`i`$.
In particular $`W_i`$ misses $`a_1,\ldots,a_i`$. For each $`0\le l\le i`$,
pivoting $`a_{l+1},\ldots,a_i`$ puts all of $`W_i`$ in the first support
of $`b_{a_l}`$. For $`l=i`$ this is immediate. Otherwise the pivot at
$`a_{l+1}`$ transfers support to $`a_{l+2}`$, and so on until the last
pivot transfers it to every row of $`W_i`$. At each transfer the new
rows had been missed by all earlier columns in this sequence, so
the [pivot support rules](sparse.md#gathering-failures-at-one-pivot)
apply. This also covers a sequence with just one pivot.

We have
```math
 \left|W_i\cap\bigcup_{l=1}^i G_{a_l}\right|\le i\Delta .       \tag{2}
```
Group the rows counted by the last $`l\in[1,i]`$ for which they lie
in $`G_{a_l}`$. Pivot $`a_{l+1},\ldots,a_i`$ from the start. These
columns all miss the group in the second test. Thus every row of
the group still has $`b_{a_l}`$ in the second test, while the transfer
above gives that column in the first. The group is clean since all
rows displaced on this part of the path have second support missing
it, and rows displaced before the starting state stay unavailable.
The bound per group is $`\Delta`$. Here we have used that when all
entering columns miss a set of rows in one test, the basis outside
those rows continues to span the same flat in that test, and the
individual support entries there do not change.

## Intersections of opposite explorations

Call the two paths compatible if
```math
 z_j\notin F_{a_i},\qquad a_i\notin G_{z_j}
 \qquad (1\le i\le m,\ 1\le j\le n).                        \tag{3}
```
For compatible paths we claim
```math
 \left|\left(\bigcup_{i=0}^m F_{a_i}\right)
     \cap\left(\bigcup_{j=0}^n G_{z_j}\right)\right|
 \le D,\qquad D=16k^2\Delta .                               \tag{4}
```

Use $`W_i`$ as above and let $`V_j`$ denote the corresponding new rows
for the second path. Apply (2) on both sides, losing at most
$`2k^2\Delta`$ rows in total. Fix $`i,j`$. The remaining group
$`H\subseteq W_i\cap V_j`$ misses all $`G_{a_1},\ldots,G_{a_i}`$ and
all $`F_{z_1},\ldots,F_{z_j}`$. We show $`|H|\le\Delta`$.

Choose a triple $`(c,p,q)`$ maximizing $`p+q`$ from the following list,
where the last two alternatives use $`1\le l\le i,\ 1\le h\le j`$.
```math
\begin{array}{ll}
 (b_y,1,1) & \text{always},\\
 (b_{a_l},l+1,h) & \text{if }z_h\in G_{a_l},\\
 (b_{z_h},l,h+1) & \text{if }a_l\in F_{z_h}.
\end{array}
```
Pivot the two parts
```math
 a_p,\ldots,a_i,\qquad z_q,\ldots,z_j,
```
empty when their lower index exceeds the upper. The columns in
each part miss all pivot rows of the other in both tests. Indeed
(3) gives one direction in each test and maximality gives the other.
The parts therefore work consecutively. In either test the first
part leaves unchanged the flat spanned by the basis outside the
pivot rows of the second. Contracting that flat shows that every
prefix of the second part works. They can also be taken in reverse
order of parts. The rows and columns of the two parts are disjoint
by (3), and $`c`$ is unused by the path conditions and (3).

After these pivots $`c`$ can replace every row of $`H`$ in the first
test. In fact if $`p=i+1`$ its initial first support already contains
$`H`$. Otherwise it contains $`a_p`$ and none of $`a_{p+1},\ldots,a_i`$,
by the path conditions or by maximality. Hence it gains $`H`$ along
the first part by the same transfer as before. In the case
$`c=b_{z_h}`$ its first support initially misses $`H`$ by the definition
of the group, as required for this transfer. The second part misses
$`H`$ in the first test, so these entries persist. The same reasoning
with the order of parts reversed works in the second test.

Finally the rows displaced in the first part have second support
missing $`H`$, since those entering columns miss $`H`$ in the second
test and also miss the pivot rows of the other part. Thus the fundamental
circuits for that part are unchanged after these pivots. The second
part similarly leaves its displaced rows missing $`H`$ in the first
test. Thus $`H`$ is clean and has size at most $`\Delta`$. There are
at most $`k^2`$ groups since both path lengths are less than $`k`$.
This proves (4).

## Growing the paths

We will find an orientation of the tests and sets
$`T\subseteq U\subseteq S`$ with
```math
 \frac{s}{K^4}\le |U|\le\frac{3s}{5},\qquad
 |T|\ge |U|-4\tau s,\qquad
 |F_x-U|\le\tau s\quad(x\in T).                            \tag{5}
```

First build a collection of first paths, closed under prefixes and
initially consisting of the empty path. For such a path $`A`$ write
$`U_A=\bigcup_{i=0}^m F_{a_i}`$. Let $`U`$ be their union. A row of $`U`$
is assigned to the path on which it first entered this union.
Initially $`U=F_y`$.

Extend a path $`A`$ by a row $`x`$ assigned to it, requiring that
$`x\notin G_y`$, that $`x`$ is unmarked as specified below, and that
$`|F_x-U|\ge\tau s`$. One more exclusion will be given shortly.
This adds $`F_x`$ to $`U`$, so there are at most $`1/\tau`$ extensions
and at most $`N=1+1/\tau`$ paths. The assignment gives the required
incidences for a first path. We maintain that every unmarked exterior
row has its designated partner after every suffix of every path.
Thus each unmarked $`x`$ in $`U`$ has its partner after every suffix of
its assigned path, by considering the moment it entered. This makes
the new path valid on all contiguous parts.

Here is the marking procedure for an extension. Write $`E=S-U`$
using the union before extension. For each suffix of $`A`$, including
the empty one, consider the pivot $`x,b_x`$ after that suffix. Before
this pivot $`E`$ is clean. In fact all entering columns of the suffix
have first support missing $`E`$. Afterwards $`E-F_x`$ is still clean
for the same reason. On $`E\cap F_x`$, all but at most $`k\Delta`$
rows are missed in the second test by all entering columns of
the extended path in the starting supports, by (2) at its last
index. These rows form another clean pool after the pivot. Thus
(1) applies to all still valid partners in $`E`$ for this suffix.
Mark any row that loses its partner on this pivot, over all suffixes.
By induction this gives the stated guarantee for unmarked rows.
There are at most $`kC/\tau`$ marks throughout this exploration.

Finish the first exploration with this additional exclusion.
For $`x`$ assigned to $`A`$, do not use $`x`$ if
```math
 |\{z\in S:x\in G_z,\ |G_z\cap U_A|\le D\}|
 >\tau^2s.                                                \tag{6}
```
For each $`A`$ at most $`D/\tau^2`$ rows are so excluded, by summing
over $`z`$ and using $`x\in U_A`$. By (4) against the empty second path
we have $`|U\cap G_y|\le ND`$. Extend whenever possible. At termination
take $`T`$ to consist of the rows of $`U`$ outside the marks, $`G_y`$,
and (6). Then
```math
 |U-T|\le kC/\tau+ND+ND/\tau^2\le4\tau s,
 \qquad |F_x-U|<\tau s\quad(x\in T).
```

Now grow a collection of second paths, interchanging the two tests
in the general rules and making separate marks. Write $`V_B`$ for
the union of second supports on each path, including $`G_y`$, and
$`V`$ for their union. Only add extensions compatible with every
first path. In place of (6) exclude all of $`U`$, including $`F_y`$.
At every stage (4) gives $`|U\cap V|\le N^2D`$. Thus this exclusion
costs at most $`N^2D`$ rows of $`V`$, and ensures $`z\notin F_x`$ for
every pivot $`x`$ on a first path.

Consider an unmarked candidate $`z`$ outside $`U`$ assigned to $`B`$,
with $`|G_z-V|\ge\tau s`$, failing compatibility because $`x\in G_z`$
for some pivot $`x`$ of a first path. Take the first such $`x`$ on that
path, and let $`A`$ be its prefix just before $`x`$. This is the path
to which $`x`$ was assigned. The proposed extension of $`B`$ by $`z`$
is compatible with $`A`$, so (4) applies to this pair. In particular
$`|G_z\cap U_A|\le D`$. Since $`x`$ passed the exclusion (6), at most
$`\tau^2s`$ candidates can fail for this $`x`$. There are at most
$`1/\tau`$ such $`x`$, so these conflicts cost at most $`\tau s`$ rows.

Consequently at termination all but at most
$`kC/\tau+N^2D+\tau s\le4\tau s`$ rows $`z`$ of $`V`$ have
$`|G_z-V|<\tau s`$. Since $`|U\cap V|\le N^2D\le s/5`$, the smaller
of $`U,V`$ has size at most $`3s/5`$. Each has size at least $`s/K^4`$.
Orienting the tests accordingly proves (5).

## Recursion

Starting from a clean nonempty pool $`S`$ with designated partners,
we produce at least
```math
 h(s)=\left\lceil\sqrt{s/R}\right\rceil
```
additional pivots, each with its designated partner, unless we
obtain one of the two global outcomes of the theorem. For $`s\le R`$
use a single pivot. Otherwise take $`T,U`$ from (5), put $`u=|U|`$ and
apply the recursion to $`T`$.

Of the rows of $`S-U`$ discard those in the starting first support
$`F_x`$ of any pivot $`x,b_x`$ in the returned path. This costs at most
$`k\tau s`$ rows. Call the rest $`E`$. The rows in $`E`$ are untouched
in the first test throughout the path. Indeed all the entering
columns lie in the flat spanned by the starting basis outside $`E`$,
so that flat remains spanned by the current basis outside $`E`$ at
every step. All rows displaced on this path therefore have first
support missing $`E`$ at each subsequent state. Thus $`E`$ is clean
throughout the path. By (1), on removing rows of $`E`$ at the first
loss of their designated partners, at most $`kC`$ additional rows
are lost. Recurse at the resulting state on the remaining pool
of size at least
```math
 s-u-k\tau s-kC\ge s-u-2k\tau s,
```
with the same designated partners.

Both recursive pools are nonempty and disjoint. Writing $`t=u/s`$,
their sizes as fractions of $`s`$ are at least $`0.99t`$ and
$`1-1.01t`$, respectively, since $`K^{-4}\le t\le3/5`$. The square
roots of these fractions sum to at least
$`0.99\sqrt t+1-1.01t\ge1`$. Thus the two calls together give at
least $`h(s)`$ pivots, completing the induction.

The initial pool is clean. Its size guarantees $`h(s)\ge k`$.
Disjointness gives fewer than $`2s`$ calls, and each exploration
uses at most $`N`$ paths, all of polynomial length. Supports,
exclusions and comparisons can be computed by enumeration and
integer arithmetic. All auxiliary calls to the small support
theorem have polynomial cost. This proves the theorem.
