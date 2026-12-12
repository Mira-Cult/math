# Following the support of a displaced row

Let $`A,B`$ be the two occurrence bases of size $`n`$. Work in the
[prefix framework](long-prefixes.md#framework), with an arbitrary
permitted pool in $`A`$ and $`P=M,Q=M^*`$ on $`A+B`$. A partner of a row
at any state is an outside element that can replace it in both tests.

**Theorem.** In arbitrary finite matroids, from any nonempty permitted
pool of $`s_0`$ rows in $`A`$ one can construct
```math
 2^{\Omega(\sqrt{\log s_0})}
```
serial symmetric exchanges by a deterministic polynomial-time
independence-oracle algorithm. Each occurrence moves at most once
and both complementary sets are bases after every step.

Here is an explicit reduction to bounding the number of partners of a
column. Fix $`2\le k\le n`$ and put
```math
 K=4096k,\qquad d=\lceil\log_2 k\rceil.
```
Use $`\Delta=E`$ from the [unrestricted exchange family theorem](pending.md).
For $`k`$ steps it suffices that the permitted pool have size at least
```math
 K^{20}\Delta (2K^{16})^d . \tag{1}
```
As in the [unequal split argument](lopsided.md), we may suppose every
unused column at every reachable state has fewer than $`\Delta`$ unused
permitted partners. Otherwise appending that column with each partner
gives the family needed to construct the desired path. The rest of
the proof only needs this partner bound. In particular, the
threshold in (1) does not depend on the ambient rank.

## A split independent of the ambient rank

Fix an initial partner $`d_y`$ for every permitted row $`y`$. Consider any
subset $`S`$ of the pool with $`s=|S|\ge K^{20}\Delta`$. Write $`F_c,G_c`$
for the initial supports of a column $`c`$ on $`S`$ in $`P,Q`$ respectively,
with sizes $`f_c,g_c`$. Put
```math
 H=s/K^4,\qquad W=s/K^{16}.
```
We will either construct $`k`$ steps from the initial state or find
disjoint $`I,J\subseteq S`$ with $`|I|,|J|\ge W/2`$ satisfying
```math
 |J\cap F_{d_y}|<\Delta\quad(y\in I),\qquad
 |I\cap G_{d_z}|<\Delta\quad(z\in J).                 \tag{2}
```

Use the [two split constructions](lopsided.md#an-unequal-split).
The same arguments apply with the present $`H,W`$, since $`H\ge100W`$
and $`W\ge100\Delta`$. These give (2) if any column has $`f_c>H,g_c>W`$
or $`g_c>H,f_c>W`$. They also give (2) if any row has both an initial
partner with first support larger than $`H`$ and an initial partner
with second support larger than $`H`$. In particular the designated
partners in (2) always refer to the original bases.

Thus, interchanging the tests locally if necessary, we have a set
$`S_0\subseteq S`$ of size at least $`s/2`$ such that no row of $`S_0`$
has an initial partner in
```math
 \mathcal D=\{c\in B:f_c>H\}.
```
For $`c\in\mathcal D`$ we have $`g_c\le W`$. Call all other columns
small. We show that $`k`$ steps are possible in this remaining case.

## A directed graph

On $`S_0`$ draw an arc $`u\to v`$ for distinct rows if some $`c\in\mathcal D`$
has
```math
 u\in G_c,\qquad v\in F_c-G_c .
```
Fix one such witness $`c_{uv}`$ per arc. A triple $`(u,v,w)`$ means there is
an arc $`u\to v`$ and $`w\in G_{c_{uv}}-u`$. There are at most $`s^2 W`$
triples, at most $`sW`$ with a specified first row.

Call a row regular if at most $`s^2/K^{10}`$ triples end at it.
At most $`s/K^6`$ rows are irregular. Call an unordered pair $`\{u,w\}`$
bad if more than $`s/K^6`$ triples have these two as their first
and last rows in either order. Each regular row is in at most
```math
 \frac{sW+s^2/K^{10}}{s/K^6}\le 2H
```
bad pairs.

We will frequently pivot a row with a small partner and discard the
first support of that column from the permitted rows under consideration.
After any sequence of such steps, on the remaining rows every unused
column has unchanged first support, and all displaced rows have empty
first support. Indeed each pivot avoids these rows in the first test,
preserving the hyperplane obtained by omitting any one of them. Hence
every remaining row has an unused partner by symmetric exchange.

There is also a useful rule for the second test. After moving rows
$`X\subseteq S_0`$, consider a remaining row $`v`$ and an unused column
$`c`$ with $`v\notin G_c`$. If $`c`$ can now replace $`v`$ in the second
test then some $`u\in X\cap G_c`$ can do so too. Indeed if every
such $`u`$ were spanned by the current basis without $`v`$, the entire
original support of $`c`$ would be spanned and so would $`c`$.
When $`X\cap G_c=\{u\}`$ we have equivalence since $`u`$ is spanned
by $`c`$ and its other original support rows. The original support
outside $`S`$ is always in the current basis.

## Reaching a large set of rows

Start with $`S_0`$. While there are at least $`s/8`$ remaining rows with
an unused small partner, pivot one such row with a small partner as
above. Choose each pivot row regular and avoiding bad pairs with the
earlier pivot rows. This is possible since fewer than
$`s/K^6+2kH<s/8`$ rows need be avoided before the $`k`$-th step.
Stop whenever a path of length $`k`$ has been constructed.

Otherwise, let $`X`$ be the set of pivot rows. There are at least
$`s/2-kH-s/8`$ remaining rows $`v`$ that have no small partner. Each
has a partner $`c\in\mathcal D`$, so $`v\in F_c`$ by preservation of the
first support. Also $`v\notin G_c`$ by the choice of $`S_0`$. The second
test rule shows that some $`u\in X\cap G_c`$ can now replace $`v`$ in
that test. In particular $`u\to v`$ is an arc in our directed graph.
Its fixed witness need not equal $`c`$.

Remove irregular rows and rows in bad pairs with elements of $`X`$.
Also remove every $`v`$ in a triple $`(u,v,w)`$ with $`u,w\in X`$. At
most $`s/K^6+2kH+k^2s/K^6`$ rows are removed by these rules, since
the pairs in $`X`$ are good. At least $`s/4`$ rows remain. By grouping
them according to one choice of $`u`$ above, we have $`x\in X`$ and a
set $`R`$ with $`|R|\ge s/(4k)`$ such that

* in the current second test $`x`$ can replace every row of $`R`$,
* for each $`v\in R`$ the arc $`x\to v`$ exists and
  $`G_{c_{xv}}\cap X=\{x\}`$.

We now use only the graph induced on $`R`$, and these initial arcs
from $`x`$. Put $`D=s/K^3`$.

## Following the support

Suppose a nonempty induced subgraph on $`U\subseteq R`$ has minimum
outdegree at least $`D`$. Starting at the current state, we will
extend the path. Initially set $`u=x`$, $`T=U`$. The invariant is
that in the second test the last designated displaced row $`u`$
can replace every row of $`T`$, and in the first test the support
of each unused column on $`T`$ is still its initial support there.
Write $`X'`$ for all rows moved so far, initially $`X`$. They are
regular with no bad pairs.

Take an arc $`u\to v`$ with $`v\in T`$, avoiding bad pairs between
$`v`$ and $`X'`$, and such that $`c=c_{uv}`$ satisfies
```math
 G_c\cap X'=\{u\}.
```
This column is unused. The initial pivots used small columns, and
each earlier witness has an earlier tail in its second support.
The first test allows $`v,c`$ by the invariant and $`v\in F_c`$.
In the second test, $`c`$ can replace every row of $`T-G_c`$ by the
singleton case of the support rule. This includes $`v`$. Consequently
$`|F_c\cap(T-G_c)|<\Delta`$, by the partner bound for $`c`$.

Pivot $`v,c`$ and remove $`F_c\cup G_c`$ from $`T`$, losing at most
$`\Delta+W`$ rows. In the second test the newly displaced row $`v`$ can
replace every row of the new $`T`$. In fact its fundamental circuit
is the old one of $`c`$, now read with $`v`$ outside the basis.
In the first test the remaining supports are unchanged because
we have removed the whole first support. Set $`u=v`$ and add $`v`$ to
$`X'`$. This proves the invariant.

At the first step all $`v\in U`$ are available. Subsequently $`u\in U`$
and at least $`D`$ outneighbors lie in $`U`$. At most
```math
 k(\Delta+W)+2kH+ks/K^6 < D
```
of them are excluded. The first two terms cover rows already removed
and bad pairs with earlier pivots. For the third term, each earlier
$`w\in X'-u`$ has a good pair with $`u`$, so at most $`s/K^6`$ choices of
$`v`$ have $`(u,v,w)`$ a triple. This ensures the required singleton
condition, and proves that the path reaches length $`k`$.

## Restarting with small partners

In the remaining case every nonempty induced subgraph on $`R`$ has
a row of outdegree less than $`D`$. Return to the original bases with
$`R`$ as the permitted pool. At each step take a row of outdegree less
than $`D`$ among the remaining rows and pivot it with a small partner.
Discard the entire first support of the partner and every remaining
outneighbor of the chosen row.

To justify this, every remaining row $`v`$ always has an unused partner
by first-support preservation. If such a partner $`c`$ were in $`\mathcal D`$, then
as before $`v\in F_c-G_c`$ and some earlier pivot row $`u`$ lies in
$`G_c`$. The arc $`u\to v`$ would already have removed $`v`$. This proves
the availability of small partners. Since $`k(H+D)<s/(4k)`$, this
construction also reaches length $`k`$. This proves the split assertion.

## Completing the construction

Starting at the permitted pool, split through depth $`d`$, stopping
at once if a path of length $`k`$ has already been found. By (1) the
size hypothesis holds throughout since both child sizes are at least
$`s/(2K^{16})`$. The full tree has $`2^d\ge k`$ leaves, each with at
least $`K^{20}\Delta`$ rows. Apply the
[triangular list construction](product-prefix.md#combining-triangular-lists)
using (2) at each split, in the order $`I,J`$ defined by the original
tests. This gives a length-$`k`$ path.

All operations are polynomial in $`n`$ with an independence oracle.
An induced subgraph of minimum outdegree at least $`D`$, if one exists,
can be found by repeatedly deleting vertices of smaller outdegree.
The arc witnesses, triple counts and support tests can be computed
by direct enumeration. The threshold comparisons in (1) use only
integers of polynomial bit length.

Since $`\log \Delta=O((\log k)^2)`$, the logarithm of the bound in
(1) is $`O((\log k)^2)`$. Taking $`\log k`$ a sufficiently small positive
constant times $`\sqrt{\log s_0}`$, with integer rounding, proves the
asymptotic result. One may try all $`2\le k\le s_0`$ for which (1) holds
and use a single symmetric exchange when no such $`k`$ is available.
