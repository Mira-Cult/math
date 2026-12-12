# Longer prefixes by splitting at two possible first moves

Work in the [prefix framework](long-prefixes.md#framework) with an
arbitrary permitted pool in the first occurrence basis. Put
$`P=M,Q=M^*`$ on the union of the two disjoint occurrence bases of
size $`n`$. All logarithms in this proof are to base two.

**Theorem.** In arbitrary finite matroids one can construct
```math
 2^{(1/2-o(1))(\log\log n)^2}
```
serial symmetric exchanges in deterministic polynomial time with
an independence oracle. Every occurrence moves at most once, and both complementary sets
are bases after every step.

More precisely, for $`2\le k\le n`$ put
```math
 \Delta=E,\quad K=4096k^2\Delta,\quad
 \ell=\lceil\sqrt{2\log k}\rceil,\quad a=\log(16k),
```
where $`E`$ is the [unrestricted exchange family threshold](pending.md).
For a permitted pool of $`s_0`$ rows it suffices for $`k`$ steps that
```math
 2^\ell\big(\log(2Kn/s_0)+2\ell a\big)\le \log(2\sqrt n).
 \tag{1}
```

As in the [product argument](product-prefix.md), suppose that no
chain has length $`k`$. Each unused column at every reachable state
then has fewer than $`\Delta`$ simultaneous partners among the unused
permitted rows. Indeed, append that column with each such partner and
apply the exchange family theorem. This partner bound is the only use
of the threshold in what follows.

For each permitted row $`y`$ fix a simultaneous partner $`d_y`$ at the
initial state. For a subset $`S`$ of the permitted pool, let $`F_c,G_c`$
be the initial supports of a column $`c`$ on $`S`$ in $`P,Q`$ respectively,
with sizes $`f_c,g_c`$. We seek disjoint subsets $`I,J`$ of $`S`$ satisfying
```math
 |J\cap F_{d_y}|<\Delta\quad(y\in I),\qquad
 |I\cap G_{d_z}|<\Delta\quad(z\in J).                    \tag{2}
```

Here is the support observation behind (2), valid at any reachable
state. If an unused column $`c`$ has only the first support on $`I`$
and only the second on $`J`$, then for $`y\in I`$ any current unused
partner of $`y`$ has first support on fewer than $`\Delta`$ rows of $`J`$.
Indeed, after pivoting $`y`$ with this partner, each of those rows
can be exchanged with $`c`$ by a unique matching in each of the two
two-by-two support tests. The partner bound applies. The analogous
conclusion holds for $`z\in J`$ with the tests interchanged. Also, a
pivot leaves all support entries at any retained row unchanged in a
test where that row is outside the support of the pivot column. In
fact the bases before and after the pivot span the same hyperplane
upon removal of that row. The displaced row itself has zero entry
there in that test.

## An unequal split

Put $`s=|S|`$ and suppose $`s\ge K\sqrt n`$. Define
```math
 H=\frac{s}{8k},\qquad W=\frac{s^2}{nK}.
```
Thus $`H\ge 100W`$ and $`W\ge K`$. We show that (2) can be achieved
with one child of size at least $`H/2`$ and the other of size at
least $`W/2`$.

If some column $`c`$ has $`f_c>H,g_c>W`$, or $`g_c>H,f_c>W`$,
use $`I=F_c-G_c,\ J=G_c-F_c`$. The support observation gives (2)
and fewer than $`\Delta`$ rows are lost from either support.
Henceforth a column with support larger than $`H`$ in either test
has support at most $`W`$ in the other.

Suppose some $`x\in S`$ has simultaneous partners $`b,c`$ with
$`g_b>H`$ and $`f_c>H`$. They are distinct. Put
```math
 U=S-(F_b\cup G_c),\quad
 I=U\cap(F_c-G_b),\quad J=U\cap(G_b-F_c).
```
After the pivot $`x,b`$, the supports of $`c`$ on $`U`$ are exactly
$`U\cap F_c`$ and $`U\cap G_b`$. The first test is unchanged there.
In the second, a row of $`U`$ has zero entry for $`c`$ before the pivot
and $`c`$ can replace $`x`$, so the new entry is present precisely when
$`b`$ could replace that row. This also follows from the two-by-two
matching test. After the alternative pivot $`x,c`$, the supports of
$`b`$ on $`U`$ are the very same two sets. Their intersection has size
less than $`\Delta`$, and $`|S-U|\le 2W`$, so both $`I,J`$ have size
at least $`H/2`$.

Every $`y\in I`$ is outside both original supports of $`b`$, so $`d_y`$
remains its partner after $`x,b`$. The support observation there
controls the first support of $`d_y`$ on $`J`$, unchanged by that pivot.
Similarly every $`z\in J`$ retains its partner $`d_z`$ after $`x,c`$,
and the second support of $`d_z`$ on $`I`$ is unchanged. This proves
both inequalities (2) for the *original* designated partners.

## When no row has both kinds of partners

In the remaining case every row of $`S`$ either has no simultaneous
partner with $`f_c>H`$ or has none with $`g_c>H`$. Interchange the
tests locally if necessary so that a set $`R`$ of at least $`s/2`$
rows satisfies the first alternative. We now construct $`k`$ steps,
contrary to the assumption.

At each step pivot a row $`x`$ of $`R`$ with an unused partner $`b`$
satisfying $`f_b\le H`$, then discard $`R\cap F_b`$ from $`R`$.
In the first test the support of every unused column on $`R`$ stays
equal to its initial support restricted to $`R`$, and all displaced
rows have empty support there. Hence every remaining row has an
unused simultaneous partner, by symmetric exchange.

Call a column large if $`f_c>H`$. Mark a large column whenever the
chosen $`x`$ lies in $`G_c`$. An unmarked large column has its original
second support as well, since its original fundamental circuit has
lost no row from the basis. Thus it cannot be a simultaneous partner
of any row in $`R`$. We will mark at most $`4nW/s`$ columns per pivot.
Under this invariant at most
```math
 \Delta\cdot 4knW/s=4k\Delta s/K\le s/8
```
rows have a marked column as a current partner. At least
$`s/2-kH=3s/8`$ rows remain in $`R`$, so at least $`s/4`$ rows have a
partner that is not large. Over all these rows the total number of
incidences with large columns in the original second supports is
at most $`nW`$. Choose a row incident to at most $`4nW/s`$ of them
and use a partner that is not large. This preserves the invariant,
so the construction succeeds.

## Counting leaves

Build a binary tree rooted at the permitted pool, stopping at nodes
of size $`s<K\sqrt n`$. At every other node use the split proved
above. Label the two children so that the first has size at least
$`s/(16k)`$ and the second has size at least $`s^2/(2nK)`$. Write
```math
 z(s)=\log(2Kn/s),\qquad D=\log(2\sqrt n).
```
A node with $`z(s)\le D`$ is internal. Passing to its first child
increases $`z`$ by at most $`a`$, and passing to its second at most
doubles $`z`$.

Consider walks from the root that, for $`j=1,\ldots,\ell`$, take
any number from $`0`$ to $`2^j-1`$ of first-child steps followed by
one second-child step. Every such walk is possible, since even the
final upper bound on $`z`$ is at most
```math
 2^\ell z(s_0)+a\sum_{j=1}^\ell 2^{\ell-j+1}(2^j-1)
 \le 2^\ell(z(s_0)+2\ell a)\le D .
```
No walk is a proper prefix of another, since each stops at exactly
the $`\ell`$-th second-child step. Their endpoints therefore have
disjoint subtrees. There are at least
$`\prod_{j=1}^\ell 2^j=2^{\ell(\ell+1)/2}\ge k`$ leaves.

Each leaf has at least $`K/2>4k^2\Delta`$ rows, since the root splits
and both children of every split have this lower bound. Now apply
the [triangular list construction](product-prefix.md#combining-triangular-lists)
with the original designated partners, using (2) at every split.
When concatenating lists use $`I`$ first and $`J`$ second regardless
of their size labels. The resulting list of length $`k`$ gives the
claimed sequence, a contradiction.

The algorithm uses only polynomially many support tests, greedy
choices and the cited exchange family and triangular list procedures.
Whenever a required partner bound fails, the exchange family construction
already gives the answer. All size tests use rational comparisons
or squaring, and the tree has at most $`n`$ leaves. There is no need to
test (1) numerically. Try each $`2\le k\le n`$, abandoning an attempt
if a required size bound fails, and keep the longest output.

Finally take $`s_0=n`$ and put $`u=\log\log n`$. For sufficiently large
$`n`$ choose $`k`$ by
```math
 \log k=\tfrac12(u-12\log u)^2+O(1)
```
with integer rounding. Then $`\log K=O(u^8)`$ by the definition of
$`E`$, $`a=O(u^2)`$ and $`2^\ell=O(2^u/u^{12})`$. Thus (1) holds and
the asserted asymptotic follows.
