# Concentrated neighborhoods of designated partners

Use the [prefix framework](long-prefixes.md#framework), and fix
integers $`k\ge 2`$, $`\Delta\ge1`$. As in the [small support theorem](sparse.md), assume that
each unused column at every reachable state of length less than $`k`$
has at most $`\Delta\ge1`$ simultaneous partners among unused permitted
rows. The two tests $`P,Q`$ may be taken in either order. Write
```math
 K=4096k,\qquad d=\lceil\log_2 K\rceil,\qquad
 a=\frac{\lfloor\log_2 d\rfloor}{400d},\qquad R=K^{120}\Delta .
```

**Theorem.** Any pool of at least $`R k^{1/a}`$ permitted rows gives
$`k`$ serial symmetric exchanges. Under the stated bound on partners the
algorithm is deterministic and polynomial in the size of the matroid,
given an independence oracle. Without that bound the algorithm either
finds the exchanges or exhibits a reachable state of length less than
$`k`$ and an unused column with more than $`\Delta`$ simultaneous partners.

The factor multiplying $`\Delta`$ in the threshold is
$`\exp(O(\log^2 k/\log\log k))`$. In particular taking $`\Delta`$ equal
to the [overlap threshold](arbitrary-overlap.md) and using that
argument on any exhibited family gives
$`2^{\Omega(\sqrt{\log n\log\log n})}`$ exchanges from any $`n`$
prescribed rows. Choose $`\log k`$ a sufficiently small constant times
$`\sqrt{\log n\log\log n}`$ for large $`n`$, or try the largest integer
meeting the explicit bounds and fall back on a single step when
none qualifies. This combined algorithm takes expected
polynomial time and returns a verified answer. The
[bounded overlap theorem](bounded-overlap.md) gives a deterministic
version when $`M`$ and $`M^*`$ both exclude $`U_{2,k+2}`$ as a minor.

## Lists and support bounds

For each permitted row $`x`$ fix any initial symmetric partner $`b_x`$.
On a pool $`S`$ of size $`s`$ write $`F_x,G_x`$ for the initial supports of
$`b_x`$ in $`P,Q`$ restricted to $`S`$. Different rows may designate the same
column. A list of distinct rows is triangular if for every earlier $`x`$
and later $`z`$ one has
```math
 z\notin F_x,\qquad x\notin G_z.
```
The designated columns then differ, and every prefix gives a feasible
pair. Indeed after contracting all basis elements outside the prefix
the columns can replace the rows in order in the first test and in
reverse order in the second, each time by triangularity. Equivalently,
in each test the first $`j`$ columns in the corresponding order are spanned by the first
$`j`$ rows and the $`j`$th column is outside the span of the preceding
rows.

We prove recursively that, unless the full target or a violation of
the partner bound is found, there are
```math
 m(s)=\max(1,\lfloor s/K^{25}\rfloor)
```
row-disjoint triangular lists on $`S`$ of length
```math
 h(s)=\min(k,\lceil v(s)\rceil),\qquad v(s)=(s/R)^a.
```
The recursion only uses nonempty pools. If $`s\le R`$, use singleton
lists. From now on $`s>R`$. Any test yielding $`k`$ exchanges or showing
a failure of the partner bound terminates the whole algorithm.
In particular this applies to all uses of the small support theorem.

At any reachable state let $`c`$ be an unused column with supports $`F,G`$
on the unused rows of $`S`$. If the following pivot already gives $`k`$
exchanges, return the path. Otherwise for $`x\in F-G`$ with a current unused
partner $`b`$, we have
```math
 |F(b)\cap(G-F)|\le\Delta,                                    \tag{1}
```
where $`F(b)`$ denotes its current first support. Indeed pivot $`x,b`$.
Every row counted becomes a simultaneous partner of $`c`$. For the
first test contract down to $`x`$ and this row, so $`c`$ is parallel to
$`x`$ and $`b`$ has support on the other row. The second test keeps the
circuit of $`c`$ unchanged. This also proves (1) with the tests
interchanged. We use the [same support rules](sparse.md#gathering-failures-at-one-pivot)
below.

We will use the following consequence of the small support theorem
from the initial state. In any $`W\subseteq S`$ with $`|W|\ge s/K^{60}`$,
at least half of its rows $`x`$ satisfy
```math
 |F_x\cap W|,\ |G_x\cap W|\ \ge\ |W|/K^6.                 \tag{2}
```
Otherwise at least $`|W|/4`$ rows have the same side small. On that
subpool take $`L=\lceil |W|/K^6\rceil\ge\Delta`$. Its size is at least
$`128k^3L`$, giving the full target.

## Exploring one more neighborhood

Set
```math
 \delta=1/(64d^2),\qquad \tau=K^{-40}.
```
We seek disjoint ordered groups $`T_1,\ldots,T_\ell`$ of size at least
$`s/K^{16}`$ each, satisfying for $`i<j`$
```math
 |F_x\cap T_j|\le4\tau s\quad (x\in T_i),\qquad
 |G_z\cap T_i|\le4\tau s\quad (z\in T_j).                 \tag{3}
```
We require either two groups, one of size at least $`\delta s`$, or
$`d`$ groups.

First control pairs seeing each other in a single test. For fixed $`z`$
put
```math
 M_z=\{w\in G_z-F_z:z\in G_w-F_w\}.
```
For $`w\in M_z`$, (1) with $`c=b_w`$ and partner $`b_z`$ in the reversed
tests gives $`|(F_w-G_w)\cap G_z|\le\Delta`$. Since
$`|F_w\cap G_w|\le\Delta`$, we get $`|F_w\cap M_z|\le2\Delta`$.
Thus $`|M_z|<256k^3\Delta`$ by the small support theorem. Say $`z`$
is exceptional if $`z\in F_w\cap G_w`$ for more than $`\tau s`$ rows
$`w`$. There are at most $`\Delta/\tau`$ exceptional rows. For each
nonexceptional $`z`$,
```math
 |\{w\in G_z:z\in G_w\}|
 \le |M_z|+\Delta+\tau s\le 2\tau s.                      \tag{4}
```

Fix $`y`$ with $`|F_y|,|G_y|\ge s/K^{14}`$. Write
$`I=F_y-G_y`$ and $`J=G_y-F_y`$, each of size at least $`s/(2K^{14})`$.
Unless we obtain the desired two groups, we will find a set $`U_y^G`$
of size less than $`\delta s`$ with
```math
 |G_z-U_y^G|\le4\tau s
 \quad\text{for all but at most }12\Delta/\tau
 \text{ rows }z\in G_y.                                  \tag{5}
```
Call $`z\in J`$ good if it is nonexceptional and belongs to $`F_x`$
for at most $`\tau|I|/10`$ rows $`x\in I`$. By (1) each $`x\in I`$
has $`|F_x\cap J|\le\Delta`$, so at most $`11\Delta/\tau`$ rows of $`J`$
are not good. For each good $`z`$ define
```math
 B_z=G_z\setminus(F_z\cup F_y\cup G_y\cup\{w:z\in G_w\}).
```
Starting with $`U=J`$, select good rows $`z`$ while $`|B_z-U|\ge\tau s`$,
adjoining $`B_z`$ to $`U`$ at each selection. This takes at most $`1/\tau`$
selections. From $`I`$ discard any $`x`$ for which a selected $`z`$ has
$`z\in F_x`$ or $`x\in G_z`$. By goodness and (1) in reversed tests,
the remaining set $`I'`$ has size at least
$`|I|-|I|/10-\Delta/\tau\ge|I|/2`$.

For each selected $`z`$, consider the single pivot $`z,b_z`$ from the
initial state. Column $`b_y`$ is unused and keeps its first circuit as
$`z\notin F_y`$. Its second support gains all $`w\in B_z`$, since it
contained $`z`$, missed $`w`$ and $`w\in G_z`$. Every $`x\in I'`$ remains
in the first support alone, as $`x\notin G_z`$. Moreover $`x`$ retains
its partner $`b_x`$ with unchanged first circuit, since $`z\notin F_x`$
and $`x\notin G_z`$. Likewise every $`w\in B_z`$ retains its partner
$`b_w`$ with unchanged second circuit, since $`w\notin F_z`$ and
$`z\notin G_w`$. These partners are unused by the same exclusions.
Thus (1) in both orientations at this new state gives, in the
initial supports,
```math
 |F_x\cap B_z|\le\Delta\quad(x\in I'),\qquad
 |G_w\cap I'|\le\Delta\quad(w\in B_z).
```
Adding the initial bounds for $`J`$ yields
```math
 |F_x\cap U|\le(1+1/\tau)\Delta\le4\tau s\quad(x\in I'),\qquad
 |G_w\cap I'|\le\Delta\quad(w\in U).
```

If $`|U|\ge\delta s`$, the ordered pair $`I',U`$ suffices. Otherwise
take $`U_y^G=U`$. For each good $`z`$, maximality gives
$`|B_z-U|<\tau s`$. In passing to $`G_z-U`$ we add at most
$`\Delta`$ rows of $`F_z`$, at most $`2\Delta`$ of $`F_y`$ by (1) and
$`|F_y\cap G_y|\le\Delta`$, at most $`\Delta`$ of $`G_y-J`$, and at
most $`2\tau s`$ by (4). This proves (5) since $`|G_y-J|\le\Delta`$.
Repeating with tests interchanged either gives the corresponding
sets $`U_y^F`$ or gives two groups, which we order in reverse to
satisfy (3).

## Packing many groups

Suppose we have not obtained two groups. Starting with $`W=S`$, while
$`|W|\ge s/2`$ choose $`u\in W`$ satisfying (2). Among $`W\cap F_u`$ take
the subset $`W'`$ of rows $`z`$ with $`|F_z-U_u^F|\le4\tau s`$. By (5)
in reversed tests, $`|W'|\ge s/(3K^6)`$. Choose $`v\in W'`$ satisfying
(2) there, so both supports have size at least $`s/(3K^{12})`$.
In $`W'\cap G_v`$ there are at least $`s/(4K^{12})`$ rows $`z`$ with
$`|G_z-U_v^G|\le4\tau s`$ by (5). Retain exactly
$`r=\lceil s/K^{14}\rceil`$ such rows as a block and remove the block
from $`W`$.

This yields disjoint blocks $`C_i`$ of equal size covering at least
$`s/2`$ rows, each with a set $`H_i=U_u^F\cup U_v^G`$ of size at most
$`2\delta s`$ such that
```math
 |F_z-H_i|,\ |G_z-H_i|\le4\tau s\qquad(z\in C_i).
```
Choose $`d`$ distinct blocks uniformly. The expectation of
```math
 \sum_{i\ne j}\frac{|H_i\cap C_j|}{r}
```
over ordered pairs of chosen blocks is at most
$`8d(d-1)\delta\le 1/8`$. Indeed, fixing the block in the first
position of such a pair, the other available blocks cover at least
$`s/2-r\ge s/4`$ rows. Choose blocks deterministically with sum at most
$`1/8`$ by conditional expectations. From each remove the rows in
any other chosen $`H_i`$. The resulting groups have size at least
$`7r/8`$, and any ordering satisfies (3).

## Combining the lists

Given the groups, set $`r_i=\lfloor |T_i|/2\rfloor\ge s/K^{17}`$.
Then
```math
 \sum_i v(r_i)\ge v(s).
```
Indeed every term contributes a fraction at least
$`K^{-17a}\ge d^{-1/4}`$. This suffices for $`d`$ groups. For two
groups the larger has $`r_i\ge\delta s/3`$, so its fractional shortfall
from $`1`$ is at most
```math
 1-(192d^2)^{-a}\le a\ln(192d^2)\le d^{-1/4}.
```
For the final inequality use $`d\ge13`$, $`192\le d^3`$ and
$`\log_2 d\le2d^{1/3}`$. Thus $`\sum_i h(r_i)\ge h(s)`$.

Within each $`T_i`$ repeatedly call the recursion on any $`r_i`$ rows
avoiding rows of already retained lists in that group, until we have
$`4m(s)`$ row-disjoint lists of length $`h(r_i)`$. Ignore excess lists
in the last call. This is possible since $`4km(s)\le |T_i|/2`$.
Each recursive call uses the original designated partners.

Construct $`m(s)`$ concatenations, consuming one list per group each
time. Given the remaining lists, pick one uniformly and independently
in each group. For $`i<j`$ the probability of a triangularity conflict
between the chosen lists is at most
```math
 \frac{8k\tau s}{m(s)} .
```
Indeed fixing the earlier list, at most $`4k\tau s`$ later lists can
meet its first supports by (3) and row disjointness. The other
direction follows by fixing the later list. Summing over the fewer
than $`d^2`$ pairs gives less than one, since $`m(s)\ge s/(2K^{25})`$.
Choose a conflict-free tuple deterministically by conditional
expectations. Concatenate and truncate to length $`h(s)`$, obtaining
the desired row-disjoint triangular lists.

Both conditional expectation algorithms have polynomial cost, since
the objective is a sum over pairs with each conditional average
computed by enumeration of individual pairs. The comparisons with
$`h(s)`$ can use integer powers. The recursive calls for group $`i`$
number at most
$`\lceil4m(s)/m(r_i)\rceil\le9s/r_i`$. As $`\sum_i r_i\le s/2`$,
```math
 \sum_i (9s/r_i)r_i^6\le 9s^6/32 .
```
Thus the number of calls is $`O(s^6)`$, each with polynomial work
outside the recursion. This proves the theorem.
