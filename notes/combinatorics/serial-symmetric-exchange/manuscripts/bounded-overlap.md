# Exchange families from overlaps of supports

Use the [prefix framework](long-prefixes.md#framework) and the
[projected pair](exchange-families.md#the-projected-pair) for a family
$`(X+x,Y)`$ reachable for every $`x`$ in a nonempty set $`S`$, with $`t=|Y|=|X|+1`$.
In each of the two projections $`N_P,N_Q`$ the set $`S`$ is a spanning
circuit. For every fresh column $`c`$ there is a partition of $`S`$ in
each test. A pair of rows $`x,y`$ can be used with $`c`$ precisely when
they differ in both partitions. Upon restricting to $`T\subseteq S`$
the projections contract $`S-T`$ and the partitions restrict to $`T`$.

**Theorem.** Fix $`2\le k\le n`$. Suppose each of $`M,M^*`$ excludes
$`U_{2,k+2}`$ as a minor. Put
```math
 K=2^{10} k,\quad D=\lceil\log_2 K\rceil,\quad R=K^{100},\quad
 a=\frac{\lfloor\log_2 D\rfloor}{400D}.
```
For $`1\le t\le k`$ and $`0\le h\le k-t`$, the family gives a path
with $`h`$ more steps using only rows of $`S`$ if
```math
 h\le \lfloor v(|S|)\rfloor,\qquad v(s)=(s/R)^a .
```
The construction takes deterministic polynomial time with an
independence oracle given witnessing paths for the family. In particular
a single threshold sufficient for all $`h\le k-t`$ is
```math
 \left\lceil R k^{1/a}\right\rceil
 =\exp\!\left(O\!\left(\frac{\log^2 k}{\log\log k}\right)\right).
```

## Accounting for several groups

Use induction on $`h`$ with $`k`$ fixed. The case $`h=0`$ is immediate.
Otherwise $`s=|S|\ge R`$. We apply the [composition lemma](clusters.md)
to $`m\ge2`$ disjoint nonempty groups $`T_1,\ldots,T_m`$ in $`S`$ joined by
$`m-1`$ columns in the configurations specified there. It suffices that
```math
 \sum_{i=1}^m v(|T_i|)\ge v(s).                                    \tag{1}
```
Indeed $`m-1+\sum_i\lfloor v(|T_i|)\rfloor\ge \lfloor v(s)\rfloor`$.
If the $`m-1`$ linking moves suffice, take those moves without internal
extensions and truncate. Otherwise distribute $`h-(m-1)`$ among the
groups with each group receiving at most $`\lfloor v(|T_i|)\rfloor`$
further moves. The induction applies to each of these smaller requests
in the successive reachable families given by the composition lemma.

Write
```math
 \delta=D^{-2},\qquad \epsilon=K^{-50},\qquad
 \alpha=K^{-20},\qquad \theta=4(k+2)\epsilon .
```
A group of size at least $`K^{-60}s`$ contributes at least
$`D^{-1/4}v(s)`$ in (1), since $`60a\log_2 K\le \tfrac14\log_2 D`$.
Thus $`D`$ such groups suffice. Also just one such group and another
of size at least $`\delta^2s/32`$ suffice. Indeed
```math
 1-(\delta^2/32)^a
 \le a\ln(32D^4)
 \le \frac{6(\log_2 D)^2}{400D}
 \le D^{-1/4},
```
using $`D\ge11`$ and $`\log_2 D\le 2 D^{1/3}`$.

For each fresh column $`c`$, let $`F_c,G_c`$ be the complements of a
largest class in its first and second partitions respectively. Break
ties arbitrarily but consistently. Each partition has at most $`k+1`$
classes by the minor exclusions, including the one-class convention
for loops.

## A column with one large support

Suppose some $`c`$ has both supports of size at least $`\epsilon s`$, and
at least one of size at least $`\delta s`$. Name the larger support
first for this paragraph and put $`f=|F_c|/s,\ g=|G_c|/s`$ in this order.
If $`g<f/2`$, each of the $`gs`$ rows outside the largest second class
has at least $`(f-g)s`$ partners separated in both tests. If $`g\ge f/2`$,
neither partition has a class larger than $`(1-\delta/2)s`$. In this
case at least $`\delta^2s^2/16`$ ordered pairs differ in both partitions.
To see this, let $`A`$ be a largest first class. If $`|A|<\delta s/4`$,
each row has at least $`\delta s/4`$ partners. If $`|A|\ge\delta s/4`$
and no second class contains more than half of $`A`$, each row outside
$`A`$ has at least half of $`A`$ as partners. Otherwise let $`B`$ be a second
class containing more than half of $`A`$. Use the pairs between $`A\cap B`$
and the outside of $`A\cup B`$ in both orders when that outside has size
at least $`\delta s/4`$. When it is smaller, use the pairs between
$`A-B`$ and $`B-A`$, each of size at least $`\delta s/4`$.

Thus in either case at least $`\epsilon s`$ rows have at least
$`\delta^2s/32`$ such partners, since $`\epsilon\le\delta^2/32`$.
At least $`\epsilon s/(k+1)^2`$ of these rows belong to one common cell
of the two partitions. Use this cell as the first group and all its
partners as the second. The [two-group argument](exchange-families.md#splitting-the-family)
works even if the second group uses more than one class, since every
member of it is separated from the first group in both tests.
The estimates for (1) finish this case.

Consequently, whenever both supports of a column have size at least
$`\epsilon s`$, they each have size less than $`\delta s`$.

## A directed cycle

Draw a directed graph on the fresh columns. There is a weak arc $`c\to d`$
if $`|G_c\cap F_d|\ge\epsilon s`$, and a strong arc if
$`|G_c\cap F_d|\ge\theta s`$. Loops are allowed.

Suppose first that there is a weak directed cycle of length at most
$`k+2`$, taking its vertices distinct. All its columns have both supports
of size at least $`\epsilon s`$, and hence less than $`\delta s`$.
We can shorten the cycle to one whose every link $`c\to d`$ has at least
$`\epsilon s/(k+2)^2`$ rows belonging to $`G_c,F_d`$ and to no other
supports of the surviving columns. For a loop this means just
$`G_c\cap F_c`$.

Here are the details of the shortening. Initially no link is certified.
Every uncertified link is still an original link and has overlap at least
$`\epsilon s`$. Take any such link. For each row in its overlap, choose a
cyclic interval of the current columns on which the row has exactly one
first-support occurrence, at the start, and exactly one second-support
occurrence, at the end. If both occurrences are at a single column, use
that singleton interval. Otherwise read only the occurrences in cyclic
order and take a first occurrence immediately followed by a second one.
Both types exist. There are at most $`(k+2)^2`$ intervals, so at least
$`\epsilon s/(k+2)^2`$ rows certify the same one. Keep the interval and
close it from its last column to its first, certifying this closing link.
All surviving internal links keep their status since a certification
persists under deleting columns. Either the cycle has shortened or
the original cycle remains and the number of uncertified links has
decreased. In the latter case the closing link is the chosen uncertified
link, since a certifying row belongs to both supports specified by that
link. This proves termination with the stated property.

Write the surviving columns in cyclic order as $`c_1,\ldots,c_r`$.
For each $`i`$ take the certifying rows for $`c_{i-1}\to c_i`$ with cyclic
indices. Keep a largest subset in a single first class of $`c_i`$ and
a single second class of $`c_{i-1}`$. The resulting $`T_i`$ are disjoint
and each has size at least
```math
 \epsilon s/((k+2)^2(k+1)^2)\ge K^{-60}s.
```
On their union, each $`c_i`$ separates $`T_i`$ from the rest in the first
test and $`T_{i+1}`$ from the rest in the second, with just these two
classes whenever both parts are nonempty.

If $`r\ge D`$, use the $`r`$ groups in this order and the first $`r-1`$
columns. They give (1). If $`r<D`$, also use as $`T_{r+1}`$ all rows outside
the supports of the surviving columns. This group has size at least
$`(1-2r\delta)s\ge s/2`$. Now use all $`r`$ columns, with the last column
separating $`T_r`$ in the first test and $`T_1`$ in the second. The extra
group lies in the complementary class in each test. Again (1) holds,
including when $`r=1`$.

## A long path or a sparse restriction

We may assume there is no weak cycle of length at most $`k+2`$. If
there is a strong directed path on $`k+2`$ columns $`c_0,\ldots,c_{k+1}`$,
there is no weak arc $`c_i\to c_j`$ between them for $`i\ge j`$.
For each $`1\le i\le k+1`$ choose
```math
 x_i\in (G_{c_{i-1}}\cap F_{c_i})-
 \left(\bigcup_{j\lt i}F_{c_j}\ \cup\ \bigcup_{j\ge i}G_{c_j}\right).
```
Such a row exists since each excluded support costs less than
$`\epsilon s`$ rows by the absence of backward weak arcs, and the
intersection has at least $`\theta s`$ rows. The chosen rows are distinct.
Start at $`x_1`$ and successively add $`x_{i+1},c_i`$ for $`1\le i\le k`$,
truncating after $`h`$ steps. For any prefix ending at $`x_{j+1}`$, the
first supports of the columns $`c_i`$ on these rows, measured from
$`x_{j+1}`$ in the chosen largest classes, contain $`x_i`$ and only rows of
index at most $`i`$. The second supports measured from $`x_1`$ contain
$`x_{i+1}`$ and only rows of index at least $`i+1`$. The two triangular
tests give bases by recovering the rows in increasing and decreasing
order respectively.

Otherwise the strong graph is acyclic, as any longer cycle would give
such a path. Group columns by the number of vertices in a longest
strong path ending at that column. There are at most $`k+1`$ levels.
Process them in increasing order. When $`F_c`$ contains at least
$`\alpha s`$ rows that have not yet been covered, select $`c`$ and cover
$`F_c`$. There are at most $`1/\alpha`$ selections. Some set $`T`$ consisting
of the rows newly covered at a single level, or of the rows remaining
uncovered at the end, has size at least $`s/(k+2)`$.

For each column at a strictly earlier level, $`|F_c\cap T|\le\alpha s`$
by the covering rule. For every column $`c`$ at the chosen level or
later we have $`|G_c\cap T|\le\theta s/\alpha`$, since there is no
strong arc from $`c`$ to any column selected at that level. This second
case is empty if $`T`$ consists of uncovered rows. Since
$`\theta/\alpha\le\alpha`$, each column has a class missing at most
$`L_0=\lceil\alpha s\rceil`$ rows of $`T`$ in some test.

Apply the [sparse block construction](exchange-families.md#blocks-and-acyclic-graphs)
and subsequent two-graph and path arguments to the family restricted to
$`T`$. The projected rank bound holds there as on every subset of $`S`$.
The only size condition needed is
```math
 |T|\ge64k H^2L_0,\qquad H=(k^2+1)^2(3k+2).
```
It holds since $`H\le16k^5`$, $`L_0\le2\alpha s`$ and
$`|T|\ge s/(k+2)`$. This gives at least $`h`$ more moves.

For the algorithm, a shortest weak cycle can be found by ordinary graph
search. In the absence of a short weak cycle, either a strong cycle
gives the desired path or the strong graph is acyclic and longest paths
can be found in level order. The tests of $`\lfloor v(s)\rfloor\ge j`$
for integer $`j`$ use integer powers of polynomial bit length. In recursive
group applications the positive requests sum to at most one less than
the parent request, so only polynomially many calls and operations are
needed. The remaining oracle operations are the same as in the cited
family constructions.
