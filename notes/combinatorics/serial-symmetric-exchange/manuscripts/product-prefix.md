# Superlogarithmic prefixes with bounded lines and colines

Use the [prefix framework](long-prefixes.md#framework), with $`n`$ the
size of each of the two occurrence bases. Put $`P=M,\ Q=M^*`$ on their
union. Assume $`M`$ and $`M^*`$ exclude $`U_{2,q+2}`$ as a minor for an integer
$`q\ge2`$. Passing to labeled parallel copies preserves the hypothesis.
In fact the two forbidden minors of $`M`$ are simple. A minor isomorphic to
either uses at most one member of each parallel class and cannot retain
a member if another is contracted. Extra copies can therefore be deleted,
retaining one representative when necessary. The assumption holds in
particular for matroids representable over any field of size at most $`q`$.

**Theorem.** For fixed $`q`$, every such instance admits
```math
 \Omega\!\left(
   \left(\frac{\log n}{(\log\log n)^2}\right)^{\log_{3/2}2}
 \right)
```
serial symmetric exchanges, with no element used twice. There is a
deterministic polynomial-time algorithm with an independence oracle.

Here are explicit sufficient conditions, also allowing prescribed pools
of permitted rows. Fix a target $`k\ge2`$ and set
```math
 \Delta=E(k),\qquad K=128 k^2\Delta,\qquad p=\log_2(3/2)
```
using the [exchange family bound](exchange-families.md). We can make
$`k`$ moves from any permitted row set of size $`s_0`$ satisfying
```math
 \log(4\sqrt n)\ge k^p\log(4Kn/s_0).
```
With all rows permitted it suffices to have $`n\ge(4K)^{2k^p}`$.
For fixed $`q`$ this threshold is $`\exp(O(k^p\log^2 k))`$, giving the
stated bound by taking $`k`$ a sufficiently small constant times the
displayed expression.

Suppose no chain of length $`k`$ exists. At every reachable state each
unused column has fewer than $`\Delta`$ simultaneous partners among
the unused permitted rows by the exchange family bound. In the rest
of the proof this partner bound is the only use of the minor exclusions.

## A small sum of products

At the initial state restrict the rows to any nonempty set $`S`$ of $`s`$
permitted rows. Write $`F_c,G_c`$ for the initial supports on $`S`$ of
column $`c`$ in $`P,Q`$, and $`f_c,g_c`$ for their sizes. Suppose
```math
 \sum_c f_cg_c\le s^3/K.\qquad\text{(1)}
```
We show that $`k`$ moves are then possible.

Maintain a set of remaining rows $`R`$, starting with $`S`$. At a pivot
exchanging row $`x`$ with column $`b`$, discard from $`R`$ the whole current
support of $`b`$ in one test, choosing a support of size at most
$`H=s/(4k)`$. On the retained rows the supports in that test stay
unchanged for all other outside elements. Indeed the support of
$`b`$ avoids every such row $`z`$, so the two hyperplanes obtained by
omitting $`z`$ from the old and new bases coincide. The old row $`x`$,
now outside, has no support there in this test. In either test an
outside column $`c\ne b`$ also keeps its support on the retained rows
if it has zero entry at $`x`$, by its unchanged fundamental circuit.
Hence each earlier displaced row continues to have empty support
in one test on $`R`$. By symmetric exchange every remaining row always
has a simultaneous partner among the unused columns.

Initially mark each side of each column whose original size exceeds
$`H`$. If we discard the first support at a pivot, additionally mark
the second side of every column $`c`$ for which $`x\in G_c`$. Use the
symmetric update when discarding the second support. Thus on each
unmarked side of each unused column its support on $`R`$ is always the
restriction of its original support, by the preceding observations.
Crucially a single pivot can mark at most one side of any column.

With $`r`$ pivots still requested, weight a column by the product of
two factors. Its first factor is $`1`$ if marked on that side and
$`2rf_c/s`$ otherwise, and similarly for the second. We count all
original columns, even those used, continuing the same mark updates.
Each factor is at most one. Initially the sum $`W`$ of weights satisfies
```math
 W\le (4k/s)^2\sum_c f_cg_c\le s/(8\Delta).
```
Indeed even a marked first factor has $`1\le4kf_c/s`$ initially, and
similarly on the other side.

Suppose $`r>0`$ and the bound on $`W`$ holds. At least $`3s/4`$ rows
remain. At most $`W`$ columns are marked on both sides, so at most $`\Delta W\le s/8`$ rows have such an unused column as a
simultaneous partner. Thus there are at least $`s/2`$ candidate rows
$`x`$ having a simultaneous partner $`b`$ with some unmarked side.
For each candidate choose such a partner and propose discarding
that unmarked support, of size at most $`H`$.

One candidate preserves or decreases $`W`$. Indeed, choose a uniformly
random candidate. An unmarked first factor becomes marked with
probability at most $`2f_c/s`$, and similarly on the other side.
The new factor is at most the old factor minus $`2f_c/s`$ plus
the indicator of a new mark. Previously marked factors remain one.
On multiplying the two bounds the product of the two indicators
vanishes since a pivot marks just one type of side. The expected
product is therefore at most the original product for each column.
Summing and choosing a minimum by direct testing proves the invariant.
This gives the $`k`$ steps.

## Large products and a tree of row sets

At the initial state designate a simultaneous partner $`c_x`$ for
each permitted row $`x`$. For a column $`b`$ and a set $`S`$ of permitted
rows let $`I=F_b-G_b`$, $`J=G_b-F_b`$, with supports taken on $`S`$.
Then
```math
 \begin{aligned}
 |J\cap F_{c_x}|&<\Delta \quad(x\in I),\\
 |I\cap G_{c_y}|&<\Delta \quad(y\in J).
 \end{aligned}
```
Indeed after pivoting $`x,c_x`$, each $`y\in J\cap F_{c_x}`$ is a
simultaneous partner of $`b`$. In the first test on rows $`x,y`$ and
columns $`b,c_x`$ there is a unique matching, and likewise in the
second, [forcing both replacements](rank-six.md#enumeration-and-the-remaining-cycle). The other inequality is dual.

Call a list of rows triangular when, on these rows and their designated
columns in corresponding order, the first support array is upper triangular
and the second is lower triangular, with all diagonal
entries present. Its columns must be distinct, and every leading
subarray has a unique perfect matching in each test. Thus such a list
gives a permitted path from the initial state.

Construct a binary tree starting at the permitted pool. Stop at sets
of size $`s<K\sqrt n`$. At each other node the preceding argument
applies if (1) holds. Otherwise choose a column $`b`$ with
```math
 f_b g_b>s^3/(nK).
```
Use $`I,J`$ above as children. Both $`f_b,g_b`$ exceed $`s^2/(nK)\ge K`$,
so after removing fewer than $`\Delta`$ common positions their sizes
$`i,j`$ satisfy
```math
 i>K/2,\qquad j>K/2,\qquad ij>s^3/(4nK).
```
The children are disjoint proper subsets of their parent.

Put $`d(s)=\log(4Kn/s)`$ and $`D=\log(4\sqrt n)`$. Thus
$`d(i)+d(j)<3d(s)`$. For $`\alpha=1/p`$ each subtree at size $`s`$
has at least $`(D/d(s))^\alpha`$ leaves. At a leaf $`d(s)>D`$.
At an internal node the assertion follows by induction and convexity,
since
```math
 d(i)^{-\alpha}+d(j)^{-\alpha}
 \ge 2\left(\frac{d(i)+d(j)}2\right)^{-\alpha}
 \ge d(s)^{-\alpha}.
```
The size assumption at the root therefore gives at least $`k`$ leaves.
In particular the root is not a leaf.

## Combining triangular lists

For $`1\le h\le k`$ put $`m_h=4k\Delta(k+1-h)`$. At a subtree with
$`h`$ leaves, unless $`k`$ moves have already been found, construct
$`m_h`$ row-disjoint triangular lists of length $`h`$. A leaf has more than
$`K/2>m_1`$ rows, giving the singleton lists. When the two child counts
are $`h_1,h_2<k`$, aim for $`h=\min(k,h_1+h_2)`$. Each child has at
least $`m_h+4k\Delta`$ lists. By the two partner inequalities, each
list from $`I`$ fails the required first-test zeros against fewer
than $`k\Delta`$ lists from $`J`$, and each list from $`J`$ fails the
second-test zeros against fewer than $`k\Delta`$ lists from $`I`$.
While more than $`2k\Delta`$ lists remain on each side, some pair
therefore fails neither condition by counting the bad pairs.
Concatenate the pair with $`I`$ first, truncate after $`h`$ if needed,
and remove those two lists from consideration. This gives the
$`m_h`$ row-disjoint triangular lists. A list of length $`k`$ completes
the construction.

The tree has at most $`n`$ leaves. All support and partner tests take
polynomially many oracle queries in the original matroid. Whenever a
required partner bound fails, the exchange family algorithm returns
a path of the desired length. The weight comparisons have polynomial
bit length, as do $`\Delta`$ and $`K`$. The cutoff $`s<K\sqrt n`$ is
testable by squaring. No logarithms or irrational exponents used in
the analysis are needed by the algorithm. One can try all
$`2\le k\le n`$, discarding an attempt whenever an estimated bound
needed by its construction fails and retaining the longest output.
