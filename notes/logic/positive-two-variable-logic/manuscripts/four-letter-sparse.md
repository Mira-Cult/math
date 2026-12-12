# Positive separation with few changes of direction at gaps

This gives a conditional quantitative refinement of the
[order-only result](alphabet-upper.md) for [order-only preservation](../README.md#order-only-preservation).
Use the four-element Boolean alphabet $`0,a,b,1`$ with incomparable
atoms $`a,b`$. Let $`q\ge2`$, take one accepted and one rejected product
from the [segment cover](alphabet-upper.md#segment-cover) of a
monotone language of ordinary two-variable rank at most $`q`$, and
write $`F`$ for the [coloring of the cuts](alphabet-upper.md#a-constraint-at-the-cuts).

Count a nonempty lower gap at $`x`$ if $`F(x,\cdot)`$ is not
nonincreasing, and a nonempty upper gap at $`y`$ if $`F(\cdot,y)`$ is
not nonincreasing. Let $`g`$ be this total count. In particular a gap
admitting every opposite mark is never counted.

**Theorem.** These two products have a positive two-variable separator
of rank

```math
O\big((g+1)^{2/3} q^{20/3}\log^2 q\big).
```

Thus for $`g=O(q^\beta)`$, $`0\le\beta<1/2`$, we save a power
$`(1-2\beta)/3`$ over the exponent seven, up to logarithms.
The theorem does not give a power saving in the unrestricted case.

Write $`A,B`$ for the two mark strings of lengths $`m,n=O(q^4)`$.
We can assume both nonempty. A factor using at most $`j`$ letters has
length at most $`K q^j`$ for an absolute constant $`K`$. The cover also
splits each string into $`O(q)`$ factors of at most three letters, and
any factor using at most three letters splits into $`O(q)`$ factors of
at most two letters. Indeed compression retains every letter of
each recursively treated piece. A factor over fewer than the
current number of letters therefore cannot contain a whole retained
complete block. It meets only a bounded number of smaller pieces of
the next level, and the recursion has bounded depth. At the last
level use the direct run and length bounds of the cover.

## Comparing offsets

Let $`I`$ be an interval of $`t`$ consecutive lower marks. Consider
integer offsets $`h`$ with $`A_i\le B_{i+h}`$ throughout $`I`$ and with
$`F(x,x+h)`$ constant over all cuts of $`I`$, including both ends.
Call this constant the color of $`h`$. Write $`\Delta`$ for the diameter
of a chosen finite set of such offsets. We count disjoint closed
intervals each joining two opposite colors. This bounds the number
of changes in the sorted list up to a factor two by counting every
other change. Splitting into bins adds at most one disjoint pair
crossing each boundary.

The only constraint we need is the obstruction (1) of
[the cut argument](alphabet-upper.md#a-constraint-at-the-cuts).
If $`h_0,h_1`$ have colors zero and one and $`x<y`$ are cuts of $`I`$
with $`x+h_0<y+h_1`$, there are no words

```math
X\ge A[x+1..y],\qquad Y\le B[x+h_0+1..y+h_1],
 \qquad X\equiv_q Y .
```

Here the gaps may all be empty. A stretch of a diagonal is rich
on a set $`S`$ if intermediate letters in $`S`$ can be chosen between
the two labels at each position so that the result factors into
$`q`$ blocks each containing all of $`S`$. A rich stretch on the zero
diagonal and a later rich stretch on the one diagonal are forbidden
if ordered on both axes and if all intervening lower and upper
letters can respectively be raised and lowered to $`S`$. Use
identical flanks and choose the two middles independently, applying
the [middle-factor lemma](separation.md#approximating-ordinary-rank-equivalence).
In particular, when $`\Delta\le t/20`$ we can use the two eighths of
$`I`$ from one quarter to three eighths and from five eighths to
three quarters. The translated intervals are ordered as required.
All fractions of large intervals below allow rounding at their
ends. The same arguments apply with a fixed upper interval common
to all the translates by interchanging the axes and complementing
the letters, retaining the colors.

### A fixed factor of two or three letters

If the lower factor uses a chain of at most two letters, then with
arbitrary upper string the bound is

```math
O(q(1+\Delta/t)).                   \tag{1}
```

It suffices to take $`\Delta\le t/20`$, and $`t=O(q)`$ is immediate.
Call the two letters low and high. Project an upper label to high
if it admits the high letter, and low otherwise. Each admits low
somewhere on the comparison and hence throughout the union of the
overlapping translates. A binary intermediate for these projections
is a valid physical intermediate.

Discard pairs of separation greater than $`q`$. They number
$`O(1+t/q)=O(q)`$ since $`t=O(q^2)`$. If any pair remains, projected
upper high runs in translates of the central half have length less
than $`4q`$. Otherwise a stretch of that length is inside every
translate of $`I`$. Use its two end cuts on the upper axis with the
two offsets in the remaining pair. The lower length is at least
$`3q`$, so both strings can be mapped entirely to high, giving the
forbidden equivalence by the one-letter case.

By the two-eighths argument some color admits no rich binary stretch
on a fixed eighth. These comparisons have fewer than $`2q`$ mismatches
and fewer than $`2q`$ runs on either side, since otherwise alternating
choices at mismatches or one of the two strings itself gives richness.
Apply the [binary packing estimate](binary-upper.md#packing-prefixes-with-varying-lengths)
on this eighth to that color in bins of width $`M=O(q)`$ larger than
$`4q`$ and all lower run lengths. Its proof applies for any such
$`M\ge q`$. Each bin has $`O(qM/t)`$ selected offsets. The
$`O(1+t/M)`$ bins give (1). In particular the stronger bound
$`O(1+q^2/t)`$ holds when $`\Delta=O(q)`$, using just $`O(1)`$ bins
in the proof and discarding just $`O(1)`$ widely spaced pairs.

For any lower factor on at most three letters, again with arbitrary
upper string, the bound is

```math
O(q^2(1+\Delta/t)).                  \tag{2}
```

Take $`\Delta\le t/20`$. We may assume $`t`$ exceeds a sufficiently
large constant times $`q^2`$ by integrality. In a chain alphabet
some binary piece has length $`\Omega(t/q)`$ by the decomposition.
Use (1) there.

If the lower alphabet is $`\{a,b,1\}`$, the upper union of translates
uses only these letters. Fix a lower occurrence of $`1`$ in the
middle half, which exists by the binary length bound. Its translates
are upper occurrences of $`1`$. Group offsets by the binary piece of
the upper decomposition containing that translate. Each such piece
is on a chain and is contained within every relevant translate of
$`I`$ in that group by its length $`O(q^2)`$. Use the dual of (1),
which costs $`O(q)`$ per group since the span of the offsets in the
group is bounded by the piece length. There are $`O(q)`$ consecutive
groups.

If the lower alphabet is $`\{0,a,b\}`$, consider first the case of an
upper $`0`$ in the translate of the middle half by any offset. Fix that
upper position. Its preimages are lower zeros in $`I`$. Group them
by their binary pieces as before and apply (1). Otherwise all the
upper labels over the middle half are nonzero. If a lower stretch
there of length at least $`t/(100q)`$ omits $`a`$ or $`b`$, use (1) on it.
If not, every such stretch contains both atoms. On each diagonal
choose intermediates in $`\{a,b\}`$, keeping nonzero lower labels
and choosing an atom below each upper label at a lower zero.
Both separated eighths are rich. This contradicts the obstruction
for any opposite pair and proves (2).

### A cyclic estimate

For a nonempty subset $`E`$ of size $`l`$ in $`G=\mathbb Z/p\mathbb Z`$
and $`X\subseteq G`$, put $`b_t(X)=|(X+t)\setminus X|`$. We have

```math
\sum_{t\in E}\big(b_t(X)+b_{t+1}(X)\big)
 \ge c l\min(l,|X|,|G\setminus X|)                         \tag{3}
```

for an absolute $`c>0`$. Let the minimum on the right be $`z>0`$.
Minimize the sum $`B(Y)`$ over sets with both sides of size at least
$`z/8`$, breaking ties by least size. If either side has size
$`s\le l/2`$, each point of that side has at most $`s`$ translates
there. As $`b_t`$ is unchanged by complementation, this gives at least
$`s(l-s)`$ for the sum over $`E`$ alone. Otherwise every translate
with $`b_u(Y)<l/4`$ equals $`Y`$. Its intersection and union with $`Y`$
are both eligible. The function $`B`$ is submodular, since each
term counts directed edges crossing out of a set and submodularity
holds edge by edge. Both intersection and union therefore minimize
$`B`$, so minimal size forces equality. If $`B(Y)<l^2/4`$, some
$`t\in E`$ has both $`b_t(Y),b_{t+1}(Y)<l/4`$. Invariance under
consecutive shifts would make $`Y`$ empty or all of $`G`$, impossible.
This proves (3).

### Two ternary factors

Suppose the lower factor and the union of its upper translates
each use at most three letters, possibly different on the two
sides, and $`t\ge q^3/\lambda`$ for $`\lambda\ge1`$. The bound is

```math
O(\lambda^2(1+\Delta/q^2)).             \tag{4}
```

Reduce to $`\Delta\le q^2`$ and $`\lambda\le c_1 q`$ for a sufficiently
small absolute $`c_1`$, since otherwise integrality suffices. Thus we
can assume $`t`$ is a large constant times $`q^2`$ or more. Each side
then uses all its three letters.

First take a common ternary alphabet $`D`$. Up to interchanging the
axes and complementing labels it is a chain or a minimum and two
incomparable maxima. If interchanging, take the common intersection
of the translates as the new fixed interval, of length at least
$`t-q^2`$.

Keep only the endpoints of the disjoint pairs. Some color admits
no rich stretch on $`D`$ on a fixed third of the interval, by using
the first and last thirds on the opposite diagonals. On every
diagonal of this color that third contains fewer than $`3q`$ disjoint
intervals where the union of available intermediate letters in $`D`$
is $`D`$. Otherwise group three intervals per block and use one
interval to place each of the three letters, filling the rest
arbitrarily by endpoint labels.

Put $`w=\lfloor K q\rfloor+1`$. Take a window of length $`W=Cq^2`$
rounded up to a multiple of $`w`$, for a sufficiently large constant
$`C`$ depending on $`K`$. Give it margins $`4q^2`$ on either side.
There are $`\Omega(q/\lambda)`$ disjoint such enlarged windows in
the selected third. By averaging choose one window and $`R=O(\lambda)`$,
$`R\ge1`$, so that at least half of the pairs have their endpoint
of the selected color with count at most $`R`$ on the enlarged
window. Retain those pairs and call their selected endpoints good.

Partition this window and its translate by the minimum offset into
cells of length $`w`$ on the two sides, taking extra upper cells as
necessary to cover all translates. Each cell has at least two
letters. Call its set of letters its profile when there are two,
using a special symbol otherwise. On either side there are $`O(R)`$
special cells and $`O(R)`$ transitions of profiles. Indeed each
transition requires a full union on two adjacent cells. Count these
separately by parity and refer to any good diagonal on the enlarged
window.

Write $`\alpha,\gamma`$ for the two profile strings, indexing the
first cells at the minimum offset $`h_{\min}`$ correspondingly.
For each good offset $`h`$ put $`z=\lfloor(h-h_{\min})/w\rfloor`$.
At all but $`O(R)`$ lower cell indices $`i`$ we have

```math
\alpha_i=\gamma_{i+z}\quad\text{and both are nonspecial}.
                                                               \tag{5}
```

Otherwise the two cells have union $`D`$. Translating the upper cell
back by $`h`$, both fit in three consecutive lower cells around $`i`$.
Use the enlarged window at the ends and count by index modulo three.

We need two observations about the bins of $`w`$ consecutive offsets.

* Each bin contains $`O(R)`$ disjoint pairs. In fact the lower window
  has a binary factor of length $`\ell=\Omega(q^2/R)`$ by cutting
  off shortest complete blocks, keeping their last letters separate.
  A chain factor gives the assertion by the sharpened (1). For the
  only incomparable case the two lower letters are maximal in $`D`$.
  Their translates must agree exactly. Two offsets at separation
  $`p<\ell/(8q)`$ then give period $`p`$ by overlap. The repeated
  period gives rich flanks on its own alphabet, so such offsets
  cannot have opposite colors. This gives $`O(1+wq/\ell)=O(R)`$
  pairs as well.
* Either the good endpoints occupy $`O(R)`$ bins or the lower profile
  is constant except on $`O(R)`$ cells in the central three quarters
  of the window.

For the second observation let $`k`$ be the number of distinct cell
shifts $`z`$ and assume $`k`$ larger than a sufficiently large constant
times $`R`$. For a two-letter profile $`S`$ let $`f_i`$ be the indicator
of $`\alpha_i=S`$. Translate the shifts to have minimum zero and
write $`p`$ for their maximum. Then $`p\ge k-1`$. Each translated
shift $`u`$ satisfies

```math
\sum_{i=1}^{W/w-p}|f_i-f_{i+u}|=O(R).
```

Compare through the same upper cells using (5) at the minimum
shift and at that minimum plus $`u`$. Partition from the left into
blocks of $`p`$ cells, dropping the last two full blocks and the
remainder. The retained blocks cover the central three quarters
by the choice of $`C`$. On each block let $`X_j`$ be the residues with
$`f_i=1`$. For any fixed $`u`$, $`\sum_j b_u(X_j)=O(R)`$, since
wraparound is corrected by the estimate at $`p`$ and no position
is reused in those corrections. The same holds for $`b_{u+1}`$ by
the transition bound, since each nonconstant block has an internal
transition to pay for the extra cyclic one. Apply (3) to the
distinct residues of the shifts, $`l=k-1`$, to get

```math
\sum_j\min(l,|X_j|,p-|X_j|)=O(R).
```

Since $`l`$ is large compared with $`R`$, the total minority size is
$`O(R)`$. Adjacent blocks have the same majority by the estimate at
$`p`$. Applying this to all profiles proves the observation, as
there are just $`O(R)`$ special cells.

If the good endpoints occupy $`O(R)`$ bins then (4) follows by the
first observation, allowing at most one disjoint pair across each
edge of those bins. Otherwise write $`S`$ for the common profile.
By (5) the upper cells meeting any translate of the central half
also have this profile except for $`O(R)`$ cells. Indeed the central
three quarters for a single good offset suffice to cover that whole
region since the span is at most $`q^2`$.

Let $`c`$ be the omitted letter of $`D`$. If $`c`$ is maximal, fix a
lower $`c`$ in the central quarter, which exists by the binary length
bound. All its translates are upper $`c`$'s, lying in $`O(R)`$ cells.
Thus there are just $`O(R)`$ bins, up to a constant factor. For
minimal $`c`$ fix instead an upper $`c`$ in the common translates of
the central quarter and use its preimages. This leaves only the
case of a chain with missing middle letter $`c`$.

### When the middle letter is missing from the common profile

Only $`O(R^2)`$ pairs of cells on the two sides both contain the
middle letter, using lower cells meeting the central third and
upper cells meeting the image of the central half. Each such pair
allows offsets in at most three bins to align positions of its
two cells. Every opposite pair has an endpoint producing such
an alignment. Otherwise both diagonals admit assignments using
only the two extremes on the central third. Every $`w`$ consecutive
positions have a lower nonminimum and an upper nonmaximum. These
force both extremes, so we obtain rich flanks in separated parts
of the third, a contradiction. Thus at most $`O(R^2)`$ pairs cross
bin boundaries.

Let $`k_0`$ be the greatest number of remaining pairs in one bin.
If $`k_0`$ is bounded we are done. Otherwise in such a bin two good
endpoints have separation $`p\le 2w/k_0`$. On the central half, except
on $`O(R)`$ cells, the two strings on either good diagonal are
identical and use the extremes. Indeed the middle letter occurs
in only $`O(R)`$ cells on either side, and any remaining discrepancy
is a strict extreme pair. Even a single such position admits all
of $`D`$, so there are at most $`R`$ such positions on a good diagonal.

After deleting those cells the remaining consecutive stretches
in the lower string have period $`p`$. For positions $`i,i+p`$ in a
stretch, compare them to the same upper position on the two good
diagonals. Discard stretches of length at most $`2w`$. In any longer
stretch every $`p`$ consecutive letters contain both extremes, since
a constant period would violate the run bound. In all, $`O(Rw)`$
positions have been discarded.

Subdivide the central third into disjoint windows of length
$`D_0=\lceil C_0 q w/k_0\rceil`$ for a sufficiently large fixed $`C_0`$,
ignoring a terminal remainder. There are $`\Omega(k_0)`$ windows,
as $`k_0`$ may be assumed sufficiently large. In the first and last
thirds of each, take whole $`p`$-blocks in the retained stretches.
The uncovered positions in all these thirds total
$`O(Rw+(R+k_0)p)=O(Rw+w)`$. This is an arbitrarily small fraction
of $`W`$ by the choice of $`c_1`$ in $`\lambda\le c_1 q`$. Hence
$`\Omega(k_0)`$ windows have at least $`q`$ such blocks in each outer
third, using $`p\le 2w/k_0`$ and the choice of $`C_0`$.

For every retained pair in one bin and each such window, there
must be a position with both aligned labels middle on at least one
of the two diagonals. Otherwise both diagonals can use just the
extremes there, keeping the indicated lower $`p`$-blocks literally.
The resulting rich flanks are ordered since the offset difference
is at most $`w`$, smaller than the middle third of the window. Here
$`k_0\le w`$ and we take $`C_0`$ large compared with $`w/q`$.
Every occupied bin therefore uses $`\Omega(k_0)`$ pairs of cells
containing the middle letter. Each cell pair can be counted in
only three bins and in only a bounded number of windows, since
$`D_0>w`$. There are $`O(R^2/k_0)`$ occupied bins and at most $`k_0`$
pairs in each. This proves (4) on a common ternary alphabet.

### Different ternary alphabets

If the upper alphabet omits $`1`$ and the lower contains it, or
the lower omits $`0`$ and the upper contains it, no offset works.
For the remaining cases use symmetry of the atoms and duality.

* For lower $`\{0,a,b\}`$ and upper $`\{0,a,1\}`$ relabel lower $`b`$
  by $`1`$. This preserves comparisons and the length bounds by
  injectivity. Any common intermediate remains valid for the
  original strings. Apply the common-alphabet result.
* For lower $`\{0,a,1\}`$ and upper $`\{0,b,1\}`$ every compatible
  pair admits an intermediate from $`\{0,1\}`$.
* For lower $`\{0,a,b\}`$ and upper $`\{a,b,1\}`$ the same holds
  with $`\{a,b\}`$.

In the last two cases the separated-eighths argument gives a
color admitting no rich assignment on a common eighth on that
binary alphabet. A chosen binary assignment there has fewer than
$`2q`$ runs and thus a constant interval of length $`\Omega(t/q)`$.
Any opposite offset within a quarter of this interval length would
contradict the obstruction. Use lower cuts at the two ends of
the middle half of the constant interval. The corresponding upper
cuts stay in its translate, and both lengths are at least $`2q`$ by
the choice of $`c_1`$. Both strings map to the same constant.
The spacing gives $`O(1+\Delta q/t)=O(1+\lambda)`$ pairs in a
$`q^2`$-bin. This finishes (4).

## Summing changes over the table

For a lower interval $`I`$ let $`b(I)`$ be the maximum number of changes
in a sorted list of compatible offsets of constant color throughout
$`I`$. Take positive $`\alpha,\varepsilon`$ with
$`\alpha+\varepsilon<1`$. For any disjoint lower intervals $`I`$ of
length $`L=\lceil q^{3-\varepsilon}\rceil`$ we have

```math
L\sum_I b(I)
       =O(q^{7-\alpha}+q^{6+2\varepsilon}+q^{6+\varepsilon+\alpha}).
                                                               \tag{6}
```


Partition possible upper start positions into bins $`J`$ of width
$`\max(1,\lfloor L/20\rfloor)`$, ignoring starts that do not leave room for
$`L`$ letters. Write $`t_I`$ for the number of ternary pieces meeting $`I`$
and $`u_J`$ for the number meeting the union of all possible upper
intervals starting in $`J`$. Either axis has $`O(q^{1+\varepsilon})`$
bins and

```math
\sum_I(t_I-1)+\sum_J(u_J-1)=O(q)
```

by the bounded overlap of the enlarged upper intervals.

A bin pair costs $`O(q^2\min(t_I,u_J))`$ changes. Indeed use (2) on
the longest lower ternary piece within $`I`$, of length at least
$`L/t_I`$, or its dual on the longest ternary piece in the common
intersection of the upper intervals, of length at least $`0.9L/u_J`$.
The bin pairs with $`r=\max(t_I,u_J)>q^\alpha`$ therefore contribute

```math
O(L q^2 q^{1-\alpha}q^{1+\varepsilon})
                 =O(q^{7-\alpha})
```

after multiplication by $`L`$. A large lower count is paired with
the sum of upper counts, and conversely.

In each remaining pair of bins divide the offset range into $`O(r)`$
subbins of width at most $`L/(100r)`$. In each subbin remove from $`I`$
the cuts between its ternary pieces and all translates back of the
upper cuts for that subbin. Each upper cut removes at most the width
plus one positions. This removes $`O(r)`$ intervals and at least half
of $`I`$ survives. Some subinterval of length $`\Omega(L/r)`$ thus
uses fixed ternary alphabets on both sides. Applying (4) with
$`\lambda=O(rq^\varepsilon)`$ gives a cost per pair of bins of

```math
O((rq^\varepsilon)^2(r+L/q^2))=O(q^{1+\varepsilon}r^2).
```

The sum of $`r-1`$ over all pairs is $`O(q^{2+\varepsilon})`$ by the
two excess bounds. Sum using $`r^2\le1+2q^\alpha(r-1)`$, then multiply
by $`L`$, to obtain the last two terms in (6). Changes at bin
boundaries fit the same estimates.

## A local estimate using separator distances

Use the [original product table](order.md#separating-two-products)
in cut coordinates $`(x,y)=(i-1,j)`$. Write $`T`$ for its minimum
terminal cost and $`d(x,y)`$ for minimum cost to reach a vertex,
truncated at $`T`$. The distance is nondecreasing in $`y`$ and
nonincreasing in $`x`$, and is zero at $`x=m`$ or $`y=0`$.

For a horizontal side write $`H(x)`$ for the sum along that side of
$`F(x,j)[d(x,j+1)-d(x,j)]`$. For a vertical side write $`V(y)`$ for
the sum of $`F(i+1,y)[d(i,y)-d(i+1,y)]`$. For a rectangle define

```math
\Xi=H(\text{bottom})-H(\text{top})
                       +V(\text{right})-V(\text{left}).
```

This is additive under rectangular subdivisions. For the whole
table $`H(\text{bottom})=V(\text{left})=0`$. On the top every
color-one interval lies past rank $`T-1`$ by the terminal universal
move and $`F(0,0)=0`$. On the right $`d(0,n)\ge T-1`$ by the same
move, and every vertical interval tagged zero has
$`d(i+1,n)\ge T-1`$ by the terminal existential move and $`F(m,n)=1`$.
Here the exterior gaps are empty. Consequently $`T\le\Xi+3`$.

Each unit cell has value at most one. Denote the distances at
northwest, northeast, southwest, southeast by $`a',b',c',d'`$ and
the colors at northwest, southwest, southeast by $`f,j,h`$.
Direct computation gives

```math
\Xi=(j-h)(d'-a')+(h-f)(b'-a').
```

If $`f=h`$ and $`j=1-h`$, the corresponding single placement from
northwest to southwest or from southwest to southeast is forbidden,
so the needed strict southeast or northwest move is available.
If $`f=1,h=0`$ the value is nonpositive. If $`f=0,h=1`$, the pair
is incompatible. For $`j=1`$ the east move is available, and for
$`j=0`$ the north move is available. These give $`b'-a'\le1`$ or
$`b'-d'\le1`$ respectively.

Consider a rectangle in local coordinates $`0\le x\le M`$, $`0\le y\le N`$
with $`M,N>0`$. Suppose that for every cell $`(i,j)`$, $`1\le i\le M`$,
$`1\le j\le N`$, the lower gap at $`i`$ and the upper gap at $`j-1`$
are empty. Thus both strict diagonal moves are available, and the
east move is available at incompatible pairs. We claim

```math
\Xi\le O\left(\left[L(M+N)+L\sum_I b_{\rm loc}(I)\right]
                         \log^2(2M+2N)\right),               \tag{7}
```

where $`I`$ ranges through consecutive full lower blocks of length
$`L`$ and the lists for $`b_{\rm loc}(I)`$ stay in the rectangle.

For $`-M\le h\le N`$ extend $`d_h(x)=d(x,x+h)`$ by freezing it at the
entry value $`d(-h,0)`$ when $`x+h<0`$ and at the exit value $`d(N-h,N)`$
when $`x+h>N`$. These functions are nondecreasing in $`h`$ and
$`1`$-Lipschitz in $`x`$. The interval indexed by $`h<N`$ has width
$`D_h(x)=d_{h+1}(x)-d_h(x)`$. Color it by $`F(x,x+h)`$ and outside the
rectangle use the entry or exit color of that same diagonal. The
increment of total color-one width from $`x=0`$ to $`x=M`$ equals
$`\Xi`$. Indeed the horizontal intervals give the two $`H`$ terms.
At $`x=0`$ the negative offsets give $`V(\text{left})`$, since the
width at $`h=-i`$ is $`d(i-1,0)-d(i,0)`$ with color $`F(i,0)`$. At
$`x=M`$ the exiting offsets give $`V(\text{right})`$ in the same way.

Sample the rows at $`0,L,2L,\dots`$ and append $`M`$ if needed. In a
step from $`x`$ to $`x'`$, an index with $`D_h(x)>4L`$ has width greater
than one throughout the step by Lipschitz continuity. Thus whenever
its diagonal advances within the rectangle the two marks compare,
by the weak east move. Its color cannot increase. Call such an index
certified zero if its initial color is zero or certified one if its
final color is one. In both cases the color is constant throughout
the step.

Build a balanced binary tree on the consecutive indices, splitting
each nonsingleton into two as equally as possible. At a node $`J`$
we bound the increment of the sum of its color-one widths over a
given consecutive range of steps. Call a step fully active for $`J`$
if every index satisfies $`0\le x+h`$ and $`x'+h\le N`$. A step
is frozen if all its intervals are stationary outside the rectangle
and the step is partly active otherwise. Use the geometric test
$`x'+h+1\le0`$ or $`x+h\ge N`$ for a frozen index. The entry test
accounts for the right endpoint $`d_{h+1}`$ as well as $`d_h`$. In the following,
always split the inherited range at the endpoints of the globally
fully active and frozen ranges for the node.

Frozen steps contribute zero. On each fully active range use two
trimmings.

1. Discard everything through the last step with no certified one
   in $`J`$, if such a step exists. Immediately after this step
   every color-one interval has width at most $`6L`$, giving cost
   at most $`6L|J|`$ for the entire discard.
2. On what remains discard everything starting at the first step
   with no certified zero in $`J`$, if any. At its start the width
   outside color one is at most $`4L|J|`$. The total width of $`J`$
   changes by at most $`2L`$ per step since only its two endpoints
   matter. Thus this discard costs at most $`4L|J|`$ plus $`2L`$
   per discarded step.

For the remaining fully active steps, which have both certified
colors, sum the bounds for the two children. Also pass all partly
active steps to the children without trimming them. A singleton
has no remaining fully active steps after trimming, and its
increment on a partly active step is at most $`6L`$ by the
no-increase property at large width.

Here is the accounting for (7). Each index is partly active at
most twice, on entry and exit. At any fixed tree depth and fixed
time step every partly active node either contains a partly active
index or straddles an endpoint of a frozen or fully active index
range. Thus over all steps there are $`O(M+N)`$ partly active nodes
per depth, counting with multiplicity. On a full time step the
number of disjoint fully active nodes with both certified colors
is at most $`b_{\rm loc}(I)`$, since their certified indices give
compatible diagonals of constant color. On a final incomplete step
use $`M+N`$ instead. Consequently the charges of $`2L`$ per step total
$`O(L(M+N+\sum_I b_{\rm loc}(I)))`$ per depth. Indeed any node
charged on a step had a parent that was partly active or contained
both certified colors, and the root has at most $`M+1`$ steps.

Finally a node may receive several time ranges. Passing to a child
introduces only a bounded number of additional splits across all
inherited ranges at that node, since the globally fully active
times form a single interval and frozen times form an initial and
a final interval. Trimming retains one interval in each resulting
fully active range. Thus there are $`O(\log(2M+2N))`$ ranges per
node. Since the index counts sum to $`M+N`$ at each depth, all
width charges are covered by (7).

## Restricting to disjoint rectangles

Call a nonempty gap line monotone if its colors are nonincreasing.
If all
nonempty gaps are counted we can use the whole rectangle, with
$`T\le\Xi+3`$. Otherwise assume some lower gap has a monotone row.
If necessary interchange products, reverse the words and complement
the letters, transferring the coloring by
$`F'(x,y)=1-F(m-y,n-x)`$. The cut properties and obstruction remain
true. The mark estimates are preserved, as they use only the
factor-length and decomposition bounds. A positive separator in
the transformed problem gives one in the original by reversing
order, complementing predicates and negating the result.

List the monotone rows of nonempty lower gaps as $`x_1,\dots,x_k`$
in order and put $`x_0=0`$, $`x_{k+1}=m`$. At each listed row let
$`t_i\in[0,n+1]`$ be the first zero column, or $`n+1`$ if none.
Keep a running maximum $`z`$ starting at zero. At a listed row before
the first with $`t_i=n+1`$, take a rectangle only if $`t_i>z`$, with
rows $`x_{i-1}`$ through $`x_i`$ and columns $`z`$ through $`t_i`$. Then
set $`z=t_i`$. Finally at the first row with $`t_i=n+1`$, or at
$`i=k+1`$ if none, take the same rectangle with right column $`n`$,
allowing zero width.

For each ordinary rectangle its bottom has color one on the left
endpoints of all horizontal steps. Its top has color zero at these
points except when $`i=1`$, where $`H(\text{top})\le1`$. Using
$`V(\text{left})\le d(x_{i-1},z)-d(x_i,z)`$ gives

```math
d(x_i,t_i)\le d(x_{i-1},z)+\Xi+\mathbf1_{i=1}.
```

Between rectangles the distance at fixed $`z`$ only decreases.
At the final rectangle $`H(\text{bottom})`$ is still the full
difference of distances, since either the bottom is one or its
distances are zero. Also

```math
V(\text{right})\ge d(x_{i-1},n)-d(x_i,n)-1 .
```

The previous row at $`n`$ has distance at least $`T-1`$, by the
terminal moves and either $`x_{i-1}=0`$ or its zero color there.
Consequently $`T\le d(x_{i-1},z)+\Xi+2+\mathbf1_{i=1}`$.
These estimates telescope.

A monotone column between the two vertical sides, excluding the
right endpoint, is impossible when the top and bottom are both
listed rows, as it would have zero above one. There are two possible
boundary adjustments.

* If the top is at $`x_0=0`$ and such a monotone gap column occurs,
  take the first as the new right side and stop there. Its colors
  are one throughout the rectangle because the bottom is a listed
  row. Thus its vertical sum is the full difference of distances
  and the top distance there is at least $`T-1`$. The final estimate
  applies.
* If the bottom is $`m`$ and a monotone gap column occurs at or after
  $`z`$ and before $`n`$, take the last such column as the new left side.
  Its colors are zero throughout the rectangle, giving
  $`V(\text{left})=0`$. Since all bottom distances vanish, the
  final rectangle alone gives $`T\le\Xi+2`$. Discard all preceding
  rectangles.

The retained rectangles have disjoint row interiors and disjoint
column interiors. Their dimensions sum to at most $`m+n`$.
Remove the unit rows of cells for nonempty lower gaps at $`i`$ and
unit columns of cells for nonempty upper gaps at $`j-1`$ as in (7).
At most one extra monotone row and one extra monotone column per
rectangle contribute to these removals, at the bottom and left.
The total number of removed cells is $`O((g+1)(m+n))`$, so charge
them by the unit-cell estimate. The remaining rectangles have
sum of dimensions $`O((g+1)(m+n))`$. In each fixed lower strip take
the same full $`L`$-blocks across its upper strips. Their local lists
of offsets are ordered and disjoint across the upper strips, so
for a single $`I`$ the sum of their local maxima is at most $`b(I)`$.
The full $`I`$ across lower strips are disjoint.

Summing (7) and using (6) proves the bound

```math
O\left(\left[(g+1)q^{7-\varepsilon}+q^{7-\alpha}
               +q^{6+2\varepsilon}+q^{6+\varepsilon+\alpha}\right]
                                                     \log^2 q\right).
```

If $`g+1\ge q^{1/2}`$ the [general upper bound](alphabet-upper.md)
already suffices. Otherwise write $`g+1=q^\beta`$ with $`0\le\beta<1/2`$,
and take $`\alpha=(1-2\beta)/3`$, $`\varepsilon=\alpha+\beta`$.
The estimates are uniform in these parameters. In particular the
large-count bin estimate uses $`r>q^\alpha`$ and
$`r-1\ge q^\alpha/2`$ for such an integer $`r`$. This proves the theorem.
