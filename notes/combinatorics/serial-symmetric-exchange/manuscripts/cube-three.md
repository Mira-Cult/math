# Completing a matching that works on two cyclic intervals

Consider a finite matroid $`M`$ on the union of disjoint bases
```math
 A=\{x_1,\ldots,x_m\}+F,\qquad B=\{y_1,\ldots,y_m\}+V,
 \qquad |F|=|V|=3.
```
Call $`x_i,y_i`$ the marker pair at position $`i`$. Use the given cyclic
order on $`[m]`$. Write
```math
 H_S=\{y_i:i\in S\}+\{x_i:i\notin S\},\qquad \bar S=[m]-S.
```

**Theorem.** Suppose that $`H_S+F,H_{\bar S}+V`$ are bases whenever
$`S`$ is a union of at most two cyclic intervals. Then there is a
[full serial exchange](../README.md#the-open-problem).
All but at most four marker pairs are exchanged as matched. Given
the ordered matching, the hypothesis can be tested and a path found
with $`O((m+1)^4)`$ independence queries.

In particular this applies to a matching leaving three labels unused
on each side and allowing every subset of the matched pairs to be
exchanged simultaneously. We may also contract common elements and
restore the corresponding swaps separately.

For $`m\le4`$ add $`5-m`$ marker pairs, each in its own rank-one
two-element summand. Deleting these positions in the cyclic order
cannot increase the number of intervals in a subset. Hence the
padded matching still satisfies the hypothesis. Each added pair
must exchange with itself by the ranks of the summands, so deleting
these exchanges recovers the required orders and preserves the
bound on changed partners. Assume
$`m\ge5`$. We prove the result by showing that the failure of all
local exchanges would give a continuous odd map $`S^4\to S^4`$
missing a specified direction.

## The faces used

Identify subsets $`S\subseteq[m]`$ with vertices of $`[-1,1]^m`$,
positive in the coordinates of $`S`$. A vertex is admissible if its
signs have at most four changes in linear order. This is equivalent
to passing the two-interval condition on $`S`$. Indeed including the
closing comparison on the circle rounds the number of changes up
to an even number. Use every face of dimension at most four whose
vertices are all admissible. The union $`K`$ of these faces is
antipodally symmetric.

There is a continuous odd map from $`S^4`$ to $`K`$. For $`u\in S^4`$
let $`p_u(t)=\sum_{j=0}^4 u_jt^j`$. Take coordinates $`p_u(i)/\delta`$
for $`i=1,\ldots,m`$, clipped to $`[-1,1]`$, with $`\delta>0`$ sufficiently
small. To check this, suppose there were failures for $`\delta\to0`$.
Pass to a convergent subsequence of the $`u`$ and a fixed smallest
face of the cube containing each corresponding image point.
The limiting polynomial is nonzero and vanishes at the free
positions of this face, so there are at most four of them. At
any index where it is nonzero the face has its sign fixed accordingly.
Every vertex of the face is therefore realizable by a polynomial
of degree at most four. Perturb the limiting polynomial by a small
positive multiple of a polynomial interpolating the desired signs at
all its integer zeros in $`[m]`$. This preserves its signs at every
other index. The real root bound gives at most four changes, proving
admissibility and contradicting failure.

A face of dimension $`k\le4`$ is specified by $`k`$ free positions and
the fixed signs elsewhere. Multiply each fixed sign by $`(-1)^h`$
where $`h`$ counts earlier free positions. The maximum number of sign
changes over all completions is $`k`$ plus the number of changes
in this transformed list. Indeed a gap of $`s`$ free positions between
two fixed signs allows $`s`$ changes, or $`s+1`$ if the transformed
endpoints differ. An initial or final free segment contributes its
length. Thus there are $`O(m^k m^{4-k})`$ such faces, enumerable by
the free positions and the at most $`4-k`$ changes.

## Local exchanges

The complement of every admissible vertex is admissible. In
particular $`H_S+F`$ and $`H_S+V`$ are common bases of $`M,M^*`$.
Associate to each vertex the ordered pair of rank-three matroids
```math
 P_S=(M/H_S)|(F+V),\qquad Q_S=(M^*/H_S)|(F+V).
```
At $`\bar S`$ this pair becomes $`(Q_S^*,P_S^*)`$ by duality.

A face has bottom and top vertices $`S\subseteq T`$. For
$`J=T-S`$ of size $`k`$, contract the common fixed labels $`H_S\cap H_T`$
in each of $`M,M^*`$ and restrict to $`F+V+x_J+y_J`$, writing
$`x_J=\{x_i:i\in J\}`$ and similarly for $`y_J`$. We seek a path of
common bases in these two rank-$`(3+k)`$ matroids from $`F+x_J`$ to
$`V+y_J`$, each step exchanging an initial label for a target label.
It lifts to a path in the original problem. First exchange the
markers of $`S`$ by growing its cyclic intervals one at a time.
Perform the local exchanges, then finish by reversing the analogous
list for $`\bar T`$ with the two bases interchanged. Every outside
step uses the hypothesis at an admissible vertex.

Searching every face this way costs only a bounded number of oracle
calls per face, since $`k\le4`$. It remains to show there must be a
successful face. For a contradiction assume that all the searches
fail, including the single-vertex tests.

## Colors

Order $`F,V`$, and number the six bijections $`F\to V`$ from 0 to 5
in lexicographic order, with even bijections $`0,3,4`$. For a rank-three
matroid $`P`$ at a vertex let $`C(P)`$ consist of the bijections $`f`$
for which $`F-i+f(i)`$ and $`V-f(i)+i`$ are bases for every $`i\in F`$.
This set is unchanged by dualizing $`P`$.

The [local matroid checks](#checking-the-matroid-rules) give the
following rules. At each vertex the two sets $`C(P_S),C(Q_S)`$ are
disjoint, of size one or two. If one contains both parities and
the other is a singleton, retain in the former just the bijection
of parity opposite to that singleton. Otherwise retain both sets
as they are. Choose in each retained set its first even member if
available, and its first member otherwise. This gives the ordered
pair of colors $`(p,q)`$ at the vertex, with $`p\ne q`$. At the
antipodal vertex the colors are $`(q,p)`$.

On every saturated increasing chain of a face in $`K`$, the following
conditions hold.

1. At distance one or two the first color at either vertex differs
   from the second color at the other. At distance three the ordered
   pairs cannot be reverses of each other.
2. If both colors change in a step, both change parity. On three
   consecutive vertices where the first and second colors have
   opposite parities and each side keeps its parity, one side is
   constant throughout.

We need one more condition on a four-dimensional face whose bottom
and top colors are $`(p,q)`$ and $`(q,p)`$, with $`p,q`$ of the **same**
parity. Let $`r`$ be the third color of that parity. For an increasing
chain with three middle pairs $`X,Y,Z`$, consider these six patterns,
one for each side and each color $`s`$ of the other parity.

* On the first side $`Y`$ has second color $`s`$, and $`X=(r,q)`$ or $`Z=(r,p)`$.
* On the second side $`Y`$ has first color $`s`$, and $`X=(p,r)`$ or $`Z=(q,r)`$.

Here the indicated condition on $`Y`$ is required in either alternative.
At least one of the six patterns is **absent from every chain of
that face**.

## The odd map

Use the real five-dimensional space
$`E=\{v\in\mathbb R^6:\sum_i v_i=0\}`$. Assign to each vertex with
colors $`(p,q)`$ the vector $`e_p-e_q`$, writing $`e_i`$ for the coordinate
vectors. We construct an odd map $`K\to E`$ avoiding the line spanned by
```math
 w=(5,-1,-2,5,5,-12).
```
In particular this excludes zero. Triangulate each face by its
increasing chains, so the maximal simplices correspond to saturated
chains. The triangulations agree on intersections, and negation reverses
the chains.

First consider linear interpolation on a simplex. To obtain zero,
a convex combination of the vectors $`e_p-e_q`$ would give a positive
circulation on some directed cycle of colors. Indeed draw the
positive-weight edges $`p\to q`$. At each used color the incoming and
outgoing weights balance. Each successive pair of edges in a simple
directed cycle must come from vertices at distance at least three on
the chain by rule 1. The only such pairs of positions on a chain of
length four are $`03,04,14`$, a forest. Thus a cycle can only consist
of two opposite edges. Rule 1 then requires that they come from
positions 0 and 4.

To obtain a nonzero multiple of $`w`$, we can assume it positive by
passing to the antipodal simplex. The graph of positive-weight
edges must be connected on all six colors. Each component has
coordinate sum zero and no proper nonempty set of entries of $`w`$
sums to zero. Hence all five vertices of a maximal four-simplex
are needed, with five distinct edges. All even colors must occur
as first colors and all odd ones as second colors. The
[color check](#checking-the-color-argument) shows this is impossible
under rules 1 and 2.

It remains to prevent zero on a four-dimensional face with reversed
endpoint pairs. Subdivide its main diagonal at its midpoint, splitting
each maximal simplex into two. Each new simplex uses the center,
one endpoint and the three middle vertices. This leaves the boundary
triangulation unchanged. We choose a new center value $`d\in E`$.

Write $`u=e_p-e_q`$ for the bottom vector. In the three-dimensional
quotient of $`E`$ by $`\operatorname{span}(u,w)`$, the
[color check](#checking-the-color-argument) gives a vector $`t`$
outside the nonnegative cone of the three middle vectors for
every chain on this face. For opposite parities of $`p,q`$ this uses
only rules 1 and 2. For equal parities it also uses one missing
pattern, common to the entire face.

Choose $`d`$ projecting to $`-t`$. A convex combination in a new simplex
using the center with positive weight cannot land on the line
through $`w`$, since projection and division by that weight would put
$`t`$ in one of those cones. With zero weight on the center we are on
the boundary, already handled. Complementary faces are distinct as
$`m\ge5`$. Use the negative center value on the opposite face, where
the same conclusion follows by negation.

Affine interpolation now gives a continuous odd map avoiding the
line, as claimed. Composing with $`S^4\to K`$ and projecting
orthogonally off $`w`$ inside $`E`$ gives a nowhere-zero odd map
$`S^4\to\mathbb R^4`$, contradicting the Borsuk–Ulam theorem
[Borsuk, Satz II, p. 178](../references.md#a-topological-completion-argument).

## Checking the matroid rules

The [C++ program](../code/cube_three.cpp) lists the 487 rank-three
matroids on the six residual labels with $`F,V`$ bases. It tests the
basis exchange axiom by requiring that for any basis $`D`$ and $`x\in D`$
the labels unable to replace $`x`$ in $`D`$ contain no basis. Two matroids
permit a path at a vertex precisely when they permit disjoint first
and last exchanges there. Of the ordered pairs, 1854 fail this test,
using 171 different matroids. The program checks the stated sizes
and disjointness of $`C(P),C(Q)`$ on this list.

To test a proposed assignment of the 1854 states to a $`k`$-dimensional
face, $`1\le k\le3`$, the program reasons about the two local matroids
of rank $`k+3`$ separately. For each of them the assignment specifies
the basis indicator of each $`(k+3)`$-set containing exactly one label
of each marker pair and corresponding to a specified vertex. Indeed
the three residual labels must be a basis of the contraction there.
All other indicators start unknown.

For a fixed $`(k+1)`$-set $`D`$ and distinct $`a,b,c,d`$ outside it, let
$`[ab]`$ denote the basis indicator of $`D+a+b`$. Among
```math
 [ab][cd],\qquad [ac][bd],\qquad [ad][bc]
```
exactly one true product is impossible. If the first holds, contract
$`D`$ and symmetrically exchange $`a`$ with one of $`c,d`$ in the resulting
rank-two matroid. This proves the rule without representability.
The program uses a table of all completions of the six bits obeying
this rule, rejecting contradictions and filling in any statuses
forced by the currently known ones. It iterates until stable.

Every path using only sets now known to be bases in both tests is
a genuine local path. The code searches for these by starting at
$`F+x_J`$ and at each step replacing a remaining initial label by
an unused target label. A contradiction or a path suffices to
exclude the proposed assignment. In the square check, if necessary
the code also branches on an unknown indicator, repeating the
test for both values. It chooses an undecided factor in a relation
with one product true and two undecided. If the criterion for
branching fails, the case is left unresolved. No assertion requires
all retained cases to be realizable.

The checks proceed as follows.

1. Enumerate ordered endpoints of one-marker faces. Keep the 136806
   transitions left after the preceding tests without branching.
   The program verifies the distance-one part of rule 1 on the
   retained matching sets, before individual colors are chosen.
   For rule 2 it checks the stated condition on each transition
   with both colors changing. For transitions with fixed opposite
   parities it records at each endpoint which side changed. No
   state has both sides recorded.
2. For the distance-two rule, suppose the first retained set at
   the bottom meets the second at the top. Swapping the two tests
   covers the opposite possibility. Try all assignments to the
   two middle vertices for which all four edges are among the
   retained transitions. In this and the next check we may take
   representatives for the starting state under permutations of
   $`F,V`$, as the retained sets transform equivariantly. The two
   permutations multiply all matching signs by the same factor.
   In the square check we sort the singleton vertices by index
   by permuting the marker pairs. The 6065 square assignments are all excluded,
   using 1239 binary splits.
3. For the distance-three rule, suppose each retained set at the
   bottom meets the other at the top. Write the main chain of
   marker choices as $`\varnothing,1,12,123`$, abbreviating subsets
   by strings of their elements. We only label these four vertices
   and the two further vertices $`2,13`$. Thus we have two squares,
   $`\varnothing,1,2,12`$ and $`1,12,13,123`$. Require all their edges
   to be retained transitions, and impose the distance-two rule on
   every comparable pair of the six vertices two levels apart.
   Discard assignments already excluded by propagation or paths on
   either square. This leaves 21060 assignments. All are excluded
   by the three-dimensional test without branching, leaving the
   statuses at vertices $`3,23`$ initially unknown (index $`-1`$).
4. For the missing-pattern rule use individual colors, without
   symmetry reduction. Fix both endpoint states. If one side
   cannot change to $`r`$ on moving inward from either endpoint
   while the other side stays fixed, a pattern is already missing.
   For the remaining 7248 ordered endpoint choices, enumerate
   all walks of four retained transitions satisfying the distance-two
   and distance-three conditions on retained sets. There are 7866612
   walks in total. For each endpoint choice the union of the
   patterns seen on these walks omits at least one of the six.

## Checking the color argument

The [Python program](../code/cube_three_colors.py) uses only the
30 ordered pairs of distinct colors. For the connected graph check
it enumerates five-pair chains obeying rules 1 and 2, omitting
consecutive repetitions and using four starting representatives
under permutations within the parity classes. Of the 14928
connected cases none has all even first colors and all odd
second colors.

For the cone check the program works with every bottom pair $`(p,q)`$
and its reverse at the top. Pick one of the four other indices $`k`$,
preferring the opposite parity when $`p,q`$ have the same parity.
With $`j`$ ranging over the remaining three indices the map
```math
 z\longmapsto(w_k z_j-w_j z_k)_j
```
has kernel $`\operatorname{span}(e_p-e_q,w)`$ in $`E`$. Indeed, after
subtracting a multiple of $`w`$, any kernel vector is supported on
$`p,q`$ and has coordinate sum zero.

In these quotient coordinates, try integer vectors $`t`$ in
$`[-5,5]^3`$. Avoid the span of every independent pair of projected
color vectors by scalar triple products. This avoids all cones of
dimension at most two, since the projected vectors span the quotient.
For a full-dimensional cone, Cramer's rule tests membership using
only determinant signs. Consecutive repetitions in the middle
make a cone lower-dimensional, and repetition at the first or last
step would contradict the distance-three rule. It therefore suffices
to try the listed chains with no consecutive repetition.

For each bottom pair of opposite parities the code finds a vector
avoiding every cone. For each same-parity pair it does this separately
for each of the six possible missing patterns, ignoring only cones
from chains exhibiting that pattern. All $`18+12\cdot6=90`$
requirements succeed.

## Markers separated by hyperplanes

More generally assign the marker positions to points
$`a_1,\ldots,a_m\in\mathbb R^4`$ in affine general position, so every
set of at most five points is affinely independent.

**Theorem.** It suffices for $`H_S+F,H_{\bar S}+V`$ to be bases whenever
an affine function on $`\mathbb R^4`$ is strictly positive on the points
indexed by $`S`$ and strictly negative on the others. Again at most four
marker pairs need be changed. Given the matching and points, the same
$`O((m+1)^4)`$ bound on independence queries holds.

In particular, on the moment curve $`a_i=(i,i^2,i^3,i^4)`$ these are
precisely the unions of at most two cyclic intervals. For the reverse
inclusion place one root strictly between each two consecutive indices
where the desired signs change in linear order, and choose the overall
sign of the resulting polynomial.

For $`m<5`$ the same padding works, taking the extra points in general
position. Suppose $`m\ge5`$. For each nonzero affine function $`f`$ take
the cube face fixing the signs of its nonzero values $`f(a_i)`$, with
all zero positions free. At most four positions are free, and each
vertex is strictly separable by perturbing $`f`$ with a function taking
the desired signs at the free positions. Such interpolation is possible
by affine independence. Every strictly separable subset can be reached
from the empty set one position at a time through strictly separable
subsets. Perturb the separating function to have distinct values while
preserving the signs, and sweep the threshold down to zero. This gives
the outside paths for the local exchanges, including the complementary
path used for the suffix.

The union of the faces is antipodally symmetric and admits an odd map
from $`S^4`$. Use the same clipping construction with
$`f_u(z)=u_0+\sum_{j=1}^4 u_j z_j`$ for $`z\in\mathbb R^4`$.
In the limit argument the smallest face containing the clipped points
is contained in the face of the limiting function, since every index
of nonzero limiting value has its sign fixed accordingly. Thus all
the local arguments and the odd-map contradiction apply.

Finally, each face is contained in one from a function vanishing at
four positions. If there are fewer zeros, vary the function along a
linearly independent affine function vanishing at the same positions.
The points span affinely, so in one direction there is a first new
zero. All previous zeros persist and no other signs change. Repeat.
Each four-element set determines a unique hyperplane, giving at most
$`2\binom m4`$ faces with both sign choices. Enumerating their subfaces
therefore gives the stated query bound.

## Few failures in the matching

Suppose $`m\ge5`$, and the simultaneous exchange of all marker pairs
is feasible. Call $`\{S,\bar S\}`$ bad when one or both of the two
simultaneous exchanges fails. A full exchange exists if there are
at most $`m-5`$ bad pairs.

More generally, in $`\mathbf 1^\perp\subset\mathbb R^m`$ choose a
subspace $`W`$ of dimension at most $`m-5`$ containing for each bad pair
a vector with strict signs corresponding to one member. In the
given count bound, simply span one such vector per bad pair. Both
signs are required since the empty and full exchanges work, so
coordinates of each sign may be scaled to give sum zero.

Choose a five-dimensional subspace of $`W^\perp`$ containing
$`\mathbf1`$. No nonzero vector in it has one of the bad sign
patterns, even with zeros in some positions, by taking a dot product
with the corresponding vector in $`W`$. Use $`\mathbf1`$ as the first
row of a basis matrix of this five-space, interpreting the other
four rows as point coordinates. Perturb the points into general
position. A sufficiently small perturbation still excludes all bad
sign patterns, as otherwise unit vectors of coefficients of affine
functions realizing a fixed bad pattern would have a convergent
subsequence yielding a nonzero weak realization in the original
five-space. Apply the hyperplane result.

The cyclic criterion gives a different bound. For each bad pair
take $`s=|S|`$. If
```math
 \sum_{\rm bad}\frac{m}{\binom ms}
 \left(1+\frac{(s-1)(m-s-1)}2\right)<1,
```
some cyclic order works. Indeed the summand is the probability
that $`S`$ forms at most two runs in a uniformly random cyclic order.
There are $`m`$ one-run choices. For two runs choose a start and
split each of $`s,m-s`$ into two positive lengths, dividing by two
for the choice of the marked run. The complement has the same
number of runs. Now apply the union bound.

Another bound favors small failures. For each bad pair now use
$`s=\min(|S|,m-|S|)`$, put $`t=\min(5s,m)`$, and define
```math
 L_m(s)=\min\left\{\binom ts,\;2\sum_{j=0}^4\binom{t-1}j\right\}.
```
A sufficient condition is
```math
 \sum_{\rm bad}\frac{L_m(s)}{\binom ms}<1 .
```

Indeed arrange the points in successive groups of five, allowing
a shorter final group. Put every group after the first strictly
inside the simplex spanned by its predecessor, maintaining affine
general position by avoiding finitely many proper affine spans at
each choice. A strictly positive value of an affine function at a
point forces a strictly positive value at some vertex of every
earlier simplex. Thus a strictly separable set of size $`s`$ lies in
the first $`t`$ positions. On these positions it gives one of at most
$`L_m(s)`$ patterns. For the second bound in the minimum, the $`t`$
evaluation hyperplanes in the five-dimensional coefficient space
have at most $`2\sum_{j=0}^4\binom{t-1}j`$ regions. In dimension $`d`$
the analogous bound ends at $`j=d-1`$, by induction on $`t,d`$ starting
with two regions when $`t=1`$ or $`d=1`$. A new hyperplane adds at most
one region per region cut out on it by the earlier hyperplanes.
Now label the points uniformly at random and apply the union bound,
testing only the smaller member of each pair since separability is
closed under complements.

In particular, for every fixed $`k\ge1`$ some $`c_k>0`$ suffices to
allow up to $`c_k m^k`$ bad pairs if each has $`s\ge k`$. Uniformly
over $`k\le s\le m/2`$ the displayed weight is $`O_k(m^{-k})`$.
For $`k\le s<k+4`$ the numerator is bounded in terms of $`k`$ and
$`\binom ms\ge\binom mk`$. For $`s\ge k+4`$ the numerator is $`O(m^4)`$
and $`\binom ms\ge\binom m{k+4}`$. This proves the estimate,
and taking $`c_k`$ smaller than the reciprocal of its implicit
constant gives strict inequality.

## A bound uniform in the size of a failure

There is a placement giving a useful expectation at *every* size.
With $`s=\min(|S|,m-|S|)`$ as before, another sufficient condition is
```math
 \sum_{\rm bad}\frac{\pi^4(s^3+2s)}{5\binom ms}<1.
```

Choose independent uniformly random lines through the origin in
$`\mathbb R^5`$ and take $`(1,a_i)`$ to be their representatives with
first coordinate one. These points exist and are in affine general
position almost surely. Write $`N_s`$ for the number of strictly
separable $`s`$-subsets. By label symmetry and the union bound it
suffices to show $`\mathbb E N_s\le\pi^4(s^3+2s)/5`$.

Any four positions determine two opposite unit normals to their
lines. Each of the two, if ordered at random, is uniform on $`S^4`$.
For a chosen normal $`u`$, a remaining representative has positive
dot product with $`u`$ with probability $`p=1-\theta/\pi`$, where
$`\theta`$ is the angle of $`u`$ with the first coordinate vector.
Indeed, on projecting a random line to the plane of the two vectors,
the angle is uniform modulo $`\pi`$, and the two signs agree on a
fraction $`1-\theta/\pi`$ of the angles. The remaining tests are
conditionally independent. Spherical coordinates give the density
$`(3/4)\sin^3\theta`$ for the angle, so $`p`$ has density
```math
 (3\pi/4)\sin^3(\pi p)\le (3\pi^4/4)p^3 .
```

Each separated set is counted at least five times by taking such
a normal and choosing the signs at the four zero positions.
Indeed its weak inequalities define a full-dimensional pointed
cone of coefficients of affine functions. The signed evaluation
vectors span, so their sum has strictly positive dot product with
every nonzero vector of the cone. Cutting at dot product one
therefore gives a bounded four-dimensional polytope. It has at
least five vertices, each with four independent tight inequalities.

Write $`b(u)`$ for the probability of exactly $`u`$ positive tests
among the other $`m-4`$ indices at a random normal, zero outside
$`0\le u\le m-4`$. In range the density bound gives
```math
 b(u)\le \frac{3\pi^4}4\binom{m-4}u
     \int_0^1p^{u+3}(1-p)^{m-4-u}\,dp
 = \frac{3\pi^4}4
     \frac{(u+1)(u+2)(u+3)}{m(m-1)(m-2)(m-3)} .
```
The bound remains valid down to $`u=-3`$. Thus for $`s\ge1`$,
```math
 5\mathbb E N_s
 \le 2\binom m4 \sum_{j=0}^4\binom4j b(s-j)
 \le \frac{\pi^4}{16}\sum_{j=0}^4\binom4j
      (s-j+1)(s-j+2)(s-j+3)
 = \pi^4(s^3+2s),
```
as claimed.

## An index condition without a fixed matching

The same local argument gives a sufficient condition even when
different paths use different matchings. Keep $`F,V`$ fixed and write
$`X=A-F`$, $`Y=B-V`$, with $`m=|X|=|Y|\ge5`$. For an $`m`$-subset
$`U\subseteq X+Y`$ write $`\bar U=(X+Y)-U`$. Retain $`U`$ if both
$`U+F`$ and $`\bar U+F`$ can be reached as the first basis by serial
prefixes from $`A,B`$ using only labels in $`X+Y`$. Order these vertices by
```math
 U\preceq W\quad\Longleftrightarrow\quad
 U\cap X\supseteq W\cap X,\qquad U\cap Y\subseteq W\cap Y .
```

For $`U\preceq W`$, a bijection $`g:U-W\to W-U`$ gives a cube if
$`U-D+g(D)`$ is retained for every $`D\subseteq U-W`$. Form a simplicial
complex $`K(F,V)`$ by taking the chains of vertices in each such cube
of dimension at most four. Complementation reverses the order and
induces a free involution. Indeed comparable complementary vertices
would differ by $`m`$ exchanges, so no simplex contains such a pair.

**Criterion.** If there is no continuous map $`K(F,V)\to S^3`$ taking
complementary points to antipodes, then there is a full exchange.
In particular an odd map $`S^4\to K(F,V)`$ suffices by Borsuk–Ulam.

To see this, at $`U`$ contract $`U`$ in $`M,M^*`$ and restrict to $`F+V`$.
These are the same two rank-three tests as before. For a cube from
$`U`$ to $`W`$ use $`U\cap W`$ as the fixed first labels in both tests.
A successful local exchange lifts using the prefix for $`U`$ and the
reversed complementary prefix for $`\bar W`$. Thus if no full path
exists, the local rules apply on all these cubes.

The only extra point in constructing the odd map is that different
four-dimensional cubes may share the edge between their bottom and
top vertices. Subdivide this edge once if the endpoint color pairs
are reversed. Every simplex containing it comes from a cube with
these same endpoints, by the dimension bound. The missing-pattern
test used *all walks with the given endpoint states*, so its choice
of missing pattern and hence the center value works for every
such simplex simultaneously. No simplex contains two edges requiring
subdivision. The complementary edge is distinct, so we may again use
opposite values. Projection off $`w`$ and normalization now give the
asserted equivariant map to $`S^3`$ in the absence of a full exchange.

## A certificate over the two-element field

Take any finite collection of the cubes in $`K(F,V)`$ closed under
complementation, including their subfaces. Work in their triangulated
union with simplicial chains over $`\mathbb F_2`$. Write $`\tau`$ for
complementation. It suffices to find chains $`D_i`$ of dimensions
$`i=0,1,2,3,4`$ satisfying
```math
 |D_0|\equiv1\pmod2,\qquad
 \partial D_i=D_{i-1}+\tau D_{i-1}\quad(1\le i\le4).
```
This is a linear system. Given the cubes and witnessing paths for
their vertices, both checking the certificate and finding a full
exchange are polynomial in the data and rank.

Indeed if none of the local searches succeeded, the preceding
construction would give an odd map to $`S^3`$ on this union.
The chain conditions persist under barycentric subdivision by
replacing each simplex by the sum of its top-dimensional pieces,
as interior facets cancel. After sufficiently many such subdivisions,
label every vertex by the signed index of a largest absolute coordinate
of its image in $`S^3\subset\mathbb R^4`$, breaking ties by least
index. Complementary vertices have opposite labels. No edge has
opposite labels since the map is uniformly continuous, the mesh
tends to zero, and a largest absolute coordinate is at least $`1/2`$.

Call a simplex alternating if its labels have distinct absolute
values and alternating signs in increasing order of absolute value.
On any simplex of positive dimension, the parity of the number of
alternating facets beginning with a positive sign equals the indicator
that the simplex itself is alternating. With repeated labels, facets
that could qualify occur in identical pairs. With distinct absolute
values and a repeated consecutive sign, deleting one or the other
of that equal-sign pair gives the only possible qualifying facets
and both have the same sign sequence. On an alternating simplex
exactly one endpoint deletion qualifies.

Consequently the parity of the alternating count on $`D_i`$ equals
the count beginning positive on $`\partial D_i`$, hence the parity
of the alternating count on $`D_{i-1}`$, by the chain condition and
sign reversal. It must be odd all the way to $`D_4`$, impossible with
only four absolute labels.

## Choosing the two sides independently

Here is an application of the index condition in which no
partners need be specified. It uses prefixes only near the middle,
so for $`m\ge10`$ it needs no prefix of length $`m`$. Keep $`X,Y,F,V`$, $`m\ge5`$
and the order on $`m`$-subsets as in that condition. Call $`U`$
reachable if some serial prefix using only $`X+Y`$ gives $`U+F`$
as first basis. Thus retention requires reachability of $`U`$
and $`\bar U`$.

Assign vectors $`a_z\in\mathbb R^5`$ to $`z\in X+Y`$, and also
choose $`c\in\mathbb R^5`$. Require general position in the following
sense. The differences $`a_i-a_j`$ belonging to any forest in the
disjoint union of the two complete graphs on $`X,Y`$, optionally together with $`c`$, are
independent whenever there are at most five vectors in all.
Such choices exist, since for any fixed forest its differences
can be assigned freely, so only finitely many proper algebraic
conditions must be avoided.

In a direction $`u\in S^4`$, order $`X`$ and $`Y`$ separately by
decreasing scores $`u\cdot a_z`$. At rank $`r`$ select the top
$`m-r`$ elements of $`X`$ and the top $`r`$ of $`Y`$. Call the rank
blocked if either selection cuts through a tie.

**Theorem.** In every direction with strict scores within both
lists and $`c\cdot u\ne0`$, take the selected set $`W`$ at rank
$`\lceil m/2\rceil`$ if $`c\cdot u>0`$ and $`\lfloor m/2\rfloor`$
otherwise. If every $`m`$-set $`U\subset X+Y`$ with $`|U-W|\le4`$
is reachable for every such $`W`$, there is a full exchange.

In fact we give a weaker test. Consider the arrangement on $`S^4`$
of all score comparisons within the two lists and the sign of
$`c\cdot u`$. Its relatively open faces specify two weak orders
and this sign. At a face $`C`$ choose a rank $`r_C`$ by the following rule.

* With positive sign take the smallest unblocked rank at least
  $`m/2`$. With negative sign take the largest unblocked rank at
  most $`m/2`$.
* With zero sign choose one of these rules on $`C`$ and the other
  on $`-C`$.

Let $`U_C`$ be the corresponding selection, so $`U_{-C}=\bar U_C`$.
It suffices that these selections be reachable and that the following
local tests hold. In each maximal flag of faces, order the distinct
selections by increasing rank. They form a chain under $`\preceq`$.
Match the elements removed from $`X`$ to those added from $`Y`$ at
each consecutive change in that chain, in any suitable bijection.
Require that some such matching for this flag gives bases
$`U+F,\bar U+V,\bar U+F,U+V`$ at every partial choice starting
at the bottom selection.

To verify the assertions, a strict chamber refining the flag
orders both lists consistently with every unblocked choice in
the flag. Hence their selections form a chain. A tie of length
$`k`$ blocks at most $`k-1`$ ranks and requires $`k-1`$ independent
equalities, using a tree on its elements. By general position
at most four ranks are blocked, or three if $`c\cdot u=0`$.
Ranks blocked anywhere in the flag are blocked at its smallest
face. If that face has nonzero sign then all choices are on the
same side of $`m/2`$, with rank spread at most four. Otherwise the
spread is at most three plus one, counting the possible gap between
two consecutive unblocked ranks across the center.

Thus the local test uses at most four pairs. Every partial choice
is retained. From the bottom prefix follow the indicated pairs of
that choice. From the prefix reaching the complement of the top,
follow the remaining pairs to reach the complementary choice.
Both are serial by the local tests. It follows that each flag maps
to a simplex of $`K(F,V)`$. The arrangement faces give a cellulation
of $`S^4`$, since the defining linear forms span and hence their
closed sign cones are pointed. Subdivide by face flags, using
antipodal interior points on opposite faces. The vertex assignment
$`C\mapsto U_C`$ extends simplicially to an odd map $`S^4\to K(F,V)`$,
so the index condition applies.

The strict chamber selection $`W`$ is on the chain of its flag.
All partial choices in the local test have distance at most four
from it. Their complements are within the same distance of the
opposite chamber selection $`\bar W`$. Thus all four required
bases are present under the theorem's hypothesis. The weaker
test uses $`O(m^8)`$ flags. Indeed there are $`O(m^2)`$ hyperplanes,
and a maximal flag can be specified by four successively independent
hyperplanes cutting out the nested linear spans, then one of two
orientations on the smallest line and one of two sides at each
increase in dimension. Each step determines a unique incident
face since the old face lies in a hyperplane of the new span.
With witness prefixes supplied this gives $`O(m^9)`$ independence
queries including verification and the local searches for a full
exchange.

## An auxiliary matroid on the markers

Keep $`A=X+F`$, $`B=Y+V`$, where $`|X|=|Y|=m`$ and $`|F|=|V|=3`$.
Call a matroid identically self-dual if the complement of every
basis is a basis, with no relabeling.

**Theorem.** Suppose there is an identically self-dual matroid $`H`$
on $`X+Y`$, with basis $`X`$, such that $`U+F`$ and $`U+V`$ are bases of
$`M`$ for every basis $`U`$ of $`H`$. Then $`A,B`$ admit a full serial
exchange. In particular this applies when $`(M/F)|(X+Y)`$ is
identically self-dual and every one of its bases is also a basis
of $`(M/V)|(X+Y)`$.

The all-subsets matching condition is the special case where $`H`$
is the direct sum of the two-element rank-one matroids on the pairs.
We use no base-orderability assumption on $`H`$.

### Chains of bases

For a matroid $`N`$ on a disjoint union $`X+Y`$, with $`X`$ a basis
of size $`n`$ and $`Y`$ spanning, order the bases by
```math
 U\preceq W\quad\Longleftrightarrow\quad
 U\cap X\supseteq W\cap X,\qquad U\cap Y\subseteq W\cap Y .
```
The level of $`U`$ is $`|U\cap Y|`$. Use reduced simplicial homology
over $`\mathbb F_2`$ throughout, with the empty complex in dimension
$`-1`$. A collection of bases gives the simplicial complex of its chains.

**Lemma.** The complex on levels $`1,\ldots,n`$ has zero reduced
homology in dimensions below $`n-1`$. If $`Y`$ is also a basis then
the complex on levels $`a,\ldots,b`$, for $`1\le a\le b\le n-1`$,
has zero reduced homology below $`b-a`$.

We recall two elementary chain facts. On adjoining a vertex with its
star, the relative chains of the enlarged complex modulo the old one
are the reduced chains of the link shifted up one degree, by removing
the vertex. If several pairwise nonadjacent vertices are added this
gives a direct sum. Also, if two complexes have zero reduced homology
below $`s,t`$ respectively, their join has zero reduced homology below
$`s+t+1`$. Indeed its reduced chains are the tensor product of the
reduced chain complexes shifted up one degree. Over a field each
chain complex splits into homology representatives and two-term
complexes joined by isomorphisms, and the latter give contractible
tensor summands.

For the first assertion induct on the size of the ground set.
When $`Y`$ is a basis the complex is a cone with maximum $`Y`$, with
the assertion vacuous for $`n=0`$. Otherwise choose $`y\in Y`$ with
$`Y-y`$ spanning. Start with the complex for $`N\setminus y`$.
Add the vertices $`U`$ containing $`y`$ in decreasing order of level
$`j`$. The link at addition is the join of the upper and lower
intervals then present.

* The upper part is the first problem for $`N/(U\cap Y)`$ on
  the basis $`U\cap X`$ and spanning set $`Y-U`$, restricting to
  their union. Its rank is $`n-j`$.
* The lower part consists of noninitial bases below $`U`$ avoiding
  $`y`$. Contract $`U\cap X`$ and restrict to $`(X-U)+(U\cap Y)`$.
  This gives a matroid with two complementary bases of size $`j`$.
  Take the dual and contract $`y`$. Now $`(U\cap Y)-y`$ is a basis,
  and $`X-U`$ spans, so this is the first problem of rank $`j-1`$.
  Indeed a lower basis changes $`(X-U)`$ by removing some rows and
  adding some labels of $`(U\cap Y)-y`$. The complementary dual
  basis makes precisely the reverse substitutions, preserving the
  order by inclusion of the two sets of changes.

The link therefore has zero reduced homology below
$`(n-j-1)+(j-2)+1=n-2`$. The relative chain observation proves the
first assertion by the exact sequence for a pair.

For the second assertion begin with levels $`1,\ldots,n-1`$
and induct on $`n`$, the case $`n=1`$ vacuous. Fix $`y\in Y`$.
The subcomplex avoiding $`y`$ is the first problem of rank $`n-1`$
on $`N^*/y`$, with basis $`Y-y`$ and spanning set $`X`$, as in the
lower-part argument. Add the other vertices as before. The lower
part of the link is unchanged, while the upper part now omits
its maximum and is the proper interval problem of rank $`n-j`$.
Its vanishing range drops by one by induction, so the links vanish
below $`n-3`$ and the complex vanishes below $`n-2`$.

Finally delete unwanted extreme levels one at a time. In a current
range $`[a,b]`$ with $`a<b`$, the link of a vertex in either extreme
level is a consecutive range of $`b-a`$ levels in a smaller
complementary-bases problem. For the bottom level contract the
selected $`Y`$ labels and restrict as in the upper-part argument.
For the top level contract the retained $`X`$ labels and restrict
as in the lower-part argument, without dualizing. Thus by induction
on the ambient rank the link vanishes below $`b-a-1`$. Distinct
vertices deleted at once are nonadjacent. The relative chain
observation and exact sequence show that deletion preserves
vanishing below $`b-a-1`$. This completes the lemma.

### Applying the local rules

Pad with independent pairs if needed to take $`m`$ even and at least
six, using the same direct sums on $`M,H`$ and deleting those swaps
at the end. Every basis $`U`$ of $`H`$ is retained in the sense of the
index condition. Indeed ordinary basis exchange from $`X`$ to $`U`$
in $`H`$ moves exactly the differences, and each step lifts since
the complement remains a basis of $`H`$. Apply the same argument
to the complement of $`U`$.

Take the complex of chains of bases of $`H`$ on the five levels
$`m/2-2,\ldots,m/2+2`$. Complementation $`\tau`$ reverses the order
and acts freely. For the chain certificate, start with a vertex
$`D_0`$. Given $`D_{i-1}`$, the chain $`D_{i-1}+\tau D_{i-1}`$ is a
reduced cycle, by induction and $`\tau^2=1`$. By the lemma it bounds
an $`i`$-chain $`D_i`$ for $`1\le i\le4`$. Hence there is no odd map
from this complex to $`S^3`$.

We must check why the local rules apply on this larger complex.
Each chain extends to one meeting all five levels by ordinary basis
exchange between comparable bases, using $`X,Y`$ as endpoints.
For any comparable $`U\preceq W`$, the interval in the full poset is
the same problem for the minor of $`H`$ contracting $`U\cap W`$ and
restricting to $`(U-W)+(W-U)`$, with the latter two parts complementary
bases. Its rank is their level difference. As in the index condition,
any successful local search lifts by using the prefix for $`U`$ and
the complementary prefix for $`\bar W`$. Suppose all searches fail.

Distance one is unchanged. At distance two the interval contains
a square with those endpoints, by symmetric exchange in its rank-two
minor. At distance three we will find a three-step chain on which the
first two and the last two moves commute separately. Thus the interval
supplies the six vertices used in the adjacent-square check. All
distance-two tests on these vertices hold by the rank-two argument,
whether or not they use one of the indicated squares.

To find the chain, denote the initial and final marker triples of
the rank-three minor by $`I,J`$. Draw a red edge $`xy`$ for
$`x\in I,y\in J`$ if $`I-x+y`$ is a basis, and a blue one if
$`J-y+x`$ is a basis. Choose an edge of both colors as the second
move, by symmetric exchange. On the remaining two rows and two
columns each color has a perfect matching. Indeed contracting the
chosen row leaves the other rows and the other columns as bases
of rank two, giving the red matching by symmetric exchange, and
contracting the chosen column gives the blue matching.

We want a red first move and a disjoint blue last move in this
remaining square. If none exist, the red matching has neither of
its edges blue, so blue uses the opposite matching, and similarly
red has no further edge. Every remaining row must therefore have
a two-colored edge to the original chosen column, by symmetric
exchange. Likewise each remaining column has a two-colored edge
to the original chosen row. Change the second move to pair this
row with one of the other columns. Use a red first move on the
third column from the original red matching, and pair the remaining
row with the original chosen column for the blue last move.
The colors give exactly the desired adjacent squares.

The distance-three rule concerns only the endpoints, so it now
holds on *every* chain through this interval. The remaining rules
use only individual transitions and the tests at distances two
and three. In particular the missing-pattern test is common to
all chains with the given endpoints. Thus the same odd-map
construction, subdividing a reversed endpoint edge once for all
simplices containing it, gives an odd map to $`S^3`$ in the absence
of a full exchange. This contradicts the chain certificate and
proves the theorem.

### Finding the exchange with an oracle for the auxiliary matroid

Given independence oracles for $`M,H`$ under the theorem's hypotheses,
the full exchange can be found in deterministic polynomial time,
using $`O((m+1)^9)`$ independence queries. We need only
$`O((m+1)^8)`$ intervals of bounded length in the poset of bases of
$`H`$. As before we may first pad to $`m\ge6`$.

Assign points $`a_z\in\mathbb R^5`$ to the $`2m`$ markers so the
differences along every forest of at most five edges are independent.
Number the markers $`1,\ldots,2m`$ and use
```math
 a_i=(D^i,D^{2i},D^{3i},D^{4i},D^{5i}),\qquad D=4096.
```
For a forest of $`h`$ edges expand the determinant on the first $`h`$
coordinates of the edge differences, choosing one endpoint per
edge, then expanding each determinant by permutations. Selections
repeating a marker give zero and may be dropped. A selection of
distinct endpoints omits exactly one vertex of each nontrivial
component. For any such omissions it is unique, by rooting at the
omitted vertices and selecting the child endpoint of each edge.
The unique largest power of $`D`$ comes from omitting the least
index in each component and pairing the selected indices in
increasing order with the powers $`1,\ldots,h`$. Indeed this choice
maximizes each ordered index and a swap of inverted powers strictly
increases the exponent sum. This term cannot cancel since there
are at most $`2^h h!\le3840`$ terms. The coordinates have $`O(m)`$ bits.

Order the markers by the scores $`u\cdot a_z`$ for $`u\in S^4`$.
The faces of the comparison arrangement specify weak orders.
Take a tree in each tied block at a face. These trees have at
most four edges altogether, since any five differences would
span and could not all be orthogonal to $`u`$. Hence if the
nonsingleton blocks have sizes $`h_i`$, then $`\sum_i(h_i-1)\le4`$.
There are at most
```math
 \prod_i h_i!\,2^{h_i-1}\le 5!\,2^4=1920
```
incident faces of higher dimension, since the blocks can only be
refined. The arrangement spans and can be subdivided by face flags
as in the [score criterion](#choosing-the-two-sides-independently).
There are $`O(m^8)`$ maximal flags, enumerable in polynomial time.
For example take an ordered sequence of four independent normals
cutting out the nested linear spans. Starting on the smallest
line, at each enlargement perturb infinitesimally to either side,
using the first nonzero term for each comparison. This lists the
flags for those spans using just rational linear algebra in fixed
dimension.

Assign to each chamber the greedy maximum-weight basis of $`H`$ for
its strict score order. The maximum is unique since the basis
attains the rank of every initial segment and the successive score
gaps are positive. The opposite chamber gets the complement by
identical self-duality. All chambers incident to one face give
bases at distance at most four from one another, where distance is
$`|U-W|`$. Indeed the count chosen in each tie block is fixed by the
ranks of the preceding blocks and their union with it. Only the
choices within tied blocks can differ.

Assign bases to the other faces in order of decreasing dimension.
For each antipodal pair of faces choose at one a common lower bound
of the bases already assigned to its incident higher-dimensional
faces, and at the other its complement, a common upper bound.
For the lower bound take the union $`I`$ of their $`X`$-parts, adjoin
a maximal independent extension from the intersection $`J`$ of
their $`Y`$-parts, then complete using $`X`$. This works since $`X`$ is
a basis. If $`U`$ is any incident chamber basis the distance to $`U`$
is at most
```math
 |I-U|+|(U\cap Y)-J| .
```
Indeed $`I+J`$ has rank at least $`m-|(U\cap Y)-J|`$, so at most
$`|(U\cap Y)-J|`$ further $`X`$ labels are needed. The displayed
bound is at most twice the sum of the distances to $`U`$ from the
already assigned incident bases. Consequently all distances from
a face assignment to incident chamber assignments are bounded by
an absolute constant. At codimension $`j`$ one can use
$`b_0=0`$, $`b_j=3840(b_{j-1}+4)`$ by the triangle inequality,
with the same bound at the opposite face.

Every flag now gives a chain of bases, since each assigned basis
is comparable to all earlier assignments on that flag. The
simplicial map is equivariant for the antipodal and complement
actions. Take the union $`K`$ of the order complexes of the full
intervals between the extreme bases of these chains, one interval
per maximal flag. Every interval has length at most $`2b_4`$ and
is closed under taking subintervals. The union is invariant under
complementation $`\tau`$.

There is a [chain certificate](#a-certificate-over-the-two-element-field)
on $`K`$. To see this, take five independent comparison forms as
coordinates $`t_1,\ldots,t_5`$. For $`0\le i\le4`$ use the hemisphere
on $`S^4`$ given by $`t_{i+2}=\cdots=t_5=0`$ and $`t_{i+1}\ge0`$.
These are subcomplexes of the subdivision by flags. Send the sum
of the top-dimensional simplices of each hemisphere through the
simplicial chain map, sending degenerate simplices to zero.
The initial hemisphere is one point and each later one has
boundary the previous hemisphere and its antipode. Thus the
images satisfy the certificate equations.

Restrict now to simplices of span at most four, where span means
the level difference of the extreme vertices. Write $`K_d`$ for
the subcomplex with span at most $`d`$. For $`d\ge5`$ the relative
chains of $`(K_d,K_{d-1})`$ split over comparable endpoints at
distance $`d`$ whose edge lies in $`K`$. Each summand is the reduced chain complex of
the open interval shifted up two degrees. Indeed the chains in
that summand contain both endpoints, whose deletion vanishes in
the quotient, and every chain between those endpoints is available.
By the lemma for the rank-$`d`$ minor on their differences this
relative homology vanishes in degrees below $`d`$.

A certificate $`D_i`$ on $`K_d`$ descends to $`K_{d-1}`$. Keep
$`D'_0=D_0`$ and put $`E_1=0`$. For $`i=1,\ldots,4`$ in turn, the chain
$`D_i+(1+\tau)E_i`$ has boundary $`(1+\tau)D'_{i-1}`$, since
$`(1+\tau)^2=0`$. It is therefore a relative cycle. Choose
$`E_{i+1}`$ so that
```math
 D'_i=D_i+(1+\tau)E_i+\partial E_{i+1}
```
belongs to $`K_{d-1}`$, possible by the vanishing just proved.
These chains give the new certificate. Descending to $`K_4`$
proves the obstruction there.

Search locally for every comparable pair of span at most four
in each of the listed intervals, including equal endpoints.
All subintervals needed for the local rules are available,
including the adjacent squares. Each simplex extends to a
saturated chain between its endpoints. Thus if every search
failed the same odd map would exist on $`K_4`$, contradicting
the certificate. Once a search succeeds, construct the two
outside paths by ordinary basis exchange in $`H`$.

Each interval is enumerable with boundedly many queries since
only boundedly many labels vary. Each face assignment takes
$`O(m)`$ queries, each local search boundedly many, and the two
outside paths need only $`O(m^2)`$ queries. No chain computation
is required to find the exchange. This proves the complexity
bound under the promise, without testing the promise itself.

### A connected binary family without a two-interval matching

Here are 3-connected binary examples of unbounded rank. In fact
no choice of three omitted labels on each side yields the
two-interval hypothesis. Work over $`\mathbb F_2`$ with even $`m\ge10`$.
Let $`D=I_m+\mathbf1\mathbf1^T`$, $`a=e_1+e_2+e_3`$,
$`u=Da`$ and $`v=e_1+e_2+e_4+e_5`$. Set
```math
 W=\begin{pmatrix}u^T\\v^T\\(u+v)^T\end{pmatrix},\qquad
 L=a\mathbf1_3^T,\qquad
 G=\begin{pmatrix}D&L\\W&I_3\end{pmatrix}.
```
Use $`[I_{m+3}\mid G]`$ with row labels $`X,F`$ and column labels
$`Y,V`$. Since $`LW=0`$ and $`D^2=I_m`$, $`G`$ is invertible.
Contracting either $`F`$ or $`V`$ gives on $`X+Y`$ the same matrix
$`[I_m\mid D]`$. For $`V`$ use the quotient map
$`(z,t)\mapsto z+Lt`$. This marker matroid is identically self-dual
since $`DD^T=I_m`$, so the theorem applies.

Any matching after three omissions on each side has at least
$`m-6`$ pairs $`x_i,y_j`$. If all single-pair exchanges work then
each such pair has $`i\ne j`$. Two such pairs $`x_i,y_j`$ and
$`x_p,y_q`$ can work together only if $`i=q`$ or $`p=j`$, since otherwise
the corresponding two by two submatrix of $`D`$ consists of ones.
Each pair can therefore work with at most two other such pairs,
which excludes the two-interval criterion.

Nor can the residual triples $`F,V`$ simply be exchanged first.
Modulo $`X`$ the corresponding three pairs are parallel, forcing
the identity matching. Modulo $`Y`$ the two bases are represented
by $`[I_3\mid I_3+(WDa)\mathbf1_3^T]`$, by eliminating the
marker columns. Here $`WDa=(1,0,1)^T`$. The second block is its own
inverse and has only one nonzero diagonal entry. Thus the first
and last moves of an identity matching would both need this same
entry. Reversal rules out exchanging $`F,V`$ last as well.

To check 3-connectivity, first consider the marker minor. In the
pair $`x_i,y_i`$ the columns sum to $`\mathbf1`$. If both sides of
a cut contain a whole such pair, the connectivity is two plus
the number of split pairs. Indeed each side spans $`\mathbf1`$
and the unit vectors for all indices it meets. If just one side
contains a whole pair, it spans the matroid and the other is
independent, since it misses at least one index. If every pair is
split each rank is at least $`m-1`$ by the rank-one change from the
identity. This proves the claim in the minor and handles cuts with
at least two markers on each side in the original matroid.

Write $`Z=F+V`$. On $`Z`$ the primal rank is four, with no circuit
of size at most three since the columns are distinct and all have
odd sum in the last three coordinates. In the dual the rank is five,
and $`Z`$ is a circuit, by $`[G^T\mid I_{m+3}]`$ and the unique
dependence among the rows of $`W`$. Every subset of $`Z`$ of size
at least two therefore has connectivity at least two. No marker
belongs to the span of $`Z`$ in either matroid. Projecting away the
last three coordinates, the marker columns are units or their
complements, whereas the image of $`Z`$ spans $`\langle a\rangle`$
or $`\langle u,v\rangle`$ respectively, containing none of these.
Thus adding one marker to a subset of $`Z`$ increases its connectivity
by one. These checks also exclude loops and coloops.

The examples are nonregular and have branch-width at least four.
Contract $`X-x_1`$. In coordinates indexed by $`x_1,F`$, write the
unit vectors as $`e,f_1,f_2,f_3`$. After deleting repetitions we
obtain the eleven points
```math
 e+z\quad(z\in\langle f_1,f_2,f_3\rangle,\ |z|\le2),
 \qquad f_1,f_2,f_3,f_2+f_3 ,
```
where $`|z|`$ denotes Hamming weight. Indeed the columns of $`W`$ after
the first include all four even-weight vectors, and its first column
is $`f_2+f_3`$. Contracting $`f_1`$ and simplifying gives the Fano plane.
The eleven points cannot be covered by two hyperplanes. Such a union
would have exactly eleven nonzero points, missing a coset of a
two-dimensional subspace. But the four missing points sum to a
vector with first coordinate one. In any branch decomposition on
eleven leaves some cut has at least four leaves on each side
(root at a leaf and take a deepest subtree of size at least four).
Both ranks are then at least three by size and one is four by the
hyperplane test. Thus this minor has branch-width at least four.
The same minor also excludes splitness. It is connected since
two nonspanning sets cannot cover it, and the triangles
$`\{e,f_i,e+f_i\}`$ for $`i=1,2`$ require distinct capacity-two
hyperedges with a common point, contrary to
[BS, Proposition 5 and (H1)](../references.md#prescribed-and-composite-exchanges)
at rank four, as in the [split-minor test](signed.md).

### A sufficient condition using only two-step intervals

More generally, for $`m\ge5`$ take a family of retained vertices closed under
complementation. Suppose that between every comparable pair two
levels apart the family contains a square with those endpoints.
Consider its complex generated by chains on five consecutive
levels (allowing different such ranges). If the complex supports
the chain certificate then there is a full exchange.

Indeed the only point still to check is the existence of the
adjacent squares in a three-step interval with a saturated chain.
Index its changing rows and columns by $`1,2,3`$ each. Mark the cell
$`ij`$ red if the corresponding first move leads to a vertex of the
family, and blue if the corresponding last move comes from one.
Each red cell has a blue matching in the complementary two by two
square and conversely, by the assumed distance-two property.

There must be a cell of both colors. Otherwise after relabeling
take $`11`$ red, $`22,33`$ blue. The matching condition at $`22,33`$
forces $`13,31,12,21`$ red. But $`13`$ now has no blue matching as
both available cells in column one are red.

Use a two-colored cell as the middle move. If a red first move
and a disjoint blue last move can be found in the remaining
square, we are done. Otherwise the two colors there must be
disjoint perfect matchings. Relabel so $`11`$ is the middle move,
$`22,33`$ are red and $`23,32`$ are blue. The matching condition at
these four cells forces $`12,13,21,31`$ all to be two-colored.
Then $`33,12,21`$ work as the three moves in order. This gives the
required adjacent squares, so the same chain-color proof applies.

## A reversible list when the remaining six elements have rank at most four

Let $`Z=F+V`$ and retain the partition $`A=X+F`$, $`B=Y+V`$,
$`|F|=|V|=3`$, without a lower bound on $`m=|X|=|Y|`$.
Suppose
```math
 \min\{r_M(Z),r_{M^*}(Z)\}\le4.
```
If a list of $`m`$ distinct marker exchanges is a serial prefix
from $`A,B`$ both in the given order and in reverse order, there is
a full exchange. The same marker order works, with either an
insertion of the residual exchanges at a single cut or replacement
of a single marker step by a local exchange of length four.
The search takes $`O(m+1)`$ independence queries given the list.

In fact it suffices that some vertex and its complement be connected
in the undirected graph of retained marker sets, joining comparable
vertices differing by one exchange. For the list assertion, the
sets along the forward path are retained since the reversed list
reaches their complements. The same forward and reverse prefixes
then supply the outside steps in any successful local search.

By duality suppose $`N=M|Z`$ has rank at most four. At each retained
vertex $`U`$ write
```math
 P_U=(M/U)|Z,\qquad Q_U=(M^*/U)|Z .
```
Then $`P_U`$ and $`Q_U^*=P_{\bar U}`$ are both rank-three quotients
of $`N`$. In particular, for either quotient $`P`$,
```math
 r_P(S+e)>r_P(S)\quad\Longrightarrow\quad r_N(S+e)>r_N(S)
 \qquad(S\subseteq Z,\ e\in Z-S),
```
by submodularity. If $`N`$ has rank three, both quotients equal
$`N`$, and a local exchange already exists at the vertex by ordinary
rank-three exchange for the complementary bases $`F,V`$.

For rank four the following additional check in
[the local program](../code/cube_three.cpp) suffices. For each
possible $`N`$ there is one bijection $`F\to V`$ that belongs to the
union of the two **retained sets** of bijections of every nonserial
state $`(P,Q)`$ for which $`P,Q^*`$ pass the displayed quotient test
with $`N`$. This concerns the sets before the individual colors
are chosen.

Indeed enumerate $`N`$ by its dual of rank two, specified by the
loops and the partition of nonloops into parallel classes. The
function `residual_four` gives loops label zero and numbers positive
classes in order of first appearance. The dual rank of a subset
is its number of positive classes capped at two. Requiring both
$`F,V`$ independent in $`N`$ leaves 442 restrictions. The program
obtains ranks in each rank-three matroid by taking the largest
intersection size with a basis. It filters the 1854 nonserial
states by the two quotient tests, then intersects their unions
of retained sets, checking nonemptiness. There are 132 restrictions
admitting any such states and 546 incidences altogether.

If all local searches on the given path fail, the indicated bijection
belongs to exactly one side at each vertex by disjointness. It cannot
change sides along an edge by the distance-one rule on retained sets.
But complementation interchanges its sides, a contradiction.
This proves both assertions.

In particular the reversible-list hypothesis holds if there is a
matroid $`H`$ on $`X+Y`$ with complementary bases $`X,Y`$ admitting
a full exchange there, and $`U+F,U+V`$ are bases of $`M`$ for every
basis $`U`$ of $`H`$. There is no self-duality requirement on $`H`$ here.
For example one can use either of $`(M/F)|(X+Y)`$ and $`(M/V)|(X+Y)`$
if it has the two indicated bases, all its bases are bases in the
other test, and it has a full exchange for $`X,Y`$.

For a matrix example over any field take
```math
 [I\mid G],\qquad G=\begin{pmatrix}D&L\\ W&B\end{pmatrix}
```
with row labels $`X,F`$, column labels $`Y,V`$, and $`D,B`$ nonsingular.
If $`LB^{-1}W=0`$, the two marker contractions both give $`[I\mid D]`$
by eliminating the residual columns. Also
$`\operatorname{rank}L+\operatorname{rank}W\le3`$, so
$`r_M(Z)=3+\operatorname{rank}L`$ or
$`r_{M^*}(Z)=3+\operatorname{rank}W`$ is at most four.
Consequently any full exchange on the marker matrix lifts with
at most one marker step replaced.

## A short circuit among the remaining labels

Write $`Z=F+V`$ as above. We allow circuits in $`M`$ or in $`M^*`$,
calling the latter cocircuits.

**Theorem.** Suppose some circuit or cocircuit contained in $`Z`$
has size at most five. If a matching of $`X,Y`$ works on every
single cyclic interval, then there is a full exchange, with
at most two marker pairs changed. This uses $`O((m+1)^2)`$
independence queries given the ordered matching.

Moreover, the reversible-list and connected-path conclusions of
the preceding section hold in any of these cases.

* A circuit or cocircuit in $`Z`$ has size at most three, or size
  four with unequal counts in $`F,V`$.
* There is both a circuit and a cocircuit in $`Z`$ of sizes at most
  five, and at least one has size at most four.
* There is both a circuit and a cocircuit of size five in $`Z`$,
  and their two omitted points lie in different triples.

**Proof.** Again use states $`(P,Q)`$ at retained vertices.
Given a circuit $`C\subseteq Z`$, both $`P`$ and $`Q^*`$ must satisfy
```math
 r(C-e)=r(C)\qquad(e\in C)
```
by the quotient observation. A prescribed cocircuit $`D`$ similarly
constrains $`Q,P^*`$. Filter the 1854 nonserial states by these tests,
writing $`\tau(P,Q)=(Q^*,P^*)`$. The surviving states are closed
under $`\tau`$. For edges use the surviving transitions from the
local matroid checks, directed by increasing number of moved markers.

In the three additional cases no state lies in the same undirected
component as its image by $`\tau`$. Thus if all local searches
along the retained path failed, the states would give an impossible
walk. Here are the checks in `residual_circuits`. Number the labels
in $`F`$ by bits $`1,2,4`$ and those in $`V`$ by $`8,16,32`$. By duality,
interchanging bases and relabeling, the first case needs only the
circuit masks $`9,11,15`$. For the second case it remains to use
circuit mask $`27`$ and every cocircuit meeting both triples of
size at most five. For the third use circuit mask $`31`$ and every
five-element cocircuit missing a label of $`F`$. The function
`disconnected` checks the components directly.

For single intervals we are left with circuit masks $`27,31`$.
We give a parity argument. The involution $`\tau`$ has no fixed
state by disjointness of retained sets. Choose $`s(i)\in\mathbb F_2`$
on the states with $`s(i)+s(\tau i)=1`$, using the indicator of
$`i<\tau i`$ in the program. The following equations on edge values
$`g(i,j)\in\mathbb F_2`$ admit a solution.
```math
 \begin{aligned}
 g(i,j)+g(\tau j,\tau i)&=s(i)+s(j),\\
 g(i,j)+g(j,k)&=g(i,h)+g(h,k).
 \end{aligned}
```
The second line is imposed for every two walks of length two
with the same ordered endpoints $`i,k`$ satisfying the distance-two
rule on retained sets. In particular it holds across any square
on which all local searches fail. The program's `weights` function
forms the first equations and for each pair of endpoints compares
each walk to the first. Binary elimination, with highest variable as
pivot, gives no contradictory constant row. Here are its counts.

| Circuit mask | States | Directed edges | Walks | Pivots |
| --- | ---: | ---: | ---: | ---: |
| 27 | 78 | 966 | 13306 | 926 |
| 31 | 276 | 4248 | 67524 | 4109 |

Every cyclic interval gives a retained vertex by growing it and
its complement separately. Use the local searches at these vertices
and on the edges and squares in the following order changes.
Suppose all fail. Compare the order $`1,2,\ldots,m`$ to its reverse.
Move $`m`$ left to the beginning by adjacent transpositions, then
$`m-1`$ to just after it, and continue. All prefixes are cyclic
intervals throughout since they consist of a final and an initial
segment in the original order. Each transposition uses a square
of such vertices, so the sum of edge values on the resulting path
is unchanged by the second equation. But the reversed order visits
the complements of the first path in reverse order. Adding the two
path sums and using the first equation therefore gives
$`s(i)+s(\tau i)=1`$ by telescoping, for the state $`i`$ at the
initial vertex. This contradicts equality of the sums.

There are $`O((m+1)^2)`$ vertices and transpositions. The searches
use at most two marker pairs at a time, and their outside paths
use the given matching. This proves the search and exchange claims.
