# Prescribing the last exchange in a tree of split matroids

Let a finite tree carry a split matroid $`M_v`$ at each vertex $`v`$.
Its ground set consists of a private set $`E_v`$ and a triangle $`H_e`$
for each incident edge $`e`$. All private sets and triangles are disjoint,
and the same three labels are used at the two ends of each edge.
Assume each incident triangle is spanned by the rest of the ground
set at that vertex. Form the [triangle sums](triangle-sum.md) along
all the edges, removing the triangles.

**Theorem.** This matroid has the [prescribed-last property](regular-last.md)
and in particular satisfies [Gabow's assertion](../README.md#the-open-problem).
There is no Fano exclusion and no representability hypothesis.

The sum is well defined in any order. Each summation leaves the
restrictions on the two sides unchanged outside the removed triangle,
and either entire side supplies the span of the removed triangle for
rank calculations on the other side. Thus every remaining triangle
is still spanned by the rest of the ground set. In fact for sets
$`D_v\subseteq E_v`$ the rank of their union is
```math
 \min_{F_e\subseteq H_e}
 \left(\sum_v r_{M_v}\left(D_v\cup\bigcup_{e\ni v}F_e\right)
              -\sum_e r_{H_e}(F_e)\right),
```
by taking the minima in any order. Here $`r_{H_e}`$ is the triangle rank.

## A minimal obstruction

Take a counterexample on the fewest vertices, and in its sum a
smallest minor $`P`$ failing the prescribed-last property. A single
vertex is excluded by [the split theorem](split-prefix.md).
Write $`P`$ as the contraction of sets $`C_v\subseteq E_v`$ followed
by restriction to the union of $`X_v\subseteq E_v-C_v`$. As in
[the triangle-sum proof](triangle-sum.md#proof-of-the-theorem),
the ground set of $`P`$ is partitioned by the counterexample bases,
and for each set $`D`$ with at least two elements on each side
```math
 d(D)=2r_P(D)-|D|\ge2,\qquad d^*(D)=d(E(P)-D)\ge2 .
```
Write $`h`$ for the specified last element. For each edge both
original summands have the prescribed-last property by minimality
in the number of vertices. Hence at least two elements survive
on each side, by the [small surviving side lemma](triangle-sum.md#passing-to-a-minor-of-the-sum).
The connectivity across each edge is at most two, so it is exactly
two, with both defects two. Thus a branch of rank $`s_i`$ has
$`2s_i-2`$ surviving elements and gives a matroid on them and its
boundary triangle, spanned by those elements. This matroid is a
minor of the original summand on the branch and retains the
prescribed-last property.

We may now use the same tree with vertex matroids
```math
 N_v=(M_v/C_v)\big|\left(X_v\cup\bigcup_{e\ni v} H_e\right).
```
Indeed at each incidence the boundary triangle has survived at rank
two in the summand minor on that side of the edge. Thus it retains
rank two in $`N_v`$ as well, since restricting to its labels and $`C_v`$
before contracting gives the original vertex restriction, and further
contractions cannot increase rank. It follows that the minimum formula
with $`N_v`$ gives the rank in $`P`$. Subtracting the ranks of the $`C_v`$
from the original formula leaves only the normalization by the minimum
at all $`D_v=\varnothing`$, which is zero. Eliminate a leaf at a time
in this minimum. Its triangle contribution cancels the corresponding
subtraction, and the neighboring term is minimized with the empty
subset. The same argument works in every branch retaining its boundary
triangle.

At a vertex $`v`$ write $`r=r(N_v)`$ and $`d`$ for its degree. Let
$`D_i`$ be the disjoint branches at $`v`$, with boundary triangles
$`H_i`$ and ranks $`s_i`$. For $`Y\subseteq X_v`$ and any collection $`I`$
of these branches we have
```math
 r_P\left(Y\cup\bigcup_{i\in I}D_i\right)
 =
 r_{N_v}\left(Y\cup\bigcup_{i\in I} H_i\right)
 +\sum_{i\in I}(s_i-2).
```
Indeed an empty branch uses the empty subset in the minimum and
a full branch uses its whole triangle. The same holds when one
branch is omitted and its triangle retained. In particular the
spanning condition on the branch opposite $`D_i`$ shows that $`H_i`$
is spanned by the rest of $`N_v`$. Counting the elements and ranks
of the full ground set gives
```math
 |X_v|=2r-2d .
```

The matroid $`N_v`$ is connected. Its components would separate the
private elements and the incident triangles, since each triangle is
a circuit. The rank minimum would then give a direct sum in $`P`$,
with every component contributing at least one surviving element.
Such a sum is impossible by the defect bounds and the absence of
loops and coloops. The matroid $`N_v`$ is split by
[BS, Proposition 4(a)](../references.md#prescribed-and-composite-exchanges).

## Geometry of the internal vertices

The [split-side proof](triangle-split.md) applies at each leaf.
Consequently each leaf matroid $`N_v`$ is Fano, contributing the
four points off its triangle, and the two bases use those four
points in counts three and one. In fact the balanced case was
settled there without exclusions, and in the unequal case only
a surviving Fano triangle could prevent the last prescription.

Nor can $`h`$ lie at such a leaf. To see this in the notation of
the [two transfers](triangle-split.md#unequal-counts-and-two-transfers),
choose a point $`d`$ for the common-point construction in the
opposite summand. In the Fano leaf exactly one $`w`$ of the triple
gives $`a_w=b_w=d`$. Make the internal swap of the singleton with
one of the two other members of the triple before the transfers,
then transfer the remaining one and finally $`w`$. This can place
any member of the leaf first or last by the choice of the internal
swap, followed if needed by reversal of the exchange.

At an internal vertex, no $`x\in X_v`$ is in the closure of an
incident triangle. Otherwise $`d(D_i+x)=1`$ by the rank formula.
Moreover distinct triangles span rank at least three together,
except possibly at degree two and rank two. Indeed if they span
just two then $`d(D_i\cup D_j)=0`$, giving a contradiction unless
these two branches exhaust the matroid.

By [BS, Proposition 5 and (H1)–(H4)] use an elementary split
presentation of $`N_v`$. For $`r\ge3`$ every triangle lies in a
hyperedge of bound two by minimal dependence. Thus distinct incident
triangles require distinct such hyperedges, giving $`r\le4`$ by (H1).
We have proved
```math
 2\le d\le r\le4 .
```

We record the local basis tests used below. At a Fano leaf the
singleton, a pair and the triple contribute respectively zero,
one and two points to be used in the vertex matroid. For a pair
use the unique triangle point on the line of the pair, the same
point for its complementary pair. For a triple use any two distinct
points of the triangle. The vertex test on these points and its
private elements is exact by the triangle minimum. For instance
the pair gives precisely the rank effect of adjoining its point
plus one, and the triple that of adjoining the whole triangle plus
one. For a pair this follows by taking that point in the minimum,
since adjoining it costs at most one, and for a triple by taking
the whole triangle. Apply this successively at all leaves in
question. We call a leaf high on the side with the triple and
low on the side with the singleton. Bringing the triple down to a
pair can give any of the three points. To reverse the counts while
moving each element once, use two transfers of triple elements and
one internal swap with the singleton. This internal swap may be
before both transfers or after both. Either way the intermediate
point can be prescribed. For example, with the swap first, keep
as the last transfer the unique original triple element which
pairs with the original singleton to give the prescribed point.

For $`r=4`$, the only possible hyperedges of bound two are the
incident triangles themselves. They are disjoint from all other
hyperedges of that bound by (H1), and a triple of private elements
of rank at most two would violate the defect bound. Hyperedges
of smaller bound are excluded by (H1). A hyperedge of bound three
meets each triangle in at most one point. Thus any four-set using
at most two points per triangle is a basis if it uses two points
of some triangle. Otherwise it can fail only by being in a
hyperedge of bound three. Two such hyperedges meet in at most two
points. In particular, given three fixed points, there is at most
one bad completion from a new triangle. This last statement is
used only for triples containing at most two points per triangle.

For $`r=3`$ we use just the line test. A private point is outside
every incident line. A pair of private points is independent by
the defect bound. A line through a private point meets any incident
triangle in at most one of its labels.

## A star

Root the tree at the internal vertex containing $`h`$. First suppose
all other vertices are leaves. There is at least one private element
at the root, so $`d<r`$. Write $`X=X_v`$. At rank three we have two
leaves, one high on each side and one private element on each side,
by counting their contributions. Swap the two private elements
first. Reverse the leaves by swapping two members of one triple
for two of the other triple, one at a time, and finish their internal
swaps. In the intermediate state choose any point of the first
triangle and then a point of the second avoiding the at most two
lines through the first point and a private element. This gives
bases throughout.

At rank four with two leaves high on opposite sides, there are
two private points on each side. Exchange the private pairs first,
starting with $`h`$. Reverse the two leaves as before, choosing any
intermediate point of the first triangle and then avoiding at most
two bad completions from the second, one per side. If instead both
leaves are high on the same side, all four private elements are
opposite them. Exchange two private elements with two elements of
the first triple, then the other two private elements with two
elements of the second triple. Use $`h`$ first and finish the internal
swaps. At each intermediate pair stage just one side lacks a high
leaf and its private triple forbids at most one choice.

For three leaves at rank four the two private elements are on
the side with just one high leaf. Reverse this leaf and one of
the opposite high leaves as before. At the intermediate stage
one side still has a high leaf and the other forbids at most one
choice on the second triangle for each choice on the first.
Now reverse the remaining leaf by the two private elements, using
$`h`$ last and placing its internal swap before these two transfers.
Each side retains a high leaf from the preceding reversal. These
orders, reversed if needed, settle the star.

## A vertex with a parent

Otherwise take a deepest internal vertex $`v`$ different from the root.
Write $`H_0`$ for the triangle to its parent and $`Q_1,\ldots,Q_m`$
for its child leaves, so $`m=d-1\ge1`$. Put $`X=X_v`$. The branch
$`T=X\cup Q_1\cup\cdots\cup Q_m`$ has rank $`t=r+m`$ and
```math
 |X|=2(r-m-1).
```
Call the other side $`S`$. It contains $`h`$. We use the branch matroids
on $`T+H_0,S+H_0`$, both of which have the prescribed-last property.
Use the [full, low and middle tests](triangle-split.md#the-surviving-sides)
relative to $`H_0`$. Thus in the central calculation a low set on
$`T`$ supplies two points of $`H_0`$, a full set supplies none, and a
middle set is tested by adjoining one point of $`H_0`$. Its forbidden
set $`f`$ consists of the points which fail that test.

### Balanced branch

First take both parts on $`T`$ of size $`t-1`$. We recall the only
substitution needed in the
[balanced construction](triangle-split.md#balanced-counts-with-no-prescription-on-t).
It suffices to reverse the two parts on $`T`$ by transferring one
element in each direction and doing local swaps in between. After
the first transfer and until the second, the part gaining an element
must be full and the other low. Either transfer direction can go
first by reversing the local order. Indeed, with distinct markers
on $`S`$, a direct marker swap uses just a projection of $`T`$ with
no transfers. An indirect pair of marker steps uses exactly the
indicated substitution, holding the initial or reversed parts on
$`T`$ before and after. When both parts on $`T`$ forbid the same
point, the projection argument there uses either another projection
on $`T`$ or the same substitution at one switching step. In particular
none of these uses needs arbitrary subsets of low size to be low.

Each part on $`T`$ accounts for $`r-1`$ central points before adjoining
a marker. Every high child supplies two and the remaining points
are private. This gives the following cases.

* For $`r=3,m=2`$ the two children are high on opposite sides and
  there are no private points. Transfer from the first triple to
  the other side, choosing the resulting point outside the lines of
  $`H_0`$ and the other child. Each line excludes at most one choice.
  Thus the part gaining an element is full and the other low.
  Swap one remaining member of the first triple for one of the
  other triple. This reverses the roles of the two children.
  Choose the new pair point outside the lines of $`H_0`$ and the
  first child. Finish with the transfer from that pair. Make
  the internal swap of the second child just before the local
  swap between children, and that of the first just after it.
  Each internal swap therefore occurs at counts one and three,
  and both intermediate pair points can indeed be chosen.
* With $`m=1`$ and $`r=3`$ or $`4`$, the side with the high child has
  $`r-3`$ private points, the other $`r-1`$. Transfer from the triple
  to that other side. At rank three choose the pair point off the
  lines of $`H_0`$ and the private pair. At rank four avoid the at
  most one bad completion of the private triple. These choices
  give the full and low tests. Swap a second member of the triple
  for one of the opposite private points, and perform the internal
  swap. The side which gained the first element now has the high
  child and is still full. At rank four exchange the original
  private element on the first side for another private element
  on the second. Finally transfer the remaining unmoved private
  element back.
* For $`r=4,m=2`$ the children are high on opposite sides and there
  is one private point on each side. Here both forbidden sets
  are empty, and we can instead exchange $`T`$ with $`S`$ held fixed.
  Choose for each part on $`S`$ a point of $`H_0`$ covering its
  forbidden set. Swap the private points, then reverse the two
  children as in the star case. At the intermediate pairs choose
  any point of the first triangle, then avoid at most two bad
  completions of the two triples consisting of this point, a
  private point and the corresponding chosen point of $`H_0`$.
  The reversed parts on $`T`$ still forbid nothing. Exchange $`S`$
  modulo any point of $`H_0`$ avoided by both initial parts on $`S`$,
  prescribing $`h`$ last.

There is no balanced case at rank two or with three children, since
in either case $`r-1`$ is odd and there are no private points.

### Unequal branch and a criterion

Let $`L,K`$ be the full and low parts on $`T`$ respectively.
Consider a local order reversing them, ending with two consecutive
transfers from $`L`$. All preceding swaps must preserve the full
and low tests. For final element $`w`$ the intervening parts
$`K+w,L-w`$ must be middle, and we record
```math
 a_w=f(K+w),\qquad b_w=f(L-w).
```
We use the [arrow argument](triangle-split.md#prescribing-an-element-for-unequal-counts)
with these pairs. Indeed a local order of the indicated kind gives
exactly the first version there, with its reversal giving the second.
Thus two opposite arrows suffice, where $`p\to q`$ means
$`b_w\subseteq\{p\}`$ and $`a_w\subseteq\{q\}`$ for some $`w`$, $`p\ne q`$.
In particular two empty forbidden sets for a single $`w`$ suffice.

Here is another sufficient condition. Suppose three available pairs
have each singleton occurring at most once per coordinate.

1. If any of the six entries is empty we are done by the same
   arrow argument. Indeed for each point at least two entries
   per coordinate differ from it, and one list has an empty
   entry. These are precisely the counting bounds used there
   after the two sufficient tests for the prescribed $`h`$.
2. If both lists are permutations, the three matches give a
   permutation of $`H_0`$. A transposition gives opposite arrows.
   In either remaining case it suffices also to have an available
   pair with at least one empty entry.

For the last assertion the additional pair gives an arrow, enough
unless $`h`$ could be the final transfer on $`S`$. In that case let
$`U,V`$ be the two forbidden sets on $`S`$ from the cited argument.
An identity permutation gives the common-point construction with
$`h`$ for any point outside $`U\cup V`$. For a three-cycle each point
is both head and tail of an arrow, so an arrow suffices unless
$`U=V=\varnothing`$. In that case the additional pair supplies a
common point for the same construction.

### Orders for the unequal branch

Here the full side accounts for $`r`$ central points and the low one
$`r-2`$, before the latter is completed by the parent triangle.

Suppose first $`r=4`$.

* With three children two are high on the full side and one on the
  low side. Reverse two children high on opposite sides. This
  preserves the tests because of the remaining high child on the
  full side and the two parent points on the low side. Use the
  remaining child for the two final transfers, making its internal
  swap beforehand. Both middle sets still have a high child and
  forbid nothing.
* With two children high on opposite sides, the full side also
  has the two private elements. Reverse the two children by two
  swaps between their triples and the internal swaps. At the pair
  stage choose the first point arbitrarily, then the second to
  complete it and the private pair. The low side has the parent
  triangle for its test. Use the two private points for the final
  transfers. Both middle sets have a high child.
* With two children high on the full side, the low side has the
  private pair. Reverse one child using the private pair and
  reserve the other child for the final transfers. Make both
  internal swaps before those transfers. In the middle sets one
  side still has a high child. The other has the private pair
  and the chosen pair point on the reserved child. Its singleton
  forbidden values, when present, are distinct for the three
  choices. Indeed a fixed parent point together with the private
  pair has at most one bad completion on the reserved triangle.
  This gives the three pairs of the criterion.
* If the only child is high on the low side, the full side has
  four private points, forming a basis. Choose one, $`w`$, so the
  other three forbid nothing on $`H_0`$. Such a choice exists,
  since the same point cannot be in the spans of two of the
  triples. Otherwise it would be in the span of their common
  private pair by submodularity, which is impossible by the
  rank-four tests. Reserve $`w`$ and another private point for
  the final transfers. Reverse the child with the other two
  private points, choosing its pair point to complete the three
  private points then on the full side. Finish the internal swap.
  For $`w`$ one middle set has a high child and the other is the
  chosen private triple.
* If the only child is high on the full side, each side has two
  private points. Swap these private pairs, make the internal
  swap, and use the child for the final transfers. Each middle
  set contributes its private pair and the chosen child point.
  As above, each singleton occurs at most once per coordinate
  over the three choices of child point.

  To get the additional pair in the criterion reserve a private
  element $`w`$ of $`L`$ for the last transfer and a triple element
  for the penultimate one. Swap the other private member of $`L`$
  for one of $`K`$, make the internal swap, and swap a triple
  element for the other private member of $`K`$. This last swap
  leaves a pair at the child. Choose its point to complete the
  private triple on the full side, which is possible by choosing
  the reserved triple element appropriately. After the penultimate
  transfer the child is high on one side and the other contains
  the private triple. Thus at least one forbidden set is empty.

At rank three there must be just one child, high on the full side,
and private points $`x\in L,y\in K`$. Swap $`x,y`$, make the internal
swap and use the child for the last two transfers. Each middle
set contributes a private point and the same child point $`z`$.
Each singleton occurs at most once per coordinate as $`z`$ varies,
since a line through the private point meets the child triangle
at most once.

If the two lists give a permutation it cannot be the identity.
Indeed for a common forbidden point $`p`$ of $`x+z`$ and $`y+z`$,
either $`z,p`$ are parallel or $`x,y,z,p`$ lie on one line.
There is at most one $`z`$ parallel to a parent point, since the
two incident triangles span distinct lines. Also at most one
$`z`$ lies in the span of $`x,y`$. This cannot account for all
three choices.

If the permutation is a three-cycle, no point of $`H_0`$ is spanned
by the child triangle. Otherwise such a point occurs in both
lists, and can only occur at a child point parallel to it,
giving a fixed point. Use $`x`$ itself as the final transfer.
Make the internal swap first, then exchange a triple element
for $`y`$. Choose the resulting child point outside the spans
of $`H_0`$ and of $`x,y`$, as in the balanced case. Now transfer
the remaining unmoved triple element and finally $`x`$. In the
middle one side has just the high child, which forbids nothing
on $`H_0`$. The other has the private pair. This gives the
additional pair of the criterion.

Finally at rank two the private set is empty and the only child
is high on the full side. Use its internal swap followed by the
two transfers. If some child point is parallel to no parent
point, using it for the pair stage gives two empty forbidden
sets. Otherwise the two triangles are parallel copies of one
another up to permutation. Their rank-two connector simply
relabels the triangle of the Fano child. Indeed in the minimum
formula taking the corresponding subset of the child triangle
gives the rank with the parent subset there, and every other
term is at least this large by submodularity. Thus $`P`$ itself
is a sum on a smaller tree of split matroids, contrary to
minimality. This proves the theorem.
