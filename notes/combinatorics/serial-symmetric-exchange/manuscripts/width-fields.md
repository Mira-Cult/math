# The prescribed last exchange at branch-width three over every field

**Theorem.** Let a finite matroid be representable over a field and have
branch-width at most three. For every pair of bases, a
[full exchange](../README.md#the-open-problem) exists with any
specified occurrence last.

The [characteristic-two theorem](bw-three.md) covers that characteristic.
Fix a field of characteristic different from two. We use the reductions,
boundary spaces and substitutions of the
[first three sections](bw-three.md#the-tree-and-its-boundary-spaces)
of that proof. These are field independent. The argument below uses
the characteristic restriction only for a pair of projective maps.

## Rooting at the specified element

Suppose there is a minimum counterexample over the fixed field. Let
$`A,B`$ partition the ground set into bases and let $`h\in A`$ be specified.
Reversing a full exchange from the same starting partition interchanges
first and last, so we may also aim to start with $`h`$.

The rank is at least four. The defect $`2r(X)-|X|`$ is at least two
when both sides contain at least two elements. At any such edge of a
cubic branch decomposition both defects are two and both sizes even.
Every leaf has a partner at the same internal vertex, since the other
two sides at that vertex have odd total size. Root the tree at the
pair containing $`h`$. We call each subtree away from that pair with
at least two leaves a branch, including the whole opposite subtree.
Every branch is a pair or has two child branches.

For a branch $`T`$ its boundary is the plane $`H_T`$ common to its span
and the opposite span. A point is a one-dimensional subspace. Recall
the full, middle and low tests on $`T`$. A full set is a basis, a low
set is a basis modulo $`H_T`$, and a middle set is independent of size
one below full and spans upon adjoining $`H_T`$. The point in which
its span meets $`H_T`$ is its direction $`f`$. A global basis has one
full and one low part, or two middle parts of different directions.

If at least four labels are outside a branch, it admits the
prescribed-last exchanges in its augmentation by any two distinct
boundary points as extra columns, and in its projection modulo any
one point. Likewise the exterior admits these exchanges for a branch
of at least four labels. This is by the smaller
[branch decompositions](bw-three.md#the-tree-and-its-boundary-spaces).

A branch is **balanced** if the two parts in $`A,B`$ have equal size.
They are then middle. Otherwise one is full and the other low, and
we call the branch high in the basis containing the full part.
The imbalances $`(|A\cap T|-|B\cap T|)/2`$ are $`0,1,-1`$ and add at
each vertex.

A **transfer order** of a balanced branch sends a member of the first
part to the second, makes local swaps and sends a member of the
original second part back. This reverses the two parts, moving each
label once. Throughout the interval after the first transfer and
before the second, the first part must be low and the second full.
Reversing the order supplies the opposite orientation.

### Junctions

At a vertex with three nonsingleton sides the three boundary planes
are distinct in a common three-dimensional space $`Z`$. Indeed choose
in each incident span a complement to its boundary plane. These
complements are in direct sum with one another and with the sum of
the planes, by the defining intersections. If the ranks of the three
sides are $`r_i`$, the total rank is $`\sum r_i-3`$ by the defects.
Subtracting $`\sum(r_i-2)`$ gives dimension three for the sum of the
planes. Each plane is in the sum of the other two, so they are
distinct.

Consequently each part that is full, middle or low in its own
side contributes all private dimensions of that side, and inside
$`Z`$ contributes respectively its plane, its point or zero.
To combine independent parts we require these contributions to be
independent, with their sum spanning $`Z`$ for a global basis. To
test a parent branch formed by two children, a full part must supply
$`Z`$, a low part must supply a point outside the parent plane, and
a middle part must supply a plane distinct from the parent plane.
Its direction is the intersection of the two planes.

When one side of a junction consists of two labels $`x,y`$, neither
belongs to either other plane. Indeed adjoining such a label to
that other side would give defect one. Each of $`x,y`$ induces a
bijection between the points of the other two planes by joining a
point to the label and intersecting with the target plane. Identify
the planes by the first map. The other then gives a projectivity
$`\pi`$ whose fixed points are exactly the intersection of the other
two planes and the intersection of the source plane with
$`\langle x,y\rangle`$. Indeed the two images coincide only if the
source point is already in the target, or both joins contain the
source point and a distinct common image, so are $`\langle x,y\rangle`$.
Both cases give coincidence. When all three planes share a point
$`e`$, this projectivity has no two-cycle. In coordinates with $`e`$ at
infinity it is an affine map $`z\mapsto az+b`$ with no finite fixed
point. Thus $`a=1,b\ne0`$, and $`2b\ne0`$.

## Two transfers out of an unbalanced branch

Write $`K,L`$ for the low and full parts of a branch $`U`$, and $`H`$
for its boundary. We need orders moving all labels once, with two
transfers from $`L`$ to the $`K`$ side and local swaps. Before both
transfers the parts on the $`K,L`$ sides are low and full, afterwards
full and low. Between transfers we require middle parts avoiding
specified points $`a,b`$, respectively, meaning their directions differ
from $`a,b`$ in that order.

When at least four labels are outside $`U`$ and $`a\ne b`$, take a full
exchange of $`K+a+b,L`$ prescribing the extra column $`b`$ first. Removing
the two extra columns gives the desired order **starting with a
transfer**. The two partners supply the transfers and the remaining
steps are local. Between the transfers the $`K`$ side extends by $`a`$
and the $`L`$ side by $`b`$.

For $`a=b`$ the same conclusion holds if some $`w\in L`$ is active,
meaning $`K+w,L-w`$ are middle, and both entries of
```math
 v_w=(f(K+w),f(L-w))
```
avoid $`a`$. Transfer $`w`$ first. In the projection modulo $`a`$ exchange
$`K+w,L-w`$ with $`w`$ last, performing all but that step. Just before
the omitted swap with $`z`$ the parts are $`L-z,K+z`$. Transfer $`z`$
instead, giving the required order.

Recall that $`v_w`$ is [available](bw-three.md#unequal-counts) if
local swaps preserving the low and full tests can be followed by
two consecutive transfers finishing with $`w`$. We use two consequences
of availability for a branch of at least four labels away from $`h`$.

* A pair of distinct entries suffices if $`h`$ belongs to the low
  part of the exterior, since it then moves locally when prescribed
  first in the augmented exterior exchange.
* Two available pairs $`(a,b),(b,a)`$ for $`a\ne b`$ suffice without
  any condition on $`h`$. Prescribe $`h`$ first on the exterior with these
  two extra columns. For either order of the columns we can reverse
  one of the two available orders on the branch, starting immediately
  with the two transfers. These are paired with the two partners of
  the extra columns. As in the cited substitution, the branch is held
  fixed between transfers during all intervening exterior swaps.
  This preserves $`h`$ first whether it moves locally or in a transfer.

### Avoiding a common point

Suppose $`U`$ is a pair, or has a balanced child admitting a transfer
order. Then for any two distinct points $`p,q`$ of $`H`$, some active
label has both entries of $`v_w`$ avoiding $`p`$, or some active label
has both entries avoiding $`q`$, with one exception. For a two-label
$`U`$ and $`\{p,q\}`$ precisely its two label points, neither conclusion
holds. We will account explicitly for this exception below.

To prove the assertion for $`|U|\ge4`$, write $`U=W+D`$ with $`W`$
unbalanced and $`D`$ balanced. Put
```math
 c=H_W\cap H_D,\qquad d_W=H_W\cap H,\qquad d_D=H_D\cap H.
```
Write $`K=K_W+R`$, $`L=L_W+V`$ in the two children. Orient the transfer
order in $`D`$ from $`R`$ to $`V`$ first, with last transfer $`z\in V`$.
Then $`R+z`$ is full and $`V-z`$ low, by reversing the order.
Consequently $`z`$ is active in $`U`$, with $`v_z=(d_D,d_W)`$.
If the conclusion fails, every active label has directions $`p,q`$
in some order. In particular $`d_D\ne d_W`$, so $`c\ne d_W`$.

Augment $`W`$ by $`c,d_W`$ and take an exchange of $`K_W+c+d_W,L_W`$
prescribing $`d_W`$ last. Its complement before augmentation includes
$`D`$ and the exterior of $`U`$, so minimality applies. The swaps before
$`c`$ moves preserve low and full status in $`U`$ with $`D`$ fixed.
Pair the transfer corresponding to $`c`$ with the first transfer
in $`D`$. Subsequently the $`K`$ side has $`D`$ low and $`W`$ middle
avoiding $`d_W`$, while the $`L`$ side has $`D`$ full and $`W`$ middle
avoiding $`c`$. These are precisely the low and full tests in $`U`$.
Perform all intervening local swaps in both children.

There remain two transfers to the $`K`$ side, one using the partner
$`w\in L_W`$ of $`d_W`$ and the other using $`z`$. At this point
$`L-w-z`$ is low and $`K+w+z`$ full. Either label can be transferred
first. Indeed $`w,z`$ project along the span of $`K`$ to a basis of
$`H`$, so $`K+w,K+z`$ are middle with distinct directions. Projection
along the span of $`L-w-z`$ gives the same statement for $`L-w,L-z`$.
Thus $`v_w,v_z`$ are available and differ in both coordinates. Under
failure of the conclusion they are opposite pairs, a contradiction.

For a pair $`U`$ the two signatures simply list the two label points
in opposite orders. This proves the stated exception.

## Induction up the branches

Choose the decomposition so that two child pairs of a branch away
from $`h`$ are never high in opposite bases. Such pairs can simply
be regrouped as two balanced pairs. This affects only two-element
cuts, whose connectivity is automatically at most two.

We prove the following assertions up the tree, using the absence
of a solution in our counterexample.

1. Every balanced branch admits a transfer order and its two
   directions are distinct. If larger than a pair, it has two
   balanced children. Their planes and that of the branch share
   a point $`g`$, and all initial directions of the children and of
   the parent avoid $`g`$.
2. Every branch high in $`A`$ is a pair.

These hold for pairs. Indeed two distinct labels in a pair represent
different points by the defect bound, and a balanced pair admits a
transfer order with no internal swaps.

### A branch high in the basis of the specified label

If such a branch is not a pair, by induction it has a pair $`x,y`$
high in $`A`$ and a balanced child $`D`$ admitting a transfer order.
Let $`P,Q`$ be the parts of $`D`$ in $`A,B`$ and $`p,q`$ their directions.
Write $`H`$ for the parent plane and
```math
 d=H_D\cap H,\qquad b=\langle x,y\rangle\cap H.
```
Write $`\phi_x,\phi_y`$ for the maps from $`H_D`$ to $`H`$ induced by
the two labels.

Start a transfer order in $`D`$ from $`Q`$ to $`P`$, pairing the transfer
with $`y`$ moving the other way. The initially full side is still full
since it has a full part in $`D`$ and $`x`$ outside $`H_D`$. The initially
low side is low since it has a low part in $`D`$ and $`y`$ outside $`H`$.
Perform the internal swaps. The final transfer in $`D`$ and that of
$`x`$ can now follow in either order. Transferring $`x`$ first gives
the intervening directions $`d,b`$ on the initially full and initially
low sides. Transferring $`x`$ last instead makes
$`(\phi_x(q),\phi_y(p))`$ available. Interchanging $`x,y`$ also gives
$`(\phi_y(q),\phi_x(p))`$.

These three pairs cannot all have equal entries. Otherwise $`d=b`$
is the common point, and in the identification by $`\phi_x`$ we have
$`q=\pi(p)`$ and $`p=\pi(q)`$, a two-cycle since $`p\ne q`$.
The available pair of distinct entries suffices because $`h`$ belongs
to the low part on the exterior. This proves assertion 2.

### Balanced branch with two unbalanced children

One child is high in $`A`$, hence a pair $`Y=\{x,y\}`$ by induction.
The other $`U`$ has low and full parts $`K,L`$ in $`A,B`$. It cannot be
a pair by our choice of decomposition. Thus the common-point lemma
applies in $`U`$ without the exception, since its balanced child
admits a transfer order. Put
```math
 a=H_Y\cap H,\qquad b=H_U\cap H,\qquad c=H_Y\cap H_U
```
for the parent plane $`H`$. The two parent directions are $`a,b`$.

We give a direct reversal for any distinct $`p,q`$ outside $`\{a,b\}`$.
Let $`\psi_x,\psi_y`$ map $`H`$ to $`H_U`$ by means of $`x,y`$.
Send $`y`$ from the first part and later $`x`$ from that same part,
paired with the two transfers out of $`L`$. The intervening directions
in $`U`$ must avoid $`\psi_x(p),\psi_y(q)`$ on the $`K,L`$ sides,
respectively. Indeed $`x`$ is with the former and $`y`$ with the latter.
Either order of $`x,y`$ may be tried. If either gives distinct points
we have the [required local order](#two-transfers-out-of-an-unbalanced-branch).
If both give equal points, the common points from the two choices
are different since $`\psi_x(p)\ne\psi_x(q)`$. The common-point
lemma therefore gives an order for one choice. In all cases before
and after the two transfers the parent directions are the original
ones or their reversals. This proves the direct assertion.

For $`a=b`$ this suffices by the
[equal-count substitution](bw-three.md#equal-counts). When the two
exterior directions coincide we may use the indicated projection
of the branch. In this situation there are at least four exterior
labels since a balanced exterior pair has distinct directions.

For $`a\ne b`$ we also give a transfer order. Here $`c\ne b`$.
Use an order in $`U`$ avoiding $`c,b`$ and starting with a transfer.
This first transfer from $`L`$ makes the first parent part full and
the second low. Indeed the former has $`Y`$ and a point outside
$`H_Y`$, the latter a point outside $`H`$. Pair the second transfer
in $`U`$ with $`x`$ going the other way. Now the first part has a full
part in $`U`$ and $`y`$ outside $`H_U`$, the second a low part in $`U`$
and $`x`$ outside $`H`$. Perform any remaining local swaps in $`U`$ and
finish by transferring $`y`$. This transfer order and the direct
reversal again suffice by the equal-count substitution, a
contradiction.

### Balanced branch with two balanced children

Use child planes $`H_1,H_2`$, parent plane $`H`$, and write
```math
 d_i=H_i\cap H,\qquad c=H_1\cap H_2 .
```
Let $`p_i,q_i`$ be the initial child directions in the two parts, and
$`a,b`$ the initial parent directions. They are the intersections with
$`H`$ of $`\langle p_1,p_2\rangle`$ and $`\langle q_1,q_2\rangle`$.

For direct reversal combine the two child transfer orders in opposite
orientations. Pair their first transfers as a swap, make all internal
swaps and pair their final transfers. Between those swaps the parent
directions are $`d_1,d_2`$ in either chosen order, since each part has
one full child and one low child. For distinct exterior directions
$`p,q`$ avoiding $`a,b`$, this works unless $`d_1=d_2`$ is one of $`p,q`$.
In particular if $`a=b=d_i`$ for some $`i`$, direct reversal always
suffices by the equal-count substitution, including the projection
when $`p=q`$.

We next construct a transfer order. To start a transfer from the
first part in one child while holding child $`k`$ fixed we require
```math
 p_k\ne d_k,\qquad q_k\ne c .
```
Indeed when the moving child is low on the first side the point $`p_k`$
must lie outside $`H`$. When it is full on the second, $`q_k`$ must lie
outside the moving child's plane. For the ending test interchange
$`p_k,q_k`$ since the held child is then reversed.

Some child can be held initially. Otherwise up to interchange
$`p_1=d_1,q_2=c`$, since the $`p_i`$ cannot both be $`d_i`$ and the $`q_i`$
cannot both be $`c`$. But this gives $`a=b=d_1`$, already handled.
The same argument gives some child that can be held at the end.

If different children can be held at the two ends, perform one child
transfer order and then the other, both sending first from the first
part. Pair the last transfer of the former with the first transfer
of the latter as one internal swap. The two holding tests give exactly
the required conditions.

Otherwise the same child $`k`$ is the unique choice at both ends.
The other child $`i`$ fails both tests. Since $`p_i\ne q_i`$ this implies
$`c=d_i`$, so the three planes have a common point $`c=d_i=d_k`$.
Perform the transfer order in $`i`$, reversing $`k`$ by local swaps
between its transfers. For this use the projection of $`k`$ modulo
$`c`$, available since its complement includes the other child and
the exterior. Its two initial directions avoid $`c`$ by the holding
tests, and these same conditions hold throughout the projected
exchange.

We now have a transfer order. If $`a=b`$, use the projected exterior
exchange of the equal-count substitution. The only possible direct
failures have distinct exterior directions with a common point
$`g=d_1=d_2`$ as one of them. If every state fails, $`g`$ changes
sides at some swap because the final state reverses the initial one.
Both directions then change, and the transfer order at that step
suffices exactly as in the cited substitution. Hence $`a\ne b`$.
Again by the substitution direct reversal must fail somewhere,
so $`d_1=d_2=g`$ and $`a,b`$ avoid $`g`$. Each child direction must
also avoid $`g`$, since otherwise its parent direction would be $`g`$.
This proves assertion 1 and completes the induction.

## The root

Let the root pair be $`h,z`$. If it is balanced the opposite branch
is balanced. Use its transfer order, pairing the first transfer with
$`z`$ and the last with $`h`$. Between transfers the root pair is on the
side low in that branch, giving the required exchange.

Suppose both $`h,z`$ belong to $`A`$. The opposite branch is high in $`B`$,
and has an unbalanced child $`U`$ with low and full parts $`K,L`$, and a
balanced child $`D`$ with parts $`P,Q`$ in $`A,B`$. Thus
```math
 A=K+P+h+z,\qquad B=L+Q.
```
Write $`p,q`$ for the directions of $`P,Q`$, which are distinct. Identify
the points of $`H_D`$ with those of $`H_U`$ by the map using $`z`$, and
write $`\pi`$ for the map using $`h`$ in this identification.

We will have two or three choices of ordered points to avoid in
$`U`$. For any such choice we ask for a local order starting with a
transfer, as in [the two-transfer construction](#two-transfers-out-of-an-unbalanced-branch).
The complement of $`U`$ contains at least four labels.

1. **Avoid $`q,\pi(p)`$.** Start with $`h`$ against the first transfer
   in $`D`$ from $`Q`$ to $`P`$. Perform its internal swaps. The first
   part then has $`K`$, a full part in $`D`$ and $`z`$ outside $`H_D`$.
   The second has $`L`$, a low part in $`D`$ and $`h`$ outside $`H_U`$.
   Pair the last transfer in $`D`$ with the first one in $`U`$.
   Until the second transfer in $`U`$, the two parts outside $`U`$
   are $`Q+z,P+h`$, so the specified avoidance conditions are exactly
   the basis tests. Pair that second transfer with $`z`$.
   Finish any remaining swaps in $`U`$ with the exterior reversed.
2. **When $`D`$ is a pair, avoid $`p,\pi(q)`$.** Pair the first transfer
   in $`U`$ with $`h`$ and the second with $`z`$, with $`P,Q`$ unchanged.
   Between transfers the exterior parts are $`P+z,Q+h`$ as required.
   This choice is needed only if $`q=\pi(p)`$. In that case $`P,Q`$
   both avoid the two fixed points of the projectivity, allowing
   coincidence of those points. Indeed $`p`$ avoids
   $`H_D\cap\langle h,z\rangle`$ and $`q`$ avoids $`H_D\cap H_U`$
   by the original bases, and the equality carries these exclusions
   across. Thus after both transfers the first part, full in $`U`$,
   extends by $`P`$ and the second, low in $`U`$, extends by $`Q+h+z`$.
   Finish any remaining swaps in $`U`$ and finally exchange $`P,Q`$.
3. **When $`D`$ is larger, reverse just one child before the interval
   in $`U`$.** Its children $`D_1,D_2`$ are balanced and their planes
   share $`g`$ with $`H_D`$. Write $`P_i,Q_i`$ for their parts in $`P,Q`$.
   Let $`r,t`$ be the directions of $`Q_1+P_2,P_1+Q_2`$ in $`D`$.
   They are defined because all child directions avoid $`g`$.
   In particular $`r\ne q,t\ne q`$. For example, with $`Q_1`$ fixed,
   the line in the projective plane joining its direction to a
   direction of the other child intersects the line of $`H_D`$ in
   a different point for each choice of that other direction.
   This follows since the fixed point is outside the other two
   lines. The child directions of $`P_2,Q_2`$ are different.
   The same argument with $`Q_2`$ fixed gives $`t\ne q`$.

   Avoid $`r,\pi(t)`$. Start with $`h`$ against the first transfer in
   $`D_1`$ from $`Q_1`$ to $`P_1`$. Make its internal swaps and pair its
   final transfer with the first one in $`U`$. Between transfers
   in $`U`$ the exterior parts are $`Q_1+P_2+z,P_1+Q_2+h`$, precisely
   giving these tests. Pair the second transfer in $`U`$ with the
   first one in $`D_2`$ from $`P_2`$ to $`Q_2`$. Make its internal swaps
   and pair its final transfer with $`z`$. Any remaining local swaps
   in $`U`$ may be made at the end. During the transfer order of
   either child the whole of $`D`$ is full on one side and low on
   the other, since the stationary child's directions avoid $`g`$.
   The full part combines with the low part in $`U`$ and one of $`h,z`$,
   and the low part combines with the full part in $`U`$ and the
   other label. These are bases since $`h,z`$ lie outside both planes.
   Reversing the roles of $`D_1,D_2`$ gives the choice $`t,\pi(r)`$.

If any of the indicated choices has distinct entries we are done.
Otherwise the first and one other choice give different common
points since $`p\ne q`$ and $`r\ne q`$ when defined. For $`|U|\ge4`$
its balanced child admits a transfer order, and the common-point
lemma supplies an order for one of these two choices.

If $`U`$ is a pair, $`D`$ is larger than a pair by the rank bound.
For the exception in the common-point lemma to persist, the two
labels of $`U`$ must have points $`q,r`$ and the third common point
$`t`$ must also be one of them. Since $`t\ne q`$, we have $`t=r`$.
But $`r=\pi(t)`$ would make this label point fixed. The fixed points
in $`H_U`$ are its intersections with the other two planes, and
neither label of $`U`$ lies in either plane by the defect bound.
This final contradiction proves the theorem.
