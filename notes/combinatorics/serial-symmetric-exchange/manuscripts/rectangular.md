# Prescribing the last exchange using rectangular incidence

For disjoint sets put $`i(X,Y)=r(X)+r(Y)-r(X+Y)`$. On a cut
$`A,B`$ with $`i(A,B)=2`$, call a subset $`X`$ of $`A`$ a point on
that side when $`i(X,B)=1`$, and likewise on $`B`$. A point need
not be a singleton or independent. Opposite points see one another
if $`i(X,Y)=1`$. Call the cut rectangular if this relation is a
disjoint union of complete bipartite graphs. Equivalently, whenever
three corners of a rectangle of two points on each side see one
another, so does the fourth.

**Theorem.** Suppose a finite matroid has a cubic branch decomposition
of width at most three in the [branch-width convention](binary-last.md#reductions), and
each displayed cut of connectivity two is rectangular. Then every
pair of bases has a full exchange with any specified occurrence
last.

In particular this applies at branch-width at most three to any
matroid whose rank function satisfies Ingleton's inequality. Indeed
use the conditional interaction
```math
 i(X,Y\mid Z)=r(X\cup Z)+r(Y\cup Z)-r(Z)-r(X\cup Y\cup Z)
```
for arbitrary sets. If the opposite pairs $`(X,Y),(X',Y),(X,Y')`$
all see one another, then
$`i(X,Y\mid X')=i(X\cup X',Y)-i(X',Y)=0`$
because $`i(A,Y)=1`$. Likewise $`i(X,Y\mid Y')=0`$.
Ingleton's inequality gives
```math
 1=i(X,Y)\le i(X,Y\mid X')+i(X,Y\mid Y')+i(X',Y').
```
Thus $`i(X',Y')=1`$. This also proves the assertion for linear rank
functions directly using the usual Ingleton inequality, or one
can read the incidences as equality of one-dimensional subspaces.

## Reductions and point operations

Use the saturation rule from [the balanced-join lemma](arb-balanced.md).
When $`X\subseteq X'`$ and $`i(X,Y)=i(X',Y)`$ their interactions
with every subset of $`Y`$ agree. Two points on the same side have
the same profile when they give the same values against all
subsets of the opposite side. If two points see a common opposite
point they have the same profile, by rectangularity. Indeed every
point has interaction zero with subsets of interaction zero and
one with subsets of interaction two, by monotonicity and saturation.

The class in the theorem is closed under duality and minors. For
$`D\subseteq A,F\subseteq B`$ we have
```math
 i_*(D,F)=2-i(A-D,B)-i(A,B-F)+i(A-D,B-F).
```
For dual points the two subtracted terms are one, so dual incidence
is the original incidence on the complements within the sides.
Deletion preserves the interactions of surviving subsets.
For contraction of $`a\in A`$, if the cut still has connectivity
two, then $`i(a,B)=0`$ and
```math
 i_{M/a}(D,F)=i_M(D+a,F)
```
on surviving subsets. Thus the point tests and their incidences
lift to the original cut. Restrict the decomposition as usual,
since connectivity cannot increase. Any new two-element side
created by regrouping two pairs is harmless. At connectivity two
the pair is independent and its two singleton points cannot both
be seen by any one opposite point.

Here is a second operation on a displayed cut $`A,B`$ of connectivity
two. Suppose $`B`$ is partitioned into points $`X,Y`$ having no common
opposite point. Replace $`B`$ by two independent markers $`x,y`$.
For $`D\subseteq A`$ and $`J\subseteq\{x,y\}`$ let $`B_J`$ be the
union of the parts represented by $`J`$ and define
```math
 r'(D+J)=r(D)+|J|-i(D,B_J).
```
This is a matroid rank. For fixed $`J`$ its increments on $`A`$ come
from contraction of $`B_J`$. The first marker adds zero or one
since it represents a point, and its increment decreases with $`D`$.
For the second, say $`y`$ after $`x`$, the subtracted increment
$`i(D,B)-i(D,X)`$ is nondecreasing in $`D`$ by submodularity
and is at most its value one at $`A`$. Finally
```math
 i(D,X)+i(D,Y)\le i(D,B)
```
since a failure would require $`D`$ a point seeing both. These
checks give all diminishing increments, each zero or one.
The rank is $`r(A)`$. An $`A`$-part alone is a basis if it is full,
extends by $`x`$ to a basis if it is middle and avoids $`X`$, and
extends by both markers to a basis if it is low. Each test is
also necessary. Here the single-marker
test requires the part to have size $`r(A)-1`$. Indeed independence
with $`x`$ requires $`i(D,X)=0`$, and $`i(D,B)=2`$ would contradict
this by saturation. As usual avoiding means zero interaction.

Replace the $`B`$ branch by two leaves with a shared neighbor.
For any surviving cut $`A_1\mid A_2+\{x,y\}`$ and subsets
$`D\subseteq A_1,F\subseteq A_2`$ one has
```math
 i'(D,F+J)=i(D,F+B_J).
```
This preserves connectivity and lifts both point tests and
incidences. Hence the result stays in our class. If we need to
avoid a single point $`X`$ the corresponding projection on $`A`$ is
simply $`(M/X)|A`$, with bases the middle parts avoiding $`X`$.

Take a smallest counterexample. Use the [initial reductions](binary-last.md#reductions)
and the [rank-three argument](bw-three.md#the-tree-and-its-boundary-spaces),
valid by minor and dual closure. In particular the rank is at
least four and every nontrivial
displayed cut has connectivity two with both defects two. Root
the cubic tree at the pair containing the specified $`h\in A_0`$,
writing $`A_0,B_0`$ for the disjoint global bases. As in [the field proof](width-fields.md#rooting-at-the-specified-element)
regroup any two sibling leaf pairs away from $`h`$ high on opposite
sides into balanced pairs. Use the same balanced, high, full,
middle and low terminology. Full and low parts of a side are
bases of its restriction and of the contraction of its complement,
respectively. Middle parts are independent one below full size and
span with the opposite side. In particular they are points.
The two possible global basis types are full with low, and
middle with middle when the two points avoid one another, by
the rank formula. A smaller projection or two-marker augmentation
admits the prescribed orders by minimality. We use augmentations
only when at least four labels are replaced.

For a balanced branch $`T`$ with initial parts $`P,Q`$, the equal-count
substitution of [the field proof](bw-three.md#equal-counts) works whenever $`P,Q`$ have no common
opposite point. Use the two-marker augmentation on the exterior
with the markers representing $`P,Q`$ and prescribe $`h`$ last.
If they move separately, the transfer order in $`T`$ lifts the
exchange. Before and after the interval the single-marker tests
are exactly the original tests. When they swap directly, both
exterior parts avoid $`P,Q`$, and a direct reversal in $`T`$ at that
state suffices. For equal profiles use a projection on the
exterior instead, and insert a direct reversal before the last
exchange. At any state with equal profiles of the two exterior
parts, a direct reversal exists by projecting $`T`$ by either one.

## Junction rules

Consider three nonsingleton sides $`D,E,F`$ at a vertex.
Each pairwise interaction is one by the defects. A point of $`D`$
is called ordinary here if it avoids both $`E,F`$.
Call the junction concurrent if some point on one of the three
sides sees both other whole sides. In that case on **each** side
the profiles induced by the other two sides coincide. Indeed if
$`X\subseteq D`$ sees both $`E,F`$, then
```math
 i(X+E,F)=i(E,F)+i(X,E+F)-i(X,E)=1.
```
Thus on $`F`$ the profiles of $`E,X,D`$ all agree by saturation.
Likewise for $`E`$. To see this also for $`D`$, the opposite points
$`E,F`$ share the witness $`X`$, so rectangularity applies.

For points $`X\subseteq D,Y\subseteq E`$, if $`X`$ is ordinary then
$`X+Y`$ is a point opposite $`F`$. It is independent across its two
parts since $`i(X,Y)=0`$. For a lower bound on $`i(X+Y,F)`$, the rank
of $`D+E+F`$ is $`r(D)+r(E)+r(F)-3`$. Replacing $`D,E`$ by $`X,Y`$
decreases that rank by at least $`r(D)-1-r(X)`$ and
$`r(E)-1-r(Y)`$ respectively, since these are the decreases with
the other sides whole. This gives $`i(X+Y,F)\ge1`$. The upper
bound follows from
```math
 i(X+Y,F)=i(X,F)+i(Y,X+F)-i(Y,X)\le1.
```
If $`Y`$ sees $`D`$, the profile on $`F`$ is that of $`D`$ because
$`i(D+Y,F)=1`$. If $`Y`$ sees $`F`$, the profile on $`F`$ is that of
$`E`$ by saturation. Conversely if a point $`Z\subseteq F`$ seeing
$`X+Y`$ sees $`D`$ then $`Y`$ sees $`D`$, and if it sees $`E`$ then
$`Y`$ sees $`F`$. Indeed in the first case $`i(D+Z,E)=1`$,
$`i(X,Z)=0`$ and $`i(Y,X+Z)=1`$, so use saturation. In the second case
$`i(E+Z,D)=1`$, so $`i(X,Y+Z)=0`$ and $`i(Y,Z)=1`$.
Thus when $`X,Y`$ are both ordinary, any point seeing $`X+Y`$ is
ordinary as well.

Consequently, take ordinary points $`X,X'`$ in $`D`$ with the same
profile, allowing $`X=X'`$, and ordinary points $`Y,Y'`$ in $`E`$
with no common opposite point. Then $`X+Y,X'+Y'`$ have no common
opposite point. Indeed any such $`Z\subseteq F`$ would be ordinary.
As all pairwise interactions among these ordinary points from
different sides vanish, $`i(X',Y'+Z)=1`$ implies $`i(X,Y'+Z)=1`$.
Now $`X+Z`$ would see both $`Y,Y'`$, impossible.

We also use that low and full contributions at a junction have
the same elementary tests as in [the field proof](width-fields.md#junctions). A low part is
independent modulo both other sides together, and a full part
spans its entire side. In particular a middle part on $`D`$ combines
with a low part on $`E`$ to be low on $`D+E`$ precisely when it avoids
$`F`$, and with a full part on $`E`$ to be full precisely when it
avoids $`E`$. With two middle parts on $`D,E`$ giving a middle union,
if the first sees $`F`$ the union has profile $`D`$ on $`F`$. If it sees
$`E`$ the union has profile $`E`$ on $`F`$. These follow by saturation,
as in the balanced-join lemma.

## Unbalanced orders

For an unbalanced branch $`U`$ with low and full parts $`K,L`$, write
```math
 v_w=(K+w,L-w)
```
when both are middle, calling $`w\in L`$ active. Say $`v_w`$ is available
if local swaps preserving low and full status can be followed by two
consecutive transfers from $`L`$, ending in $`w`$. The intervening $`L,K`$
sides are then the parts of $`v_w`$ in its displayed order.

Suppose $`U`$ has size at least four and is away from $`h`$.
If its full part lies in $`A_0`$, then an available pair with no
common opposite point suffices to solve the problem. Indeed augment
the exterior by those two points and prescribe $`h`$ first. It lies in
the low exterior part with the two markers, so cannot swap with
either first. Continue by the [unequal-count substitution](bw-three.md#unequal-counts). Use the
available order or its reversal according to which marker moves first,
holding the branch at the two middle parts between marker steps.
Moreover, whatever the side of $`h`$, two available pairs with profiles
reversing each other and having no common opposite point in either
pair suffice. We can then always use a reversed available order,
which starts with a transfer even when $`h`$ is paired with a marker.

When the exterior of $`U`$ contains at least four labels we can also
seek a local order in $`U`$ starting with a transfer, whose middle
parts on the $`K,L`$ sides respectively avoid given exterior points
$`X,Y`$ partitioning the exterior. If the points have no common
opposite point, augment $`U`$ and prescribe the marker for $`Y`$ first.
If they have the same profile, it suffices that some active $`w`$
has both parts of $`v_w`$ avoiding $`X`$. Transfer $`w`$ first, and
project $`U`$ by $`X`$ to exchange $`K+w,L-w`$ with $`w`$ last.
Before that last step the sets are $`L-z,K+z`$ for the partner $`z`$
of $`w`$. Transfer $`z`$ instead of performing the step.

**Avoidance lemma.** Suppose $`U`$ is a pair, or has a balanced child admitting a
transfer order. For any two exterior points $`X,Y`$ with no common
opposite point, some active $`w`$ has both parts of $`v_w`$ avoiding
$`X`$ or both avoiding $`Y`$. For a two-label $`U`$, failure requires
$`X,Y`$ to see its two singleton labels bijectively.

The pair case is immediate. Otherwise write $`U=W+D`$ with $`W`$
unbalanced and $`D`$ balanced. Let $`S`$ be the exterior. Orient a
transfer order of $`D`$ from the $`K`$ side first, with last transfer
$`z`$ from the $`L`$ side. By reversing, adding $`z`$ to the original
$`K`$ part of $`D`$ makes it full and taking it out of the $`L`$ part
makes that low. Thus $`z`$ is active with the two profiles of $`v_z`$
on $`S`$ given by $`D,W`$, respectively.

If avoidance fails, in every active pair one part sees $`X`$ and
the other $`Y`$. In particular $`D,W`$ have different profiles on
$`S`$, so the junction is not concurrent. Augment $`W`$ by the markers
representing $`D,S`$, which have no common opposite point. Prescribe
the latter last. Perform the local swaps in $`W`$ before the first
marker step with $`D`$ fixed. Pair the transfer corresponding to the
first marker with the first transfer in $`D`$. The $`K`$ side now has
$`D`$ low and $`W`$ middle avoiding $`S`$. The $`L`$ side has $`D`$ full
and $`W`$ middle avoiding $`D`$. Thus $`U`$ stays low and full as we
perform all intervening local swaps in both children.

The pending transfers are $`z`$ and the partner $`w`$ of the last
marker. At this point $`K+w+z`$ is full and $`L-w-z`$ low. Hence either
transfer may be first. Indeed for any low set $`R`$ for which
$`R+w+z`$ is full, the two middle parts $`R+w,R+z`$ have no common
opposite point. Such a point would make both additions dependent
over $`R`$, giving interaction at least two with the point. Apply
this to $`K`$ and $`L-w-z`$. Thus $`v_z,v_w`$ are available and
corresponding entries have no common opposite point. Under failure
of avoidance their profiles must reverse each other by rectangularity.
This solves the problem as above, proving the lemma.

## Induction away from the root

We show the following up the tree.

* Every balanced branch admits a transfer order. Its initial parts
  have no common opposite point. If larger than a pair it has two
  balanced children. Their junction
  with the exterior is concurrent and all their initial parts are
  ordinary.
* A branch high in $`A_0`$ is a pair or has three available pairs
  whose two entries have the same profile within each pair.
  Each profile sees some exterior point. The three profiles have
  no shared exterior point between any two.

For a pair, the statements concerning a transfer and absence of a
common opposite point are immediate.

### Two balanced children

Apply the [balanced-join lemma](arb-balanced.md). Its minor uses
are valid in our class. This gives the transfer and different profiles.
Augment the exterior by the two initial parts. Direct reversal by
the two child transfer orders in opposite orientations fails at a
direct marker swap only if one exterior part sees both children,
or if both exterior parts see the same child. In the latter case
the two exterior profiles coincide by rectangularity, so projection
gives a direct reversal too. Consequently one exterior point sees
both children. This gives concurrency. Neither initial part sees
this exterior point because the markers were exchangeable directly.
If an initial child part saw either neighboring side, the
corresponding parent profile would be that of an entire child,
contrary to this avoidance. Thus all four child parts are ordinary.

### A branch high in the specified basis

Write a nontrivial such branch as $`W+D`$ with $`W`$ high in $`A_0`$
and $`D`$ balanced. Its exterior is $`S`$. If $`W`$ is a pair $`x,y`$,
write $`P,Q`$ for the initial parts of $`D`$ in $`A_0,B_0`$. Pair the
first transfer in $`D`$ from $`Q`$ to $`P`$ with $`y`$, perform the local
swaps in $`D`$, and finish with its last transfer and that of $`x`$
in either order. During the local swaps $`D`$ is full on the $`A_0`$
side and low on the $`B_0`$ side. Both $`x,y`$ are ordinary since
adjoining either to a neighboring side would otherwise give
defect one. Thus these preserve the required tests. As in
[the field proof](width-fields.md#a-branch-high-in-the-basis-of-the-specified-label) the available pairs have profiles represented
respectively by
```math
 (D,W),\qquad (Q+x,P+y),\qquad (Q+y,P+x),
```
where the last choice uses the opposite labeling.
Each pair must have a common opposite point, by the unbalanced
substitution. The first gives concurrency. Since $`P`$ avoids $`W`$
by fullness and $`Q`$ avoids $`S`$ by lowness, both are ordinary.
The last two pairs therefore see only ordinary points of $`S`$, so
neither shares a witness with the first pair. They cannot share
with each other by the junction rule applied to $`P+x,Q+x`$.
This proves the assertion in this case.

Otherwise $`W`$ has the three available pairs of the second assertion.
If the junction is not concurrent, augment $`W`$ by $`D,S`$ with the
latter marker last as in the avoidance lemma. This makes the pair
with profiles $`(D,W)`$ available. It has no common opposite point
and suffices. At a concurrent junction choose an available pair in
$`W`$ whose entries avoid $`D,S`$. This is possible since the three
profiles are disjoint and $`D,S`$ are two points opposite $`W`$.
The initial parts of $`D`$ are ordinary as above.

Do the initial local swaps of the available order in $`W`$. Pair its
first transfer with the first transfer in $`D`$ from the $`B_0`$ side.
Keep $`W`$ in its two middle states while performing the local swaps
in $`D`$. The $`A_0`$ side stays full and the $`B_0`$ side low by the
avoidance choice. Finish by transferring the last $`D`$ label first,
then the last $`W`$ label. Between them we have the two equal-profile
ordinary points in $`W`$ combined with the reversed initial parts of
$`D`$. By the junction rule these have no common opposite point.
This available pair suffices, a contradiction.

### A balanced branch with two unbalanced children

Write $`W`$ for the child high in $`A_0`$, $`U`$ for the child high
in $`B_0`$, and $`S`$ for the exterior. Initial parent profiles are
those of $`W,U`$ on $`S`$. We first show direct reversal against
any two exterior middle parts $`I,J`$ avoiding both $`W,U`$.
They are ordinary. If they have a common opposite point,
projection gives the reversal, so suppose they do not.

When $`W`$ is not a pair, choose one of its three available pairs
with both entries ordinary, say $`X,Y`$ on the $`A_0,B_0`$ sides
between transfers. The exterior of $`U`$ is partitioned by
$`X+I,Y+J`$. These points have no common opposite point by the
junction rule. Use the order in $`U`$ avoiding these two points.
Perform the initial swaps in $`W`$, pair the two transfers in
$`W`$ with those of $`U`$ respectively, and perform the remaining
local swaps in $`U`$. Between the transfers the two avoidance
conditions give exactly the required basis tests.

If $`W`$ is a pair $`x,y`$, then $`U`$ is not a pair by regrouping.
Use the same construction with the two choices $`x+I,y+J`$ or
$`y+I,x+J`$ as exterior points of $`U`$. If one choice has no
common opposite point it works. Otherwise within each choice
the profiles agree. The points $`x+I,x+J`$ from the two choices
have no common opposite point by the junction rule. The avoidance
lemma applies to $`U`$ by induction on its balanced child, and gives
a local order for at least one choice. This proves direct reversal.

If $`W,U`$ have equal profiles on $`S`$, the exterior projection now
suffices. Otherwise the junction is not concurrent. For a transfer
order in the parent use $`W`$ oriented to send its two transfers
first with ordinary middle parts. This uses the reversal of an
available order as above, or either order for a pair $`W`$.
In $`U`$ augment by $`W,S`$ and prescribe $`S`$ last. Send the first
transfer of $`W`$ alone. While $`W`$ has ordinary middle parts,
do any initial local swaps in $`U`$ before its first transfer.
On the parent $`A_0`$ side $`U`$ is low and $`W`$ avoids $`S`$, and on the
$`B_0`$ side $`U`$ is full and $`W`$ avoids $`U`$. Pair the second transfer
in $`W`$ with the first in $`U`$. During the remaining local swaps of
both children the $`A_0`$ side has $`W`$ low and $`U`$ avoiding $`S`$,
the $`B_0`$ side has $`W`$ full and $`U`$ avoiding $`W`$. Finish with the
second transfer in $`U`$. This transfer order and direct reversal
give a full solution by the equal-count substitution. This excludes
two unbalanced children and proves the induction.

## Root

If the pair containing $`h`$ is balanced, pair the transfers of the
opposite balanced branch with the other root label and then $`h`$.
Otherwise write the pair $`Y=\{h,z\}`$, both in $`A_0`$. Its opposite
branch has a child $`U`$ high in $`B_0`$ and a balanced child $`D`$.
Write
```math
 A_0=K+P+h+z,\qquad B_0=L+Q
```
where $`K,L`$ are the low and full parts of $`U`$ and $`P,Q`$ the
parts of $`D`$. The labels $`h,z`$ are ordinary by the defect bound.
The original bases imply $`P`$ avoids $`Y`$ and $`Q`$ avoids $`U`$.

First seek an order in $`U`$ starting with a transfer and avoiding
$`Q+z,P+h`$ on its middle $`K,L`$ sides. Start with $`h`$ paired with
the initial transfer from $`Q`$ in $`D`$. Make the internal swaps of
$`D`$ and pair its last transfer with the first one in $`U`$.
Until the second transfer of $`U`$ the two exterior parts are the
specified points. Pair the second transfer with $`z`$ and complete
any remaining swaps of $`U`$. During the transfer order in $`D`$
its full part combines with the low part of $`U`$ and $`z`$, and
its low part with the full part of $`U`$ and $`h`$, all valid by
ordinariness.

Thus we may assume $`Q+z,P+h`$ have a common opposite point $`C`$
in $`U`$. This forces $`P,Q,C`$ ordinary. Indeed if $`Q`$ saw $`Y`$,
then $`Q+z`$ would have the profile of $`Y`$ on $`U`$, so $`C`$ would
see $`Y`$. The converse in the junction rules applied to $`P+h`$
would then make $`P`$ see $`Y`$, impossible. If $`P`$ saw $`U`$, then
$`P+h`$ would have the profile of $`D`$, so $`C`$ would see $`D`$,
forcing $`Q`$ to see $`U`$. This proves the assertion.

When $`D`$ is a pair, also try the points $`P+z,Q+h`$. Pair $`h`$
with the first transfer in $`U`$ and $`z`$ with its second, with $`D`$
unchanged. Complete any remaining local swaps in $`U`$ and finally swap $`P,Q`$.
This works since $`P,Q`$ are ordinary. The first point $`P+z`$ of
this choice has no common opposite point with $`Q+z`$, by the
junction rule. Here $`U`$ is larger than a pair by the rank bound.

When $`D`$ is larger let its children have initial parts $`P_i,Q_i`$
for $`i=1,2`$. They are ordinary at their own junction by induction.
Put
```math
 R=Q_1+P_2,\qquad T=P_1+Q_2.
```
These are middle parts of $`D`$ and neither shares an opposite point
with $`Q`$ by the junction rule with one child fixed. Try the two
choices of points on the exterior of $`U`$
```math
 (R+z,T+h),\qquad (T+z,R+h).
```
For the first, pair $`h`$ with the first transfer in child one
from $`Q_1`$, make its internal swaps, then pair its last transfer
with the first in $`U`$. Pair the second transfer in $`U`$ with the
first transfer in child two from $`P_2`$, make its internal swaps,
then pair its last transfer with $`z`$. Finish the local swaps
in $`U`$. While either child is transferring, $`D`$ is full on one
side and low on the other because the stationary child is ordinary.
This gives bases with the low and full parts in $`U`$, respectively,
and one root label on each side, since $`h,z`$ are ordinary.
The other choice interchanges the two children.

Neither $`R+z`$ nor $`T+z`$ shares an opposite point with $`Q+z`$.
Indeed such a point $`C'`$ would be ordinary since $`Q,z`$ are.
Then $`C'+z`$ would see $`Q`$ and one of $`R,T`$, impossible.

Each listed choice partitions the exterior of $`U`$ into points.
If any choice has no common opposite point, the augmentation of
$`U`$ works. Otherwise the profiles within each choice agree.
For $`|U|\ge4`$ the avoidance lemma applied to the first points
of the first two choices supplies the projected order for one of
them. This is valid because the balanced child of $`U`$ admits a
transfer order.

Finally if $`U`$ is itself a pair, $`D`$ is larger by the rank bound.
To block all three choices, one label of $`U`$ must see the first
choice and the other label $`u`$ must see both remaining choices.
In particular $`u`$ sees $`R+z`$ and $`R+h`$. But $`u`$ is ordinary at
the junction $`U,D,Y`$, so $`u+R`$ is a point opposite $`Y`$.
Since $`u`$ avoids $`R,h,z`$ and $`h,z`$ avoid $`R`$, the same rank
equalities give $`i(u+R,z)=i(u+R,h)=1`$. No point opposite an
independent pair sees both labels. This contradiction finishes
the proof.
