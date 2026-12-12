# Prescribing the last exchange in characteristic two at branch-width three

**Theorem.** Let a finite matroid be representable over a field of
characteristic two, and have branch-width at most three, in the convention
of [the binary result](binary-last.md#reductions). Then for any two
bases, a [full exchange](../README.md#the-open-problem) exists with
any specified occurrence last.

## The tree and its boundary spaces

Fix the field, and suppose there is a counterexample of minimum ground-set
size. Write $`h`$ for the specified element. As in
[the binary reductions](binary-last.md#reductions), using minor and dual
closure, the ground set is partitioned into the two bases, and
```math
 d(D)=2r(D)-|D|\ge2
 \qquad(2\le|D|\le |E|-2).
```
Ranks one and two are immediate by symmetric exchange. In rank
three choose two disjoint pairs of initial symmetric partners,
one containing $`h`$. To see this, put $`h`$ in the first basis.
If $`h`$ has two or more partners, first choose a partner pair
at any other element of that basis. Otherwise choose a pair at
a column other than the unique partner of $`h`$. In both cases a
disjoint pair at $`h`$ exists. Use the pair missing $`h`$ first and
the pair containing $`h`$ last. Swapping the remaining labels in
the middle works by complementation of the state reached by the
$`h`$ pair alone. Hence the rank is at least four.

In a cubic branch decomposition, every edge with at least
two leaves on either side has connectivity exactly two and both defects
two, since they sum to twice the connectivity. In particular both
sizes are even.

Write $`V_U`$ for the column span of any set $`U`$. At such an edge
$`S,T`$ let $`s,t`$ be the ranks and put $`W=V_S\cap V_T`$, a plane.
By a point we mean a one-dimensional subspace. On either side call
a basis full, a basis modulo $`W`$ low, and an independent set one
below full size spanning with $`W`$ middle. Its direction $`f(I)`$ is
the point $`V_I\cap W`$. A global basis consists either of a full
and a low set, or of two middle sets of different directions. This
follows by requiring the two spans to be complementary.

Whenever $`h\in S`$ and $`|T|\ge4`$, the theorem holds on $`S`$ augmented
by any two distinct points of $`W`$ as new columns, and on $`S`$ projected
modulo any point of $`W`$. Indeed in the augmentation replace the branch
$`T`$ by two leaves sharing a neighbor. The connectivity of every
surviving cut on the $`S`$ side stays unchanged, since $`V_T`$ contributes
exactly $`W`$ to intersections with subspaces of $`V_S`$. Cuts within the
new branch have connectivity at most two. The projection follows by
contracting one new point and deleting the other. These matroids are
smaller. The same constructions on $`T`$ are available when $`|S|\ge4`$.

We will use the following substitutions. A local order on $`T`$ consists
of swaps between the two parts and transfers from one part to the other.
Each original label moves once. A transfer is paired with an opposite
transfer on $`S`$. Reversing an entire order from the same starting
partition visits the complementary states in reverse order, so either a
first or a last occurrence of $`h`$ suffices.

## Equal counts

Suppose the two parts $`U,V`$ of $`T`$ are middle sets with directions
$`a,b`$, respectively. The following two constructions suffice when
$`a\ne b`$.

* For distinct $`p,q`$ outside $`\{a,b\}`$, reverse $`U,V`$ by local swaps
  through middle sets, whose first direction avoids $`p`$ and second
  avoids $`q`$. Call this a direct reversal.
* Transfer one element of $`U`$ to the second part, perform local swaps,
  and transfer an element of $`V`$ back to complete the reversal. Between
  transfers the first part must be low and the second full.
  Reversal supplies the opposite orientation.

Indeed let $`I,J`$ be the corresponding parts of $`S`$. Take an exchange
of $`I+a,J+b`$ prescribing $`h`$ last. If the extra columns swap directly,
the current $`S`$ directions $`p,q`$ avoid both $`a,b`$, so insert the direct
reversal at that step. For $`p=q`$ use the exchange on $`T`$ projected
modulo $`p`$, which gives the same conclusion. If the extra columns
move separately, remove them and use their partners for the transfers.
Between their moves one exterior part is full and the other low, so
the local swaps on $`T`$ can be made immediately after the first transfer.
The step involving $`h`$ is still last.

For $`a=b`$ use an exchange of $`I,J`$ projected modulo $`a`$, prescribing
$`h`$ last. A direct reversal at any state before that last step suffices,
including the projected construction if $`p=q`$. We will also use a case
where the only possible failures of direct reversal are
$`(p,q)=(c,d),(d,c)`$ for fixed distinct $`c,d`$. If no state works,
including the terminal state whose directions reverse the initial ones,
some exterior swap changes both directions. For that swap $`x,y`$,
with $`x`$ in the first part, first send $`y`$ to that part. This gives
a full and a low set. Indeed the new first direction differs from
the old, so adjoining $`y`$ spans the whole space. Removing $`y`$ from
the second part leaves a low set, since otherwise the old direction
would persist. Use the second construction, pairing its transfers
with $`y,x`$ in that order. If the swap was last, choose which of its
two labels goes second so that $`h`$ stays last, using the opposite
orientation if needed.

## Unequal counts

Write the global bases as $`R+K,J+L`$, with $`R,J`$ full and low in
$`S`$, and $`L,K`$ full and low in $`T`$. For each $`w\in L`$ for which
both sets are middle, write
```math
 v_w=(f(K+w),f(L-w)),\qquad (a,b)^*=(b,a).
```
Order directions on $`T`$ by listing the part originally containing
$`L`$ first. A pair $`v_w`$ is available if we can perform local swaps
preserving the full and low tests, then two consecutive transfers
from $`L`$ to $`K`$, ending with $`w`$. Thus the directions between
transfers are $`v_w`$. Reversing gives consecutive transfers starting
with $`w`$, with directions $`v_w^*`$.

For any available $`v_w=(a,b)`$ with distinct entries, take an exchange
of $`R,J+a+b`$ with $`h`$ first. If $`h`$ swaps locally on $`S`$, use the
available order or its reversal according to which extra column
moves first. When $`b`$ moves first the exterior directions, in the
order of the parts originally containing $`J,R`$, avoid $`a,b`$
respectively throughout the interval between extra columns.
Replace their steps by the transfers and hold the intervening sets
on $`T`$ fixed during that interval. When $`a`$ moves first use $`v_w^*`$
instead. Preserve the initial local swap of $`h`$ by doing it before
any other local swaps.

It remains to consider $`h\in R`$ with $`J+h,R-h`$ both middle, since only
then can $`h`$ swap with an extra column on the first step. Call such an
$`h`$ active, and put $`u=(p,q)=(f(J+h),f(R-h))`$. Say a pair is compatible
with $`u`$ if it differs from $`u`$ in both coordinates. We have the
following sufficient tests.

1. Some available pair with distinct entries is incompatible with $`u`$.
   Indeed only the reversed pair can then be used if $`h`$ swaps with
   an extra column first, and its order starts with a transfer.
2. For an available pair $`v`$ of distinct entries there is also a
   local order starting with a transfer, with all intervening
   directions compatible with $`u`$, giving $`v`$ just before the
   second transfer. Use this order if the orientation $`v`$ is
   required, doing the intervening local swaps immediately after
   the step of $`h`$, and otherwise use the reversed consecutive
   construction.
3. An available pair equals $`(d,d)`$ compatible with $`u`$. Use its
   reversal, pairing the first transfer with $`h`$. In the projection
   of $`S`$ modulo $`d`$, exchange $`J+h,R-h`$ prescribing $`h`$ last.
   Perform all but the final step with $`T`$ fixed. Just before that
   step the sets are $`R-z,J+z`$, where $`z`$ is the partner of $`h`$.
   Use $`z`$ for the second transfer, then finish the local swaps
   on $`T`$.

Each test preserves the specified first occurrence of $`h`$.

## A four-leaf branch

Consider any four-leaf branch $`Q`$ away from $`h`$. It is a quad,
since it has rank and dual rank three and there are no smaller
circuits or cocircuits. With respect to its boundary plane $`H`$,
normalize its four columns to $`v+u_i`$ for $`u_i\in H`$, $`v\notin H`$.
Indeed each column is outside the opposite span by the defect bound
on adjoining it to the opposite side. No three affine points $`u_i`$
are collinear. Each pair gives the direction of $`u_i-u_j`$, and
pairs sharing a label give different directions. The only possible
coincidences are on opposite pairs. If two of the three partitions
into opposite pairs give equal directions within each partition,
the four points form a parallelogram. Its diagonals are also parallel
in characteristic two, so all three partitions then have this
equality.

For equal counts the two initial directions are $`a,b`$. Each other
partition gives both orientations of the two directions as possible
intermediate states in a two-swap reversal. Directions of distinct
partitions are disjoint. For distinct $`p,q`$ the two orientations of
a partition with unequal directions cannot both fail the direct test.
Thus direct reversal can fail only if both other partitions give
equal directions within each, and $`p,q`$ are those two colors in
some order. In that case $`a=b`$ by the parallelogram observation.
The transfer construction is immediate because every singleton
is low and every triple full. The equal-count argument therefore
settles this case.

For unequal counts label the singleton $`0`$ and the triple $`1,2,3`$.
All three pairs $`v_i`$ are available. To reserve $`i`$ for the last
transfer, first swap $`0`$ for either of the other two elements, then
make the two transfers. The first entries of the $`v_i`$ are distinct,
and so are their second entries. If some pair has distinct entries,
at least two do, by the parallelogram observation. This suffices
already for an inactive $`h`$. For an active $`h`$ assume tests 1 and
3 fail, so all pairs with distinct entries are compatible and all
diagonal pairs incompatible. Some $`v_z^*`$ is compatible since at
most two indices are excluded. Choose $`w\ne z`$ with $`v_w`$ having
distinct entries. Transfer $`z`$, swap the remaining triple element
other than $`w`$ with $`0`$, then transfer $`w`$. This is test 2.
If all three pairs are diagonal and $`h`$ is active, test 3 works
by choosing a point different from $`p,q`$.

Hence every four-leaf branch away from $`h`$ has counts one and three,
with all three opposite pairs parallel. We finish by combining one
or two such branches.

## A branch with six or eight leaves

Every leaf has a partner leaf at the same internal vertex. Indeed
the two other sides at that vertex have odd total size, so one is
a singleton by the parity of nonsingleton cuts. Root the decomposition
at the pair containing $`h`$. Its opposite branch has at least six
leaves. A minimal branch $`T`$ away from this pair with more than
four leaves has children of sizes four and two, or four and four.
Indeed the branch and its children all have even size by parity,
since the opposite side $`S`$ contains at least the root pair.
Even when $`S`$ is just a pair all substitutions used below apply.
The only one needing four exterior labels projects $`T`$ when
the exterior has equal middle directions, impossible for a pair.

At the joining vertex write $`H_0,H_1,H_2`$ for the three boundary planes
of $`S`$ and the two children, so $`H_0=W`$. They lie in a common
three-dimensional space $`Z`$. To see this, in each incident span
choose a complement to its boundary plane. The three complements
are in direct sum with one another and with the sum of the planes,
by the definition of a boundary. If the three ranks are $`r_i`$,
then the whole rank is $`\sum r_i-3`$ by the three defect equalities.
Subtracting $`\sum(r_i-2)`$ gives dimension three. Any two planes
are distinct, since otherwise the third is not spanned by the other
two.

Thus in computing ranks each nonempty part of a quad contributes
one private dimension and, inside $`Z`$, respectively nothing, its
pair direction, or its whole boundary plane according as the part
has size one, two, or three. A two-leaf child spans its boundary
plane and contributes its columns directly.

### Two quads

Call the children $`Q,D`$. Their triples must lie on opposite sides,
since $`t=5`$. Write the first part of $`T`$ as a triple of $`Q`$ and
a singleton of $`D`$, and the other as the opposite. Their directions
are $`a=H_1\cap H_0`$ and $`b=H_2\cap H_0`$.

For direct reversal, swap one element of each triple with the other.
We may choose the pair point $`c`$ of $`Q`$ arbitrarily and then
the pair point $`d`$ of $`D`$ so that both $`c,d,p`$ and $`c,d,q`$ span
$`Z`$. Indeed $`p,q`$ avoid $`a,b`$, so each forbids at most one of
the three choices of $`d`$. The points $`c,d`$ are the same on both
sides. Swap two more original triple elements across the children,
then swap the two unmoved elements of each child internally. The
last three steps leave the directions reversed.

For the transfer construction send one member of the first triple
to the second part, choosing the resulting pair point outside
$`H_0`$ and $`H_2`$. At most two choices are excluded. This gives a
low first part and a full second part. Swap the singleton of $`D`$
with a triple member there, then exchange a remaining original
triple member of $`Q`$ for a second original triple member of $`D`$.
Choose the two moved triple members of $`D`$ so that their pair
point lies outside $`H_0`$ and $`H_1`$. Again the first part is low
and the second full. Make the internal swap on $`Q`$ and finish with
the transfer of the remaining original triple member of $`D`$.
This settles the two-quad case.

### One quad and a pair

Let the children be $`Q`$ and $`\{x,y\}`$ with planes $`H_1,H_2`$.
Neither $`x`$ nor $`y`$ lies on $`H_0`$ or $`H_1`$, by the defect bound
on adjoining it to $`S`$ or $`Q`$. Each induces a bijection from the
points of $`H_1`$ to those of $`H_0`$, sending $`c`$ to
$`\langle c,x\rangle\cap H_0`$ or $`\langle c,y\rangle\cap H_0`$.
Use the first identification and call the second map $`\pi`$ in these
coordinates. Set
```math
 e=H_1\cap H_0,\qquad b=H_1\cap H_2 .
```
Then $`\pi`$ fixes precisely $`e,b`$, possibly coincident. Indeed if the
images agree, either the input point is already in $`H_0`$ or the
two planes through it and its common image coincide, so they contain
$`x,y`$ and the point is $`b`$. Conversely both indicated points work.

Every triple in $`T`$ is middle. A triple in $`Q`$ has direction $`e`$,
a triple containing $`x,y`$ has direction $`b`$ under our identification,
and a pair of $`Q`$ with point $`c`$ gives direction $`c`$ with $`x`$ and
$`\pi c`$ with $`y`$. The low two-sets whose complements are full are
precisely the mixed pairs of one quad element and one of $`x,y`$,
and the quad pairs with point outside $`\{e,b\}`$. These assertions
follow from the contributions in $`Z`$, using equality of opposite
pair points.

For equal counts the two parts of $`T`$ are the quad triple and the
singleton with $`x,y`$. For direct reversal swap a triple member with
the singleton. The next swap sends another triple member across
for $`x`$, giving directions $`c,\pi c`$, where $`c`$ can be any of the
three quad pair points by choosing the remaining triple member.
Avoid the two possible obstructions $`c=p,\pi c=q`$. The last swap
completes the reversal. For the transfer construction send one
triple member across, leaving a quad pair of point outside
$`\{e,b\}`$. Swap the two remaining triple members successively for
$`x`$ and the quad singleton, keeping mixed pairs on the low side.
Finish by transferring $`y`$ back.

For unequal counts $`L`$ consists of the quad triple $`1,2,3`$ and
$`x`$, while $`K`$ consists of its singleton $`0`$ and $`y`$, after naming
the two columns accordingly. Let $`c_i`$ be the point of the pair
$`0,i`$. We have
```math
 v_i=(\pi c_i,c_i),\qquad v_x=(b,e).
```
To make $`v_i`$ available swap $`x,y`$, then $`0`$ with a triple member
other than $`i`$, then make the transfers ending with $`i`$. To make
$`v_x`$ available choose $`i`$ with $`c_i`$ outside $`\{e,b\}`$.
Swap $`0`$ with a triple member other than $`i`$, then the third triple
member with $`y`$. This leaves the low quad pair of point $`c_i`$.
Transfer $`i`$, then $`x`$.

At least one $`v_i`$ has distinct entries since $`\pi`$ has at most
two fixed points. We can thus assume $`h`$ active, all pairs with
distinct entries compatible with $`u`$, and all diagonal pairs
incompatible. If $`e\ne b`$, choose $`z`$ among $`1,2,3`$ with $`v_z^*`$
compatible, by the two exclusions. Transfer $`z`$, swap a remaining
triple member for $`y`$, and the other for $`0`$, then transfer $`x`$.
Both intermediate swaps give directions $`b,e`$, so test 2 applies.

If $`e=b`$, either $`p=e`$ or $`q=e`$ by incompatibility of $`v_x`$.
At least two of the $`v_i`$ have distinct entries, and among those
at most one reversed pair is incompatible with $`u`$, since both
entries avoid $`e`$. Choose distinct $`z,w`$ among them with $`v_z^*`$
compatible. Transfer $`z`$, swap $`x,y`$, swap the original triple
member other than $`z,w`$ for $`0`$, and transfer $`w`$. The directions
between the transfers are $`v_z^*,v_z,v_w`$ in order. Test 2 again
applies, finishing the proof.
