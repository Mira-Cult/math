# The prescribed last exchange at branch-width three over the ternary field

**Theorem.** Every finite ternary matroid of branch-width at most three
has the [prescribed-last property](regular-last.md).

Take a minimum counterexample, with specified element $`h`$.
Use [the tree, boundary planes and substitutions](bw-three.md#the-tree-and-its-boundary-spaces)
from the characteristic-two proof. All arguments up to the
four-leaf branch there are field independent. We use the same
notation, including full, low and middle parts and the three
[unequal-count tests](bw-three.md#unequal-counts). In the equal-count
substitution when $`a=b`$, the same proof works if all possible direct
failures with $`p\ne q`$ have a particular point $`e`$ as one coordinate.
Indeed if there is no successful state, $`e`$ must change sides somewhere
along the exterior exchange. At that step both coordinates change,
exactly as required for the transfer construction.

## Four-leaf branches

A branch $`Q`$ of four leaves away from $`h`$ is a quad. Again its columns
have the form $`v+u_i`$, with the $`u_i`$ in the boundary plane, no three
collinear. Write $`d_{ij}`$ for the direction of $`u_i-u_j`$. Only
opposite pairs can have equal directions. Since there are six pairs
and four points of the projective line, at least two partitions into
opposite pairs have equal directions within each partition. The four
points form a parallelogram, and its diagonals have distinct directions
since the characteristic is odd. All four directions are used.

When $`Q`$ has counts two and two the partition must be the diagonal
one. Otherwise one alternative partition gives distinct directions
and the [four-leaf argument](bw-three.md#a-four-leaf-branch) supplies
a direct reversal and the transfer construction.

For counts one and three write $`0`$ for the singleton and $`i=1,2,3`$
for the triple members. Each pair of directions
$`(d_{0i},d_{jk})`$, $`\{i,j,k\}=\{1,2,3\}`$, is available since
we can make the internal swap before the transfers. There is a
pair with distinct entries, so $`h`$ must be active. In particular
it belongs to the basis opposite the triple. Neither diagonal
output can be compatible, by test 3. Thus the two exterior directions
for $`h`$ in the unequal-count tests are the two side directions of
the parallelogram, in some order.

Choose a minimal branch $`T`$ away from $`h`$ with more than four leaves.
It has six or eight leaves. Use $`H_0,H_1,H_2`$ for the three planes
in the [three-dimensional space at the junction](bw-three.md#a-branch-with-six-or-eight-leaves).
A quad part of size one, two or three contributes its one private
dimension and respectively nothing, its pair point or its whole plane
to the central calculation.

## A quad and a two-element child

Let $`Q`$ have plane $`H_1`$ and let $`x,y`$ span $`H_2`$. Use the
identification of $`H_1,H_0`$ via $`x`$, the map $`\pi`$ via $`y`$,
and the points $`e=H_1\cap H_0`$, $`b=H_1\cap H_2`$ from
[the six-leaf calculation](bw-three.md#one-quad-and-a-pair).
It applies over this field as well. In particular $`\pi`$ fixes exactly
$`e,b`$, so it is a three-cycle on the other points if $`e=b`$.
A triple in $`Q`$ gives direction $`e`$, a triple with $`x,y`$ gives $`b`$,
and a quad pair of point $`z`$ with $`x`$ or $`y`$ gives $`z`$ or $`\pi z`$.
A mixed two-set consisting of one quad label and one of $`x,y`$
is low with full complement. A quad pair has this property when
its point avoids $`e`$ and its opposite pair point avoids $`b`$.

### Equal counts

If one part is a quad triple, the constructions in the six-leaf
calculation still work. In direct reversal, after the singleton swap
and the swap for $`x`$, the two directions each range injectively over
the three choices for the remaining original triple member. Hence
$`p,q`$ exclude at most two choices. For the transfer construction
choose the remaining quad pair low with full complement. The tests
just given exclude at most two choices again.

Otherwise write the initial parts as $`12+x,34+y`$, using numbers for
the members of $`Q`$ and interchanging $`x,y`$ if needed. Write
$`\alpha=d_{12},\beta=d_{34}`$, so $`\alpha\ne\beta`$. Transfer
$`1`$, swap $`2`$ for $`3`$, then $`x`$ for $`y`$, then transfer $`4`$ back.
The low side is always mixed.

For direct reversal we can arrange intermediate directions $`e,b`$
in either order. For example swap $`x`$ for $`3`$, then $`1`$ for $`4`$,
then $`2`$ for $`y`$. Exchanging the roles of the two parts gives the
other order. For distinct $`p,q`$ this works unless $`e=b`$ is one
of $`p,q`$. The initial directions are $`\alpha,\pi\beta`$. If
equal we have already met the modified equal-count criterion.

Suppose they differ and $`e=b`$ occurs in $`p,q`$. Then $`e`$ differs
from $`\alpha,\beta`$, and is one of the two side directions.
Call the other $`d`$. The three-cycle must send $`\beta`$ to $`d`$,
$`d`$ to $`\alpha`$, and $`\alpha`$ to $`\beta`$. Hence $`p,q`$ are
$`e,\beta`$ in some order. Exchange quad members to give the two
pairs of point $`d`$. Swap $`x,y`$, then complete the quad reversal.
The intermediate directions $`d,\alpha`$ and $`\alpha,d`$ work.

### Unequal counts with a triple in the quad

Write $`L=123+x`$ and $`K=0+y`$. Put $`D_i=d_{0i},F_i=d_{jk}`$ for the
three choices of $`i`$ above. Then
```math
 v_i=(\pi D_i,F_i),\qquad v_x=(b,e).
```
All are available. For $`v_i`$ first swap $`x,y`$, then swap $`0`$ with
a triple member other than $`i`$, and finish with consecutive transfers
ending in $`i`$. For $`v_x`$ leave a low quad pair with full complement
by swapping $`0`$ for one triple member and $`y`$ for another.
Transfer the remaining triple member, then $`x`$. At most two choices
of the remaining member are excluded.

If $`e\ne b`$, we can assume $`h`$ active and $`v_x`$ compatible with
its directions $`u=(p,q)`$. Some $`v_z^*`$ is compatible since both lists
are injective. Transfer $`z`$, swap a remaining triple member for $`y`$
and the other for $`0`$, and transfer $`x`$. Both intervening swaps
give the directions $`b,e`$, as required by test 2.

Suppose $`e=b`$. For the two paired side directions $`d`$ of $`Q`$,
the corresponding $`v_i`$ are $`(\pi d,d)`$, so at least one has
distinct entries. Thus $`h`$ is active and one of $`p,q`$ equals $`e`$
by test 3 for $`v_x`$. Relative to the quad alone the two exterior
directions of $`h`$ are $`p,\pi^{-1}q`$ in some order. Indeed the parts
on the other side of the quad after sending $`h`$ include $`x`$ with
the exterior set of direction $`p`$ and $`y`$ with that of direction $`q`$.
These are therefore the two side directions by the four-leaf argument.
Write them $`e,d`$. For the diagonal pair put $`D_i=\alpha,F_i=\beta`$,
so the four directions are $`e,d,\alpha,\beta`$. If
$`\pi\alpha=\beta`$, the diagonal output $`(\beta,\beta)`$ works
unless $`p`$ or $`q`$ equals $`\beta`$. But $`p`$ is $`e`$ or $`d`$ and $`q`$
is $`e`$ or $`\pi d`$, both different from $`\beta`$. Otherwise
$`\pi\alpha=d,\pi d=\beta`$, so $`(d,\beta),(\beta,d)`$
are both available. These two opposite pairs give the desired order
for either orientation of the exterior markers, since reversing
each local order starts with its first transfer.

### Unequal counts with two diagonal pairs in the quad

Write $`L=34+x+y`$, $`K=12`$, with $`\alpha=d_{12}`$ and $`\beta=d_{34}`$.
Here $`\alpha\ne e,\beta\ne b`$. We have
```math
 v_3=v_4=(e,b),\qquad v_x=(\alpha,\pi\beta),
 \qquad v_y=(\pi\alpha,\beta).
```
To make each pair available, reserve its label and one of the other
kind (one quad member and one of $`x,y`$) for the two final transfers.
Swap the other two labels into $`K`$, starting with the one outside
$`Q`$. The low sets after both swaps are mixed.

If $`e=b`$, the point $`e`$ is a side direction of the parallelogram.
The six labels form three pairs spanning $`e`$, of which the two
quad pairs are split and $`x,y`$ are both in $`L`$. Regroup them into
a four-leaf child consisting of $`x,y`$ and one split pair, with
the other split pair as the two-leaf child. This is again a
decomposition of width at most three. The new four-set has rank
three since the two pair spans share $`e`$ and are distinct by
the defect bound. Its complement has rank $`s+1`$, where $`s`$ is
the rank outside $`T`$, since the remaining pair spans $`e`$ and
is not contained in the outside span. Thus this is the preceding
case with a triple in the quad.

If $`e\ne b`$, assume $`h`$ active with $`p\ne e,q\ne b`$ by test 1.
If $`v_x^*`$ is compatible, transfer $`x`$, swap $`y`$ with $`1`$,
swap $`3`$ with $`2`$, then transfer $`4`$. The two intervening swaps
give $`e,b`$, proving test 2. Similarly for $`v_y^*`$. If neither
is compatible,
```math
 (p=\pi\beta\text{ or }q=\alpha),\qquad
 (p=\beta\text{ or }q=\pi\alpha).
```
We cannot have both equalities for $`p`$ since $`\beta\ne b`$ and
$`p\ne e`$, or both for $`q`$ since $`\alpha\ne e`$ and $`q\ne b`$.
Hence $`p,q`$ are distinct and both avoid $`e,b`$. Transfer $`3`$ first
and $`4`$ last. In between exchange $`x,y`$ for $`1,2`$ in two swaps.
The first swap can give $`d,\pi d`$ in either order for either side
direction $`d`$. If these points are distinct one orientation works,
and if equal they are a fixed point $`e`$ or $`b`$. This gives test 2.

## Two quad children

Write $`Q,D`$ for these children, $`c=H_1\cap H_2`$ and
$`d_i=H_i\cap H_0`$. We may exclude concurrency $`c=d_1=d_2`$ with
$`c`$ a side direction of either quad. Indeed split that quad into
its two pairs spanning $`c`$ and join one pair to the opposite quad.
This displays a six-leaf branch. Its rank is four because the pair
span and opposite quad span intersect in $`c`$, and its complement
again has rank $`s+1`$. All other new cuts have a two-element side.
So the preceding cases apply.

Two unbalanced children must have triples on opposite sides since
the full rank on $`T`$ is five. This is impossible by the four-leaf
argument, which would put $`h`$ opposite both triples.

Suppose both children are balanced, with pair directions $`p_i,q_i`$
on the two sides, respectively. Thus $`p_i\ne q_i`$. Direct reversal
is possible by combining the transfer orders of the two quads in
opposite orientations. Pair their first transfers as one swap,
make their internal swaps, and pair their last transfers.
The two directions between these swaps are $`d_1,d_2`$ in either
order. For distinct $`p,q`$ this works unless the planes are concurrent
and $`c`$ occurs in $`p,q`$. But in the concurrent case both quads have
$`c`$ among their diagonal directions, by the initial exclusion.
They cannot supply $`c`$ to the same part since that part would be
dependent. Hence both initial directions of $`T`$ are $`c`$.
This also shows we only need a transfer construction when the
planes are not concurrent and the initial directions are different.

To begin the transfer construction by transferring from one quad
and holding the other, say $`i`$, we need $`p_i\ne d_i,q_i\ne c`$.
To end with $`i`$ held we need $`q_i\ne d_i,p_i\ne c`$. These tests
ensure the parent's low and full conditions, respectively. Some
quad can be held initially. Otherwise, up to interchange,
$`p_1=d_1,q_2=c`$, since the $`p_i`$ cannot both be $`d_i`$ and the
$`q_i`$ cannot both be $`c`$. But this makes both parent directions
$`d_1`$. Likewise some quad can be held at the end. Each quad passes
at least one of its holding tests, using $`d_i\ne c`$ and
$`p_i\ne q_i`$. Thus different quads may be held at the two ends.
Perform their transfer orders in succession, pairing the last
transfer of the first with the first transfer of the second as
one swap.

Finally let $`Q`$ have a triple in $`L`$ and a singleton in $`K`$ and
let $`D`$ be balanced with pair points $`r`$ in $`L`$, $`z`$ in $`K`$.
Then $`r\ne c,z\ne d_2`$. Concurrency would make $`c`$ a side direction
of $`D`$, already excluded. We obtain an available pair
$`(d_2,d_1)`$ as follows. Swap the quad singleton for a triple member,
then exchange another member of that triple for a member of $`D`$ in
$`K`$. Choose the two triple members to make the resulting $`Q`$ pair
point on the initially full side avoid $`c`$, and the opposite one
avoid $`d_1`$. Each condition excludes at most one of the three choices.
The full and low tests therefore hold. Make the internal swap on $`D`$,
then transfer the remaining original triple member of $`Q`$ and finally
the remaining original $`L`$ member of $`D`$.

By test 1 assume $`h`$ active with $`p\ne d_2,q\ne d_1`$.
This time transfer a triple member of $`Q`$ first. Choose it so
the resulting pairs on both sides give middle sets avoiding $`p,q`$.
On the initially full side the pair of $`D`$ supplies $`r\ne c`$.
If $`r\ne d_2`$, intersecting the plane of $`r`$ and the $`Q`$ pair
point with $`H_0`$ is a projective bijection, excluding at most one
choice. If $`r=d_2`$, avoid the one possible $`Q`$ point $`d_1`$, leaving
direction $`d_2`$. On the other side $`z\ne d_2`$ and the same
bijection argument works unless $`z=c`$, when avoiding $`c`$ on $`Q`$
gives direction $`d_1`$. Thus a choice exists. Swap another triple
member for an original $`K`$ member of $`D`$. The intermediate directions
are now $`d_2,d_1`$. Make the internal swaps of $`Q,D`$ at these counts
and finish by transferring the remaining original $`L`$ member of $`D`$.
This is test 2, and finishes the proof.
