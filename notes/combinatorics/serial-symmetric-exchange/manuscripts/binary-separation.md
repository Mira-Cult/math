# Exchanging across a binary 3-separation

Let $`M`$ be a finite binary matroid with ground set partitioned into
bases $`A,B`$. Assume every proper minor has the
[prescribed-last property](regular-last.md) and
```math
 2r_M(X)-|X|\ge2\qquad(2\le|X|\le|E(M)|-2).
```
These conditions hold in a smallest binary counterexample to
the prescribed-last property by the
[defect reductions](binary-last.md#reductions).

**Theorem.** Suppose $`S,T`$ partition the ground set, $`|S|,|T|\ge4`$
and $`\lambda_M(S)=2`$.

1. If $`|A\cap S|=|B\cap S|`$, the [full exchange](../README.md#the-open-problem)
   can be arranged with any specified occurrence last.
2. If the two counts differ and one side has at most twelve elements,
   the full exchange exists. More generally, in this case it suffices
   that on one side the two extra columns defined below can be moved
   consecutively.

Put $`s=r(S)`$, $`t=r(T)`$. Since the two defects across the cut sum
to four, they are both two. Thus $`|S|=2s-2`$, $`|T|=2t-2`$, and
$`r(M)=s+t-2`$. Write $`A=R\sqcup K`$, $`B=J\sqcup L`$ with
$`R,J\subseteq S`$ and $`K,L\subseteq T`$.

## Two extra columns

Use a binary representation, with $`W=\langle S\rangle\cap\langle T\rangle`$
and $`H=W-\{0\}`$. Thus $`H`$ has three points. On the $`T`$ side we may
use either of the following matroids as proper minors, up to relabeling.

* Adjoin any two distinct points of $`H`$ as new columns to $`T`$.
* Project $`T`$ modulo any one point of $`H`$.

The same holds with sides interchanged. Here is a proof. The restriction
to $`S`$ is connected since its defect is two. A nontrivial direct sum
would have defect at least three by additivity, since a singleton has
defect one and any larger subset of $`S`$ has defect at least two.

Choose $`C\subset S`$ giving a basis of $`\langle S\rangle/W`$, so that
$`\langle S\rangle=\langle C\rangle\oplus W`$. For $`z\in S-C`$ write
$`z`$ as the sum of its support in $`C`$ and a label $`w_z\in W`$. The
labels span $`W`$. Contracting $`C`$ preserves $`\langle T\rangle`$ and
represents the remaining $`S`$ columns by these labels. We claim that
varying $`C`$ allows any desired pair of nonzero labels.

Suppose just two nonzero labels $`a,b`$ occur. Join elements of $`S-C`$
whose supports in $`C`$ intersect. A path joins an $`a`$ to a $`b`$.
Otherwise split the components into two groups separating the labels,
and assign each element of $`C`$ to the group using it, arbitrarily if
unused. The spans of the resulting groups intersect trivially, a
contradiction. Take a shortest such path $`z_0,\ldots,z_m`$. Its inner
vertices have zero labels. Pivot $`z_0`$ into $`C`$ in place of an element
$`c`$ of its support shared with $`z_1`$. This is a basis change modulo $`W`$.
The new outside label of $`c`$ is $`a`$, and the labels at vertices using
$`c`$ are changed by adding $`a`$.

If $`m>1`$, $`z_1`$ now has label $`a`$, and the remaining path to $`z_m`$
persists. Indeed no $`z_j`$ with $`j\ge2`$ used $`c`$ by shortestness.
A coordinate shared by $`z_1,z_2`$ did not occur at $`z_0`$, so it remains
shared upon substituting for $`c`$. We thus decrease the distance between
the two labels unless a third label has already appeared. When $`m=1`$,
pivoting from the $`a`$ end gives labels $`a,a+b`$, and pivoting instead
from the $`b`$ end gives $`b,a+b`$. This proves the claim. Keep the desired
two labels and delete the rest, or contract one and delete all the rest
to project. These minors are proper by the size assumptions.

## Directions and lifts

For an independent $`(s-1)`$-set $`I\subset S`$ meeting $`W`$ in exactly
one direction, denote the unique nonzero point of
$`\langle I\rangle\cap W`$ by $`\ell(I)`$, and similarly for $`T`$.
For sets $`I,D`$ of sizes $`s-1,t-1`$ on opposite parts their union is
a basis precisely when both are independent with defined, distinct
directions. Indeed each span must meet $`W`$ in at least a line and
the intersection of the two spans must be zero. Equivalently an
independent $`(s-1)`$-set extends by $`p\in H`$ to a basis of
$`\langle S\rangle`$ when its direction is defined and differs from
$`p`$. For sizes $`s-2,t`$ the test instead requires a basis modulo $`W`$
on $`S`$ and a full basis on $`T`$, and conversely for sizes $`s,t-2`$.

## Balanced counts

Suppose now that $`|R|=|J|=s-1`$ and $`|K|=|L|=t-1`$. Given an
element $`h`$ to save for the last step, name the sides of the cut
so that $`h\in T`$. Write $`\alpha=\ell(R)`$, $`\beta=\ell(J)`$. We first describe a
substitution to be used in both cases below. At some stage suppose
the current outside sets $`K_0,L_0`$ in $`T`$ have directions $`p,q`$,
and the inside sets are still $`R,J`$. Suppose the outside path needs
to send $`y\in L_0`$ to the first side, perform zero or more outside
swaps, and send an element $`x`$ of the first side to the second.
After sending $`y`$ and until sending $`x`$, the first outside set is a
full basis and the second a basis modulo $`W`$. The final outside sets
are to be used with $`J,R`$, with their unions known to be bases.

If $`p\ne q`$, take an inside exchange of
```math
 R+p,\quad J+q
```
in the minor with these two extra columns, prescribing $`p`$ last.
All swaps before either extra column moves lift with $`K_0,L_0`$ held
fixed, by the direction test.

If $`q`$ moves before $`p`$, its exchange sends an original element of
$`R`$ to the second side. In the lift swap this element for $`y`$.
Until the final step using $`p`$, the first inside set without the
extra columns is a basis modulo $`W`$, since it extends by $`p,q`$,
and the second one is a full basis. Therefore all intermediate inside
and outside swaps can be interleaved, preserving the two orders.
At the last inside step use $`x`$ in place of $`p`$, exchanging it for
the specified element of $`J`$. This finishes with $`J,R`$ on the inside,
preserving the order of every outside element.

The remaining possibility is a direct swap of $`p,q`$ on the last
inside step. Then just before it the inside sets without the extra
columns are already $`J,R`$. This implies that $`p,q`$ each differ from
both $`\alpha,\beta`$. Consequently this case is impossible for
$`\alpha\ne\beta`$. When $`\alpha=\beta`$ we will use the substitution
only for a single outside swap, so we can omit the swap of $`p,q`$ and
use the original outside swap with the inside sets already reversed.

### Equal inside directions

Suppose $`\alpha=\beta`$. Use an outside exchange of $`K,L`$ in the
projection of $`T`$ modulo $`\alpha`$, prescribing $`h`$ last. All outside
directions are defined and avoid $`\alpha`$. At any state where the two
directions agree at $`p`$, exchange $`R,J`$ in the projection of $`S`$
modulo $`p`$, holding the outside sets fixed. This can be done before
the outside path ends, since its final state reverses its initial state.

If the outside directions never agree, they use both points other
than $`\alpha`$ and exchange places at some step $`x\leftrightarrow y`$.
If this step uses $`h`$, name the sides so that $`x=h`$. Denote the
outside sets before this step by $`K_0,L_0`$, with $`x\in K_0,y\in L_0`$.
Then $`K_0+y`$ is a full basis, since otherwise the span would not
change. And $`L_0-y`$ is a basis modulo $`W`$, since its span lies in
both consecutive spans, whose intersections with $`W`$ are different
lines. Apply the substitution to this step alone. The last exchange
still uses $`h`$, even when it is the substituted step.

### Distinct inside directions

Now suppose $`\alpha\ne\beta`$. Use an outside exchange of
$`K+\alpha,L+\beta`$ with $`h`$ last. Until an extra column moves, lift
with $`R,J`$ on the inside. After both move use $`J,R`$ instead.

If the two extra columns exchange directly, both outside sets at that
step extend by either point, so both have the third direction $`p`$.
Replace the step by a full exchange of $`R,J`$ in the projection of $`S`$
modulo $`p`$. Otherwise name the sides so that $`\alpha`$ moves first,
for an outside element $`y`$, and $`\beta`$ later for $`x`$. Between these
steps the first outside set without the extra columns is a full basis,
and the second a basis modulo $`W`$, since it extends by both columns.
If the two outside directions just before the first of these steps
are distinct, use the substitution.

It remains that these directions coincide at $`p`$, necessarily the
third point of $`H`$. Choose $`j\in J`$ in the support of $`\beta`$ on
$`J`$ and outside $`\langle R\rangle`$. Such a point exists since
$`\beta\notin\langle R\rangle`$. Thus $`J-j`$ is a basis modulo $`W`$
and $`R+j`$ is a full basis. Take an inside exchange in the projection
of $`S`$ modulo $`p`$, with $`j`$ last. Lift all but the last step while
holding the outside sets fixed. If the last step would exchange $`i,j`$,
the inside sets just before it are $`J-j+i,R-i+j`$. Swap $`i`$ for $`y`$,
perform the intervening outside exchanges with $`J-j,R+j`$ on the
inside, and finish by swapping $`x`$ for $`j`$. This follows the outside
order exactly and ends with the inside sets reversed.

In every case all elements move once, both sets are bases after each
swap, and the last swap uses $`h`$. $`\square`$

## Unequal counts

Use the name $`S`$ for the side on which the two extra columns may
move consecutively. If the count is unequal, interchange the bases
as needed so that
```math
 |R|=s,\qquad |J|=s-2,\qquad |K|=t-2,\qquad |L|=t .
```
Thus $`R,L`$ are full bases on their own sides and $`J,K`$ are bases
modulo $`W`$. The extra hypothesis is that for every pair of distinct
$`p,q\in H`$ there is a full exchange of $`R,J+p+q`$ in the augmented
restriction to $`S`$, in which $`p,q`$ move in adjacent steps. For
$`|S|\le12`$ we have $`s\le7`$, so this follows from the
[binary prescribed-cut theorem](binary-cut.md) by moving both first.

Choose $`u\in L`$ so that both directions
```math
 \alpha=\ell(K+u),\qquad\beta=\ell(L-u)
```
are defined. Indeed write a nonzero vector of $`W`$ in the basis $`L`$.
Some element in its support lies outside $`\langle K\rangle`$, since
$`\langle K\rangle`$ misses $`W`$ except at zero. This gives the first
direction, and removing the element from $`L`$ loses the chosen vector
from its span, giving the second.

Take two distinct points $`p,q\in H`$ including both $`\alpha,\beta`$
when these differ and including their common value otherwise. Choose
a full exchange on $`S`$ as above, and name the two extra columns in
the order in which they move. Until either moves, the current sets in
$`S`$ after omitting the extra columns form a full basis and a basis
modulo $`W`$, respectively. After both move the roles are reversed.
Let $`x,x'`$ be the successive members of $`R`$ exchanged with $`p,q`$.
In the unique intervening state, after removing the extra columns,
the two sets in $`S`$ have defined directions
```math
 \gamma\ne p,\qquad \delta\ne q,
```
respectively. We replace both steps involving extra columns by
exchanges with elements of $`L`$.

If $`\gamma\ne\delta`$, use a full exchange of $`K+\gamma+\delta,L`$
in the augmented restriction to $`T`$, with $`\delta`$ moving before
$`\gamma`$, reversing the exchange order if necessary. Follow the two
orders up to their first extra columns. For the steps involving
$`p,\delta`$, exchange their original partners directly, and likewise
for $`q,\gamma`$. During the intervening steps in $`T`$ keep the sets
in $`S`$ stationary. In $`T`$ the first set extends by $`\gamma`$ and
the second by $`\delta`$, exactly what the direction test requires.
Finish both orders. Before the first joint step and after the second,
the tests use just a full basis and a basis modulo $`W`$ in either
order.

If $`\gamma=\delta=d`$, then $`d`$ differs from both $`\alpha,\beta`$.
Use an exchange of $`K+u,L-u`$ in the projection of $`T`$ modulo $`d`$,
with $`u`$ moving last. Follow the order in $`S`$ up to the first extra
column. Exchange $`x`$ with $`u`$ and perform all but the last step
of the projected exchange. Both directions in $`T`$ avoid $`d`$
throughout, so the sets in $`S`$ can stay fixed. If the projected
last step exchanges $`u`$ with $`v`$, the sets in $`T`$ just before it
are $`L-v,K+v`$. Exchange $`x'`$ with $`v`$ instead. Now $`T`$ has its
final sets $`L,K`$ and the remaining steps in $`S`$ lift by the
full-basis and quotient tests.

In either case every original element moves once and both evolving
sets are bases at every prefix. The unequal-count conclusion makes
no prescription on the last step.

## Consequences without the minor hypothesis

Suppose a binary representation has a partition with $`\lambda_M(S)=2`$
and $`|S|=2s-2`$, $`|T|=2t-2`$ as above. If $`s\le7`$ and $`t\le8`$, a full
exchange exists for every partition $`E=A\sqcup B`$ into bases, with
no hypothesis about smaller minors. If $`s,t\le7`$ and the counts are
balanced, a last occurrence may also be specified.

Indeed, for these assertions we can form the augmented restrictions
and projections in the representation directly. We do not need the
argument realizing them as minors. On the $`S`$ side use the
[binary prescribed-cut theorem](binary-cut.md). In the balanced case
with no last occurrence specified, always take $`S`$ as the inside.
The outside augmented restriction needs only an unrestricted exchange
of rank $`t\le8`$, which the same theorem supplies. When a last
occurrence is specified and both ranks are at most seven, either
side can be chosen as the inside. All projections on either side
have rank at most seven.

For unequal counts the gluing proof also works over **any field**.
It uses only the two-dimensional intersection, points interpreted
as one-dimensional subspaces and the indicated augmented or projected
orderings. In particular if $`s\le6`$ and $`t\le7`$, the
[prescribed-cut result](rank-six-triple.md) in ranks through six
and [unrestricted result](rank-seven.md) in rank seven give all
the required orderings.
