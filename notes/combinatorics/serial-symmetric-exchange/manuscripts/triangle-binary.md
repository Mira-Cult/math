# Full exchange after attaching a binary matroid across a triangle

Use the [triangle sum](triangle-sum.md) of $`M_1,M_2`$ on
$`E_1+H,E_2+H`$. Thus $`H`$ is a triangle in both matroids, each $`E_i`$
spans its matroid and the sum uses the minimum rank formula on
$`E_1+E_2`$. This includes binary 3-sums.

**Theorem.** Suppose $`M_1`$ is binary and satisfies at least one of
the following hypotheses.

* Its branch-width is at most three.
* Its rank or corank is at most seven.
* At least one of $`P_9,P_9^*`$ is absent as a minor.

If $`M_2`$ has the [prescribed-last property](regular-last.md), the
sum satisfies [Gabow's assertion](../README.md#the-open-problem)
for all pairs of bases. More generally, it suffices that $`M_2`$
satisfy Gabow's assertion and that $`(M_2/p)|E_2`$ have the
prescribed-last property for every $`p\in H`$. There is no
representability assumption on $`M_2`$.

The theorem does not prescribe a last exchange in the sum. For a
[regular first input](triangle-sum.md) a stronger closure theorem
is available.

## Reducing the first input

Under any of the three hypotheses, $`M_1`$ has the prescribed-last
property by the [binary results](binary-last.md) and the
[binary prescribed-cut theorem](binary-cut.md). Choose a smallest
minor $`P`$ of the sum failing Gabow's assertion. Its bases partition
its ground set, as in the [proof for a regular input](triangle-sum.md#proof-of-the-theorem).
Use the notation $`X_i,A_i`$ of the
[minor calculation](triangle-sum.md#passing-to-a-minor-of-the-sum).
Here $`X_i`$ consists of the retained elements in $`E_i`$ and $`A_i`$
is the corresponding minor of $`M_i`$ retaining $`H`$.

We may use the same reductions as in that proof. For clarity, the
case $`|X_i|\le1`$ uses ordinary exchange in the other input with
one free point on the triangle. Now both sides have size at least
two. For every $`D\subseteq X_1`$ with $`|D|\ge2`$, both
$`2r_P(D)-|D|`$ and $`2r_{P^*}(D)-|D|`$ are at least two. Indeed a
tight set reduces to smaller minors. For defect one the inner minor
in the [defect-one reduction](regular-last.md#the-reduction) has
at most one element on the second side, so the needed prescribed-last
property follows from that of $`M_1`$ and its extension by a point
freely on the triangle. For the dual defect apply this to the dual
of the inner minor, using equivalence on complementary bases.

Consequently $`\lambda_P(X_1)=2`$, since the sum of its two defects
is $`2\lambda_P(X_1)`$ and the minor calculation bounds the
connectivity by two. Thus both $`A_i`$ still have $`H`$ as a triangle
spanned by $`X_i`$. The matroid $`P`$ is their triangle sum, with
```math
 P|X_i=A_i|X_i,\qquad P^*|X_i=A_i^*|X_i .
```
Writing $`s=r(A_1),t=r(A_2)`$, we have $`|X_1|=2s-2`$ and
$`|X_2|=2t-2`$. If $`|X_1|=2`$, the two binary columns just replace
two triangle points and $`P`$ is a minor of $`M_2`$. Assume henceforth
$`|X_1|\ge4`$. The proof of the
[restriction lemma](triangle-sum.md#a-restriction-on-3-separations)
shows that $`A_1`$ is 3-connected and cannot be regular. The
connectivity argument there uses only the two restriction identities,
the defect bounds, and the spanning triangle.

## Using a binary interior with an arbitrary exterior

Consider any such triangle sum on $`S+T`$ with binary interior on
$`S+H`$ of rank $`s`$ and arbitrary exterior on $`T+H`$ of rank $`t`$,
where $`|S|=2s-2`$, $`|T|=2t-2`$. The following observations allow
use of the [binary separation proof](binary-separation.md).
Call a set on one side full if it is a basis there, and low if
it is a basis after contracting $`H`$. For a set $`I`$ one short of
full size require independence and that $`I+H`$ span. Its forbidden
points are the $`p\in H`$ such that $`I+p`$ is dependent. There is
at most one, since any two points span $`H`$. In a binary side there
is exactly one, the direction in the binary separation proof.

Two sets at these sizes give a basis of the sum exactly when both
satisfy these requirements and have no common forbidden point. For
the extreme sizes the requirement is one full set and one low set.
Indeed the rank minimum at the empty set checks independence, at
$`H`$ checks spanning after adjoining $`H`$, and at each singleton
checks that it is not forbidden on both sides. These are all the
tests since every pair spans $`H`$.

Suppose the basis counts on each side are balanced. For ordinary
exchange the [balanced proof](binary-separation.md#balanced-counts)
requires prescribed-last exchange only in the interior augmented
by two triangle points or projected modulo one point. In the
exterior it requires just ordinary exchange in the corresponding
minors. The same argument works here, with the following details.

* If the two interior directions agree at $`a`$, the exterior path
  in the projection modulo $`a`$ avoids forbidding $`a`$. If at a
  state the forbidden sets together contain at most one point,
  choose $`p\ne a`$ covering them and exchange the interior in
  the projection modulo $`p`$. Otherwise the exterior always forbids
  the two other points, in opposite orders at the beginning and
  end. There is a step changing both. As in the binary proof,
  adding the incoming element to either set gives a full set,
  since otherwise its closure could not change. Removing the
  outgoing element gives a low set. In fact, if $`H`$ had rank
  at most one after this removal and contraction of the retained
  set, it would have rank one and the two possible extensions
  by the outgoing or incoming element would preserve its loops.
  Both elements are outside its closure, since adjoining either
  together with $`H`$ spans. The forbidden point could not change.
  This gives the extreme sets needed for the same substitution.
* If the interior directions differ at $`a,b`$, use the exterior
  order with the two extra points. At a direct exchange of the
  extra points both exterior sets extend by either, so both forbid
  at most the third point. For an indirect exchange, immediately
  before its first extra point moves choose different $`p,q`$ covering
  the respective forbidden sets and avoiding $`a,b`$ respectively.
  This is possible if the forbidden sets differ or one is empty,
  since an empty one allows either of two choices. Use these
  $`p,q`$ in the substitution. Keeping the interior directions
  different from these chosen points suffices. If both exterior
  sets forbid the same point, it is the third point and the
  equal-direction substitution applies unchanged.

For unequal counts write the bases as $`R+K,J+L`$ where $`R,L`$ are
full on $`S,T`$ and $`J,K`$ are low there. If $`s\le7`$, use the
[binary prescribed cut](binary-cut.md) to move the two extra
points consecutively in the interior. The
[unequal-count construction](binary-separation.md#unequal-counts)
works with ordinary exchange in the augmented exterior and
prescribed-last exchange in its projections. Indeed take a symmetric
swap between an extra point of $`K+p+q`$ and some $`u\in L`$, where
$`p,q\in H`$ are distinct. Thus $`K+u,L-u`$ are independent and each
spans upon adjoining $`H`$. Choose two distinct interior extra points
covering all their forbidden points. If the two intervening interior
directions agree, they avoid both chosen points, so both exterior
sets extend by that common direction. Otherwise the exterior
order augmented by the two intervening directions gives exactly
the required extensions. All other steps of the construction
use the full and low tests.

This rules out $`s\le7`$ in the original cut $`X_1,X_2`$. Its exterior
is $`A_2`$, so the two required kinds of exchange follow from the
hypotheses on $`M_2`$ and the specified contractions. We show that
the remaining cases yield a smaller balanced cut.

## Moving the boundary inside the binary input

Let $`D\subseteq X_1`$ have $`|D|\ge4`$ and $`\lambda_{A_1}(D)=2`$.
In the binary space of $`A_1`$ label the three nonzero points of
```math
 \langle D\rangle\cap\langle (X_1-D)+H\rangle
```
by the new triangle $`H'`$. The defects on $`D`$ are both two by the
restriction identities, so $`|D|=2r_{A_1}(D)-2`$.

The matroid $`P`$ is also a triangle sum with binary interior on
$`D+H'`$ and exterior on $`(X_1-D)+X_2+H'`$. Indeed first split
$`A_1`$ along $`H'`$ in the binary representation. The intermediate
matroid $`B`$ on $`(X_1-D)+H+H'`$ has $`H`$ spanned by $`(X_1-D)+H'`$.
To see this, express a point of $`H`$ using $`X_1`$. The part of
the expression in $`D`$ lies in the displayed plane. Thus we can
form the sum of $`B,A_2`$ along $`H`$ for the exterior. The restriction
to $`H'`$ stays a triangle since the restriction to the $`B`$ side
is unchanged. The remaining elements span it since $`X_2`$ spans
$`H`$ on its side. The equality of the two sums follows by minimizing
over subsets of $`H'`$ and $`H`$ in either order in the rank formula.
In particular the exterior outside $`H'`$ has size twice the exterior
rank minus two.

The augmented and projected exteriors needed for the balanced
argument are proper minors of $`P`$. Indeed $`P|D`$ is connected by
the defect bounds. Apply the [two extra columns argument](binary-separation.md#two-extra-columns)
on $`D`$ to realize any specified two points of $`H'`$ by contracting a
basis $`C`$ modulo $`H'`$ and keeping two labels. This argument needs
only the binary interior and its connected restriction. In the rank
minimum after contracting $`C`$, the two labels have become copies
of the specified boundary points. Explicitly if a subset of these
labels represents $`F\subseteq H'`$, then the interior contribution
for $`G\subseteq H'`$ is $`r_{H'}(F+G)-r_{H'}(G)`$, writing union here
even for overlapping sets. Adding this to the exterior rank with
$`G`$ gives at least its rank with $`F`$, with equality at $`G=F`$.
Thus the augmented exterior is a minor and contracting one of the
points gives the projection. Both are proper by $`|D|\ge4`$.

Consequently if $`D`$ is balanced and has at most eight elements,
the balanced construction applies. The interior minors have rank
at most five so have prescribed-last exchange. The exterior minors
have ordinary exchange by minimality of $`P`$.

## Bounding the number of elements on the binary side

Suppose $`A_1`$ has branch-width at most three. Root a branch
decomposition at the median of the three leaves of $`H`$. In each
of its three branches remove the triangle leaf and suppress
vertices with just one child. For every surviving subtree with
leaf set $`D`$ of size at least two we have $`\lambda_{A_1}(D)\le2`$.
Indeed its old edge may include one triangle point, which can be
moved to the opposite side without increasing connectivity since
the other two points span it. The restriction identities and defect
bounds give equality, so $`|D|`$ is even.

If any branch has more than four leaves, choose a smallest subtree
there with more than four. Its child sizes must be four and two
or four and four, since sizes are one or even. Each four-leaf child
is a quad in the binary matroid $`A_1`$ by the two rank-three
restrictions and the exclusion of triangles and triads within
$`X_1`$. If any such quad is balanced, we are done. For two
unbalanced four-leaf children, their union has rank five and
the number of elements of each basis in the union is even
and between three and five. Thus the union is balanced.

For child sizes four and two, their union has rank and dual rank
four. The [adjacent quad argument](binary-last.md#finding-two-adjacent-quads)
gives three disjoint pairs, any two forming a quad in $`A_1`$.
Indeed the extra pair sums in the primal to a pair sum in the quad,
and likewise in the dual. The two partitions of the quad into pairs
agree by binary orthogonality. Two of the three pairs have the same
parity of their counts in the first basis. Their union is therefore
a balanced quad. This again suffices, ruling out such a subtree.
Hence $`|X_1|\le12`$ and $`s\le7`$, as required.

Finally suppose $`M_1`$ excludes $`P_9`$ or $`P_9^*`$. The same exclusion
holds for $`A_1`$. Apply [DW, Theorem 1.2, pp. 3–4](../references.md#prescribed-and-composite-exchanges)
to $`A_1`$ or $`A_1^*`$, choosing the one excluding $`P_9`$. As in
[the binary proof](binary-last.md#the-excluded-minor-case), spikes
have branch-width at most three, and a minor of $`Y_{16}`$ has
corank at most five. In the latter case $`s\le5`$ by the ranks
$`s,s+1`$ of $`A_1,A_1^*`$.

A starfish with parameters $`n,j,t'`$ as in that proof has size
$`3n+j+t'`$ and rank $`2n+j-2+t'`$. Since $`A_1`$ has size $`2s+1`$,
the size of the starfish is twice its rank plus one or minus
one. In the first case $`n+j+t'=3`$ and the starfish rank is
$`n+1\le4`$. In the second $`n+j+t'=5`$ and the rank is
$`n+3\le8`$, here the rank of $`A_1^*`$. Thus $`s\le7`$ in either
case. This uses the classification as an external theorem,
including its computational component. Regularity was excluded
earlier. The rank or corank hypothesis on $`M_1`$ directly gives
$`s\le7`$ since $`A_1`$ is a minor. This concludes the proof.
