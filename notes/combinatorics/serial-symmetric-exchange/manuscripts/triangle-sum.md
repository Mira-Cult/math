# Full exchange across a triangle with one regular side

Say a finite matroid has the [prescribed-last property](regular-last.md)
if for any two bases and any one occurrence in them,
[Gabow's orderings](../README.md#the-open-problem) can be chosen to
move that occurrence last. This passes to minors. Extend the two bases
with the same elements as in [the gluing argument](gluing.md), prescribe
the original occurrence and omit the added exchanges.

Let $`M_1,M_2`$ be finite matroids on $`E_1\sqcup H,E_2\sqcup H`$, with
$`E_1,E_2,H`$ pairwise disjoint. In each matroid $`H`$ is a triangle and
$`E_i`$ spans $`M_i`$. Write $`r_i`$ for the ranks and $`r_H`$ for the common
rank on $`H`$. Form $`M`$ on $`E_1\sqcup E_2`$ by
```math
 r_M(X_1\cup X_2)=\min_{F\subseteq H}
 \{r_1(X_1\cup F)+r_2(X_2\cup F)-r_H(F)\},\qquad X_i\subseteq E_i .
```

**Theorem.** Suppose $`M_1`$ is regular. If $`M_2`$ satisfies Gabow's
assertion then so does $`M`$. If $`M_2`$ also has the prescribed-last
property then so does $`M`$. In particular both implications hold for
binary 3-sums. There is no representability assumption on $`M_2`$ in
the general statement.

The displayed function is a matroid rank. It is integer-valued,
nonnegative, nondecreasing and bounded by size, using $`F=\varnothing`$
for the last assertion. For submodularity, choose minimizing $`F,G`$
for two sets, each closed on $`H`$, since taking closure there preserves
all three ranks. Then
```math
 r_H(F)+r_H(G)=r_H(F\cap G)+r_H(F\cup G)
```
since the flats of a triangle are the empty set, singletons and the
whole triangle. Apply submodularity in the inputs, using $`F\cap G`$
for the intersection and $`F\cup G`$ for the union.

We use [BMS-R, §2, Decomposition of Regular Matroids and Theorem 2.4](../references.md#prescribed-and-composite-exchanges)
for the binary 3-sum and Seymour's decomposition theorem. For binary
inputs, identify their vector spaces along the plane $`W`$ spanned by
the triangle, matching its three nonzero vectors, and take their sum
with just that plane in common. Keep the columns outside the triangle.
A subset of the retained columns sums to zero exactly when its two
partial sums agree in $`W`$. Equivalently, adding the same subset of $`H`$
to each part gives two cycles. This is the cycle definition of the
3-sum when the usual size conditions hold.

To see the rank formula in this representation, write
$`U_i=\langle X_i\rangle\cap W`$ and $`L=\langle F\rangle`$.
Relative to $`r_1(X_1)+r_2(X_2)`$ the expression being minimized adds
```math
 \dim L-\dim(U_1\cap L)-\dim(U_2\cap L)
 \ \ge\ -\dim(U_1\cap U_2).
```
Equality holds with $`L=U_1\cap U_2`$, possible since $`H`$ contains all
nonzero points of the binary plane. This gives the rank of the union.

## A restriction on 3-separations

Let $`P`$ be any finite matroid with ground set $`E`$ partitioned into two
bases. Write $`d(X)=2r_P(X)-|X|`$ and $`d^*(X)=2r_{P^*}(X)-|X|`$. Then
```math
 d^*(X)=d(E-X),\qquad d(X)+d^*(X)=2\lambda_P(X),\qquad
 \lambda_P(X)=r_P(X)+r_P(E-X)-r(P).
```

**Lemma.** Take a cut $`X,Y`$ of $`E`$ with $`|X|\ge4`$, $`|Y|\ge2`$ and
$`\lambda_P(X)=2`$. Suppose
```math
 d(D),d^*(D)\ge2\qquad(D\subseteq X,\ |D|\ge2).
```
There is no regular matroid $`N`$ on $`X\sqcup H`$ with $`H`$ a triangle,
$`X`$ spanning, and
```math
 N|X=P|X,\qquad N^*|X=P^*|X.
```

**Proof.** Suppose otherwise, choosing such an $`X`$ of minimum size.
Both defects on $`X`$ equal two. For $`D\subseteq X`$ of size at least
two we have
$`\lambda_N(D)=\lambda_P(D)\ge2`$, by the restriction identities and
$`\lambda_N(D)=r_N(D)+r_{N^*}(D)-|D|`$.

The matroid $`N`$ is 3-connected. It has no loops or coloops by the
restriction identities and the triangle. For a proposed separation
with both sides of size at least two and connectivity at most one,
take a side meeting $`H`$ in at most one point. Move that point, if
present, to the other side. This cannot increase connectivity since
the other two triangle points span it. If at least two elements remain
on the chosen side the identity for $`\lambda`$ gives a contradiction.
Otherwise the original side was a pair $`x,p`$ with $`x\in X,p\in H`$.
It cannot be a series pair, since a cocircuit cannot meet a circuit
in just one element. It cannot be parallel either, since then $`x`$
would be a loop in $`N/H=(N^*|X)^*=P/Y`$, giving $`d^*(X-x)=d(Y+x)=1`$.
Hence its connectivity is two.

The triangle excludes $`R_{10}`$, whose binary representation in
[BMS-R, Figure 1(a)] has all columns of odd weight. If $`N`$ is neither
graphic nor cographic, Seymour's theorem writes it as a 3-sum of
smaller regular matroids, since it is 3-connected. Let $`Z,Z'`$ be the
corresponding parts after removal of their shared triangle $`H'`$.
Both have size at least four and $`\lambda_N(Z)=2`$ by the vector
description and coindependence. Choose $`Z`$ to meet $`H`$ in at most
one point, and put $`X'=Z\cap X`$. Then $`|X'|\ge3`$ and, as above,
```math
 2\le\lambda_P(X')=\lambda_N(X')\le\lambda_N(Z)=2.
```
Thus $`d(X')=2`$, forcing $`|X'|`$ even and at least four. Also $`X'`$
is a proper subset of $`X`$. Moving the possible old triangle point
from $`Z`$ to $`Z'`$ preserves both spans, since the second span did not
increase and the connectivity did not drop. Let $`N'`$ be the summand
for $`Z`$ with this possible old point deleted. Then $`X'`$ spans $`N'`$
and $`N'|X'=N|X'`$. Also $`N'/H'=N/(E(N)-X')`$, since in either
contraction the columns of $`X'`$ are projected modulo the intersection
of the two summand spaces, the plane of $`H'`$. Dualizing gives
$`(N')^*|X'=N^*|X'`$. This contradicts minimality.

It remains that $`N`$ or $`N^*`$ is graphic. Represent that matroid by
a connected graph $`G`$ on $`X\sqcup H`$ as edge set. Its restriction to
$`X`$ is connected as a matroid, since its defect on $`X`$ is two, any
singleton has defect one, any larger subset of $`X`$ has defect at least
two, and $`|X|\ge4`$. A direct sum would add the defects. Hence the graph
of the edges $`X`$ on their incident vertices is connected and has no
bridge. At most three of these vertices meet $`H`$. Indeed $`H`$ is a
triangle of $`G`$ in the graphic case and a three-edge bond in the
cographic case. For a bond, deleting it gives two connected components
and only one can contain edges, so the other is an isolated vertex.

Let $`v`$ be the number of vertices incident with $`X`$. Each has degree
at least two in $`X`$. Each vertex missing $`H`$ has degree at least four,
since its cut contains a cocircuit of the graphic matroid supported on
$`X`$. The dual restriction there has no circuit of size at most three by
the defect bounds and absence of loops. But the defect on $`X`$ gives
$`|X|=2(v-1)-2=2v-4`$, whence
```math
 4v-8=2|X|\ge4(v-3)+6=4v-6.
```
This contradiction proves the lemma. $`\square`$

## Passing to a minor of the sum

Take a minor $`P`$ of $`M`$, contracting $`C_i\subseteq E_i`$ on side $`i`$
and retaining $`X_i\subseteq E_i-C_i`$. Set
```math
 A_i=(M_i/C_i)|(X_i\cup H)
```
with rank $`s_i`$. For $`D_i\subseteq X_i`$ the rank in $`P`$ is
```math
 r_P(D_1\cup D_2)=\min_{F\subseteq H}
 \{s_1(D_1\cup F)+s_2(D_2\cup F)-r_H(F)\}-\eta ,
```
where $`\eta`$ is this minimum for $`D_1=D_2=\varnothing`$.
This follows by subtracting the original rank of $`C_1\cup C_2`$.

First,
```math
 \lambda_P(X_1)\le s_i(X_i)+s_i(H)-s_i(X_i\cup H)\le2
 \qquad(i=1,2).
```
Indeed $`r_P(X_i)\le s_i(X_i)`$ by using a minimizer for $`\eta`$ and
submodularity. The rank increase when adding $`X_i`$ to the opposite
part is at least $`s_i(X_i\cup H)-s_i(H)`$, since every term in the
minimum increases by at least this much. If the connectivity equals
two, both $`A_i`$ still have $`H`$ as a triangle and each $`X_i`$ spans
it. Indeed rank two on $`H`$ leaves every subset rank there unchanged
under contraction. In that case $`\eta=0`$, $`P|X_i=A_i|X_i`$ and
$`P/X_{3-i}=A_i/H`$. For the last equality, with the whole opposite part
present the minimum is attained at $`F=H`$, since the opposite rank
is constant and $`s_i(D_i\cup F)-r_H(F)`$ is nonincreasing in $`F`$.
Dualizing gives $`P^*|X_i=A_i^*|X_i`$.

We also need the case of a small surviving side.

**Lemma.** If $`|X_1|\le1`$ and $`P`$ has no loops or coloops, then $`P`$
is a minor, up to labels, of $`M_2`$ with one point added freely on
the triangle. The same holds with the sides reversed.

**Proof.** Add a point $`z`$ freely on $`H`$ in $`M_2`$, then take the
contractions and deletions used to form $`A_2`$, retaining $`z`$. Write
$`A_2^+`$ for the result. The rank with $`z`$ is
```math
 s_2^+(L+z)=\min\{s_2(L)+1,s_2(L\cup H)\}.
```
This principal extension formula defines a matroid rank, leaving old
sets unchanged. Indeed monotonicity and size bounds are direct. For
submodularity use the same minimizing term on union and intersection
if both input sets contain $`z`$ and choose the same term. If just one
set uses the term adjoining $`H`$, use that term for the union and the
ordinary rank, plus one if $`z`$ is present, for the intersection.
Submodularity of the old rank gives the inequality, since adjoining
$`H`$ before intersecting can only enlarge the old intersection. When
neither uses that term, ordinary submodularity suffices. The formula
retains the same form after the contractions, by subtracting their
rank. Before any contractions $`H^+=H+z`$ restricts to $`U_{2,4}`$.

For $`D\subseteq X_1`$ put $`\delta_D=2-r_{A_1/D}(H)`$. Assign a flat
$`J_D`$ of $`U_{2,4}`$ of rank $`\delta_D`$ as follows.

* For $`\delta_D=0,2`$ use $`\varnothing,H^+`$ respectively.
* For $`\delta_D=1`$ use the singleton of the loop on $`H`$ in $`A_1/D`$
  if present, and $`\{z\}`$ otherwise. There is at most one such loop,
  since every pair of $`H`$ still spans $`H`$.

For $`L\subseteq X_2`$ one has
```math
 \min_{F\subseteq H}\{r_{A_1/D}(F)+s_2(L\cup F)-r_H(F)\}
 =s_2^+(L\cup J_D)-\delta_D.
```
If $`H`$ retains full rank, take $`F=\varnothing`$. If $`H`$ becomes loops,
take $`F=H`$. If $`H`$ has rank one with a loop $`p`$, take $`F=\{p\}`$,
which gives $`s_2(L+p)-1`$ and is no larger than the terms for the
other singletons, the empty set or $`H`$. If $`H`$ has rank one without
loops, the minimum is $`\min\{s_2(L),s_2(L\cup H)-1\}`$, exactly the
formula with $`z`$. These cases exhaust the minimum, since every pair
has the same term as $`H`$.

Consequently
```math
 r_P(D\cup L)=s_1(D)+s_2^+(L\cup J_D)-\delta_D-\eta,
 \qquad \eta=s_2^+(J_\varnothing)-\delta_\varnothing.
```
Thus $`P|X_2`$ is obtained by contracting $`J_\varnothing`$ in $`A_2^+`$
and restricting to $`X_2`$. If $`X_1=\{x\}`$, then $`s_1(x)=1`$ since $`x`$
is not a loop in $`P`$. Contracting $`x`$ must drop the rank of $`H`$ in
$`A_1`$, since otherwise all ranks on $`H`$ and hence $`J_D`$ stay the
same, making $`x`$ a coloop in $`P`$. Thus $`\delta_{\{x\}}=\delta_\varnothing+1`$
and $`J_{\{x\}}`$ is the closure in $`U_{2,4}`$ of $`J_\varnothing+e`$
for some $`e\in H^+-J_\varnothing`$. That spanning relation persists
in $`A_2^+`$. The rank identity now says to retain $`e`$ in the same
minor and relabel it $`x`$. $`\square`$

## Proof of the theorem

First, adding a point freely on a triangle preserves each property.
For a basis using the new point, replace it by a point of the
triangle completing the remaining set to an old basis. If both bases
use the new point, the same replacement works for both, since each
remaining set spans at most one of the three points. Use an old full
exchange, with the last occurrence prescribed if required, tracking
the replacement occurrences even if they share a label with an old
occurrence. Restoring the new point
keeps each intermediate basis valid by the principal extension
criterion, since that occurrence was completed by a triangle point.
When the chosen label is common, its two occurrences only swap with
one another. This argument uses the same criterion as the
[round-flat construction](gluing.md#consequences-for-prescribed-block-sizes).

Prove either implication, and take a minor $`P`$ of $`M`$ of smallest size
violating the corresponding conclusion. Its bases in a counterexample
partition the ground set. Indeed we can delete unused elements and
contract common elements, restoring paired common occurrences
independently, saving a specified one until last. Both inputs have
the required property by hypothesis and the
[regular case](regular-last.md). Thus if a side has at most one
surviving element, the second lemma gives a contradiction by minor
closure. Assume both surviving sides have at least two elements.

We claim the two defect bounds of the first lemma on subsets of
$`X_1`$. All proper minors of $`P`$ have the property being proved.
We may also use complementary pairs in proper minors of $`P^*`$, since
these are duals of proper minors of $`P`$ and complementary pairs have
identical exchanges in either dual. For the prescribed-last assertion,
the [tight-set and defect-one reductions](regular-last.md#the-reduction)
therefore give both bounds directly.

For ordinary Gabow a tight set still allows independent solutions in
two proper minors. Suppose $`D\subseteq X_1`$, $`|D|\ge2`$ and $`d(D)=1`$.
Both $`D`$ and its complement have odd sizes at least three. In the
defect-one reduction on $`D`$, only ordinary exchange is needed in the
outside minor since no last element is prescribed globally. This is
available by minimality. The inside minor on $`D+u`$ requires a full
exchange ending with $`u`$. It is partitioned into two bases, hence has
no loops or coloops, and it retains at most one element from $`X_2`$.
By the second lemma applied to this minor of $`M`$, it comes from the
regular input with one point added freely on the triangle, so the
prescribed-last property holds there. This completes the substitution.
For $`d^*(D)=1`$ apply the same argument in $`P^*`$, using the second lemma
on the dual of the inside minor, which still has complementary bases.
This proves the claim for ordinary Gabow as well.

It follows that the connectivity across the surviving cut equals two
by the upper bound above. Both sides have defect two and hence even
size. If $`|X_1|\ge4`$, then $`A_1`$ contradicts the first lemma, being regular with the two
required restriction identities. If $`|X_1|=2`$, the two elements
are independent and span the triangle in $`A_1`$. Since $`A_1`$ is binary
they are parallel to distinct triangle points. Thus $`P`$ is a minor
of $`M_2`$. Indeed for each $`D\subseteq X_1`$ replace $`D`$ by the
corresponding $`D'\subseteq H`$. In the rank minimum the term for
$`F=D'`$ is $`s_2(D_2\cup D')`$ and this is minimal, since adding $`D'`$
to $`D_2\cup F`$ costs at most $`r_H(D'\cup F)-r_H(F)`$. This final
contradiction proves the theorem. $`\square`$

## Examples outside the preceding classes

Here are 3-connected examples of unbounded rank, with ground sets
partitionable into bases. They are neither regular nor split, have
branch-width at least four and contain both $`P_9`$ and $`P_9^*`$ minors.

Start with the graph on $`0,1,\ldots,8`$ whose edges are
```math
 U=\{01,02,03,15,26,37,48,58\},\qquad
 R=\{04,12,34,57,67,68\}.
```
Subdivide $`15`$ any number of times, keeping the path in $`U`$ and
joining each new vertex to $`0`$ by an edge in $`R`$. The graph is simple
and 3-connected. Initially it is obtained from $`K_5`$ by splitting four
vertices into adjacent pairs $`15,26,37,48`$, assigning two old neighbors
to each half. Such a split preserves 3-connectivity. If both halves
survive, contract their connecting edge to check connectivity after
at most two vertex deletions. If one or both are deleted, the other
old vertices remain connected, and a surviving half still has an old
neighbor. Subdividing an edge and joining the new vertex to a third
vertex also preserves 3-connectivity. When the new vertex is deleted,
the old graph after at most one vertex deletion has no bridge. When
it survives, at least one of its three neighbors survives and all old
connections still have their subdivided paths whenever both endpoints
survive.

Thus the cycle matroid on $`T=U\sqcup R`$ is 3-connected. For an
elementary check, partition the edges into two parts of size at least
two. Form a connected bipartite multigraph on the edge-containing
components of the two parts, with one edge per vertex shared by two
components. The matroid connectivity across the cut equals the number
of edges of this multigraph minus its number of vertices plus one, by
the graphic rank formula. Every component has at least two shared
vertices and only a single-edge component can have just two. Indeed a
private vertex and a vertex outside the component would be separated
by the shared vertices, and a spanning component meets at least three
vertices of the other part. With no private vertices use simplicity.
The multigraph cannot have all degrees two, as then the original graph
would have maximum degree two. Hence the connectivity is at least two.

Add the triangle $`H`$ on $`1,3,6`$ and take the 3-sum of the resulting
graphic matroid with the Fano matroid along $`H`$. Write $`S`$ for the
four new points of the Fano plane. They form a translate of the plane
spanned by $`H`$, outside $`\langle T\rangle`$. The theorem and the
[small binary case](binary-last.md) apply. The set $`U`$ is a spanning
tree and $`R`$ a forest with three components, each containing one of
$`1,3,6`$. Thus $`U`$ with any one point of $`S`$ and $`R`$ with the other
three give complementary bases. Indeed the three points span the new
dimension and both triangle directions. Both rank and corank are at
least nine.

The 3-sum is 3-connected. For a cut with at least two elements of $`T`$
on each side, this follows from the restriction to $`T`$. If a side
of size at least two has at most one element of $`T`$, the opposite
side spans $`\langle T\rangle`$. It spans the whole matroid if it also
contains a point of $`S`$, and otherwise the first side has rank at least
three. In either case simplicity gives connectivity at least two.
There are no loops or coloops.

Contract $`R`$ and keep just $`01,26,37`$ and $`S`$. The three edges join
the three contracted terminal components in a triangle, so we obtain
the Fano matroid. This excludes regularity. Indeed in characteristic
different from two normalize three basis points and the point with
all coordinates nonzero to the unit vectors and their sum. The other
three points must be the pairwise sums by the lines joining the four
normalized points. Their determinant is $`\pm2`$, though they are
dependent in the binary matroid. Also the triangles $`01,02,12`$ and
$`03,04,34`$ have union of rank greater than two. In a connected split
matroid they would have to lie in distinct defining sets of capacity
two by minimal dependence. This contradicts [BS, Proposition 5 and
(H1)](../references.md#prescribed-and-composite-exchanges), which bound the intersection size of such sets by four minus
the rank.

Finally the restriction to $`T`$ has an $`M(K_5)`$ minor by undoing
the graph construction. This minor has branch-width at least four
in the [convention used above](binary-last.md#reductions). Any
branch-decomposition tree on ten leaves displays a cut of sizes
between four and six on both sides. Root at a leaf and take a deepest
vertex with at least four leaves below it. Each side of this cut in
$`K_5`$ has rank at least three by size, and at least one has rank four
since the complement of a disconnected spanning graph is connected.
Thus the connectivity is at least three. Applying the
[excluded minor analysis](binary-last.md#the-excluded-minor-case)
to our 3-connected nonregular examples of equal rank and corank at
least nine and branch-width at least four now forces both $`P_9`$ and
$`P_9^*`$ minors.
