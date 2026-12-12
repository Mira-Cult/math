# Full serial exchange from dense feasible exchange graphs

We give a sufficient condition for
[Gabow's two-block problem](../README.md#the-open-problem) that depends only on the
available exchanges from each feasible pair. The proof runs two random
walks toward each other. The key is to keep both marginals uniform and
bound the dependence between the two chosen subsets. The argument also
applies to arbitrary families of feasible pairs satisfying the same degree
bounds.

Let $`A,B`$ be disjoint sets of size $`n`$. A level-$`j`$ state is a pair of
$`j`$-subsets $`(X,Y)`$ of $`A,B`$, respectively. Fix any family of feasible
states containing $`(\varnothing,\varnothing)`$ and $`(A,B)`$. The forward
graph at a feasible state joins $`x\in A-X`$ to $`y\in B-Y`$ when
$`(X+x,Y+y)`$ is feasible. Here $`+`$ adds an element and $`-`$ removes one. Its
backward graph joins $`x\in X`$ to $`y\in Y`$ when $`(X-x,Y-y)`$ is feasible.

**Theorem.** Suppose $`n\ge 20`$ and put $`K=\lfloor 7n/10\rfloor`$. If at
every feasible state of level $`j<K`$ the forward graph misses at most $`n/10`$
neighbors per vertex, and at every feasible state of level $`j>n-K`$ the
backward graph misses at most $`n/10`$ neighbors per vertex, there is a
feasible path from level zero to level $`n`$ adding one label on each side at
each step.

**Matroid application.** Suppose $`M_1,M_2`$ are rank-$`n`$ matroids on
$`A\sqcup B`$, each with both $`A,B`$ as bases. For $`n>0`$ let $`g(M)`$ denote
the size of a smallest circuit and write $`d(M)=n+1-g(M)`$ for the girth
deficit. If
```math
 \max\{d(M_1)+d(M_2),\ d(M_1^*)+d(M_2^*)\}\le n/10,
```
then $`A`$ can be changed monotonically to $`B`$ through common bases. Indeed
call $`(X,Y)`$ feasible when $`C=(A-X)\cup Y`$ is a common basis. For a fixed
incoming label $`y`$, the possible removals in one matroid are its
fundamental circuit in $`C+y`$ except for $`y`$, missing at most $`d(M)`$ labels
of $`C`$. For a fixed outgoing label use the dual statement in the
complementary basis, missing at most $`d(M^*)`$ labels. Intersecting the two
requirements and restricting either to forward or to backward moves proves
the degree bounds. For $`0<n<20`$, at least one matroid has girth deficit
zero, so is uniform. The other matroid admits a monotone path by ordinary
basis exchange. Rank zero is immediate.

In particular, take $`M_1=M`$ on the two disjoint occurrence blocks and
$`M_2=M^*`$. Then **$`d(M)+d(M^*)\le n/10`$** suffices for all the
simultaneous complementary prefixes in Gabow's two-block problem. This hypothesis concerns
the matroid restricted to the labeled occurrence pair.

## A transition with uniform marginals

In a bipartite graph with equal side sizes $`t`$ and at most $`\delta t`$
missing neighbors per vertex, $`0\le\delta<1/2`$, there is a probability
distribution on edges with uniform marginals whose density $`w`$ relative to
the uniform law on all $`t^2`$ positions satisfies
```math
 \mathbb E(w-1)^2\le \frac{\delta}{1-\delta}.
```
Here and below edge expectations without another specification use the
uniform law on all positions. To construct $`w`$, let $`\lambda`$ vanish on
edges and satisfy $`\lambda_{xy}=1+r_x+c_y`$ on missing positions, with
$`r_x,c_y`$ the row and column means of $`\lambda`$ over all positions.
Iterating this equation from zero converges since the map contracts the sup
norm on arrays supported on missing positions by at most $`2\delta`$. Thus
$`0\le\lambda\le1/(1-2\delta)`$ and its mean $`\mu`$ is at most
$`\delta/(1-2\delta)`$. Take
```math
 w_{xy}=(1+r_x+c_y-\lambda_{xy})/(1+\mu).
```
This is nonnegative, supported on edges and has row and column means one.
The array $`P=\lambda-r-c+\mu`$ has zero row and column means, so
$`\mathbb E P^2=\mathbb E P\lambda=(1+\mu)\mu`$. Since
$`w-1=-P/(1+\mu)`$ this gives the bound.

Starting at level zero, choose each next pair by this transition in the
forward graph. Let $`g_j`$ be the density of the level-$`j`$ law relative to
two independent uniform $`j`$-sets. Its marginals are uniform because each
addition is marginally uniform conditional on the current state. Let
$`E_j=\mathbb E(g_j-1)^2`$, in particular $`E_0=0`$. For $`k<K`$ the
conditional transition density $`w`$ satisfies
```math
 \mathbb E(w-1)^2\le \epsilon(k/n),\qquad
 \epsilon(u)=\frac{1/10}{9/10-u},
```
by taking $`\delta=n/(10(n-k))\le1/3`$. We set $`w=1`$ on states of zero
probability.

## Uniform subset operators

Use uniform probability inner products on every level of the $`n`$-element
subset lattice. Write $`D_k`$ for the operator from functions on $`(k+1)`$-sets
to functions on $`k`$-sets that averages over adding one new element. Its
adjoint $`U_k`$ averages over deleting one element. We use compatible
orthonormal bases indexed by modes of degree $`s`$, allowing multiplicities.
Each mode occurs at consecutive levels and satisfies
```math
 D_k e_{k+1,s}=a_{k,s} e_{k,s},\qquad
 a_{k,s}^2=1-\frac{\lambda_s}{(k+1)(n-k)},\qquad
 \lambda_s=s(n+1-s).
```
When the mode first appears at level $`k+1=s`$, the left side is zero. Degree
zero consists of the constant one.

For completeness start with constants at level zero. Counting additions and
deletions in the two possible orders gives
```math
 (k+1)(n-k)D_kU_k=(n-2k)I+k(n-k+1)U_{k-1}D_{k-1}
```
with the second term absent at $`k=0`$. If an existing degree-$`s`$ mode is a
vector of the current basis, this identity makes it an eigenvector of
$`D_kU_k`$ with eigenvalue $`a_{k,s}^2`$ as above. Its image under $`U_k`$ has
norm $`a_{k,s}`$ and images of distinct modes are orthogonal. Normalize each
nonzero image to continue its mode. Complete by any orthonormal basis of
$`\ker D_k`$, assigning new degree $`k+1`$, which gives the zero value in the
displayed formula. The mode ends if its image is zero. Thus each
nonconstant mode used at a transition has $`\lambda_s\ge n`$.

For a uniform random flag $`(X,X+x)`$ of sizes $`k,k+1`$, the functions
```math
 r_{k,s}(X,x)=
 \frac{e_{k+1,s}(X+x)-D_k e_{k+1,s}(X)}
 {\sqrt{1-a_{k,s}^2}}
```
over all nonconstant modes at level $`k+1`$ are orthonormal. This follows by
subtracting their conditional expectations given $`X`$ and using the
orthogonality of the $`D_k`$ images. Use the same notation on the second
subset lattice, keeping the two copies distinct.

## Bounding the departure from uniformity

Expand $`g_j-1`$ in products of the level-$`j`$ basis functions on the two
sides. Only products of two nonconstant modes occur by uniformity of the
marginals. Fix such a pair of modes, of degrees $`s,t`$. Write $`c_j`$ for its
coefficient, starting with zero before the first common level. At
transition $`k`$ where the pair is present at level $`k+1`$, write $`z_k`$ for
the coefficient of $`g_k(X,Y)(w-1)`$ against $`r_{k,s}(X,x)r_{k,t}(Y,y)`$ on
two independent uniform flags. Bessel's inequality gives
```math
 \sum_{\text{mode pairs}} z_k^2\le \epsilon(k/n)(1+E_k).
```
Indeed the squared norm is the average of $`g_k^2`$ times the conditional
mean square of $`w-1`$.

The coefficient recurrence is
```math
 c_{k+1}=a_{k,s}a_{k,t}c_k+
 \sqrt{(1-a_{k,s}^2)(1-a_{k,t}^2)}\,z_k.
```
To see this, pair the transition density $`g_k w`$ with the product of the
two next-level functions. The term from $`g_k`$ gives the first summand using
$`D_k`$. In the part containing $`w-1`$, the terms with either conditional
expectation vanish since $`w-1`$ has zero row and column means at every
current pair. This leaves exactly the displayed product of residuals.

Set $`v_k=2(k+1)(n-k)/(\lambda_s+\lambda_t)\ge1`$ on these transitions. By
the arithmetic-geometric mean inequality, the coefficients multiplying
$`c_k`$ and $`z_k`$ are at most $`1-1/v_k`$ and $`1/v_k`$, respectively.
Consequently
```math
 2|z_k c_{k+1}|\ \ge\
 (v_k+1)c_{k+1}^2-(v_k-1)c_k^2.
```
Sum on the consecutive transitions generating this pair through level $`K`$
or the mode's end, whichever comes first. The initial coefficient is zero.
Each intermediate $`c_j^2`$ has coefficient $`2+v_{j-1}-v_j`$, at least
$`1+\min(2j/n,1)`$ since
```math
 v_j-v_{j-1}=\frac{2(n-2j)}{\lambda_s+\lambda_t}
 \le\max(1-2j/n,0).
```
The final coefficient is at least two. Using
$`2|z_k c_{k+1}|\le c_{k+1}^2/2+2z_k^2`$, summing over mode pairs and
invoking Bessel's bound yields
```math
 \sum_{j=1}^K W(j/n) E_j\le\sum_{k=0}^{K-1}\epsilon(k/n),
 \qquad W(u)=1/4+\min(u,1/2)-\epsilon(u).
```
In this bound we also subtract $`\epsilon(K/n)E_K`$ on the left. $`W>0`$ on
$`[0,7/10]`$ (it is concave on each of the two intervals divided at $`1/2`$,
and positive at all three endpoints).

## The two walks intersect

Use the backward graphs to obtain the same estimate for the reverse walk,
writing $`E'_t`$ at distance $`t`$ from level $`n`$. Complementing both subsets
identifies its uniform reference law at time $`n-j`$ with the level-$`j`$
reference law. If there is no full path, at each $`j`$ from $`n-K`$ to $`K`$ the
two supports are disjoint. Their densities then have product zero, so the
centered densities have inner product $`-1`$. Thus $`E_j+E'_{n-j}\ge2`$ by
Cauchy–Schwarz.

For $`3/10\le u\le7/10`$ put
```math
 m(u)=\min(W(u),W(1-u))
 =3/4-\frac{1/10}{\min(u,1-u)-1/10}.
```
For instance at $`u\le1/2`$,
$`W(u)-W(1-u)=(1/2-u)( (1/5)/((u-1/10)(9/10-u))-1)\ge0`$. Adding the two
walk estimates and dividing by two gives
```math
 \sum_{j=n-K}^K m(j/n)\le\sum_{k=0}^{K-1}\epsilon(k/n).
```
Set $`b=K/n\in[13/20,7/10]`$. The sum on the left is at least
$`n\int_{1-b}^b m(u)\,du`$. Indeed use right endpoint sums on
$`[1-b,\lfloor n/2\rfloor/n]`$, where $`m`$ increases, then reflect. The two
extra endpoint terms $`2m(1-b)\ge m(1/2)`$ cover either the central
interval for odd $`n`$ or the repeated midpoint for even $`n`$. The sum on the
right is at most $`n\int_0^b\epsilon(u)\,du`$ by monotonicity.

But the difference of these integrals is
```math
 \frac32(b-1/2)-\frac1{10}\log\left(
 \frac{(2/5)^2(9/10)}{(9/10-b)^3}\right).
```
This is increasing on the stated interval and is positive already at
$`b=13/20`$, since $`e^{9/4}>1152/125`$ (take the exponential series through
degree six). This contradiction proves the theorem.

## Examples with linear girth deficits

The degree theorem covers matroids outside the regular, split and
base-orderable classes. Here is a family attaining the sufficient girth
bound up to rounding, with a [split-matroid
comparison](../references.md#prescribed-and-composite-exchanges) using BS,
Proposition 5 and (H1).

Take $`n\ge80`$ and $`c=\lfloor n/20\rfloor-1`$. In a set of size $`2n`$ choose
$`Z\subset H`$ with $`|Z|=n-c`$ and $`|H|=n+c`$. Begin with the matroid of
independent sets satisfying
```math
 |I|\le n,\qquad |I\cap H|\le n-1,\qquad |I\cap Z|\le n-c-1.
```
For augmentation, if the smaller independent set has a saturated
constraint, take the largest saturated set. The larger independent set has
more elements outside it, and any new one there works by nesting. With no
saturated constraint any new element works.

Choose $`T`$ of size $`n-3`$ consisting of $`c+3`$ elements of $`H-Z`$ and $`n-c-6`$
elements outside $`H`$. Identify the six remaining elements outside $`H`$ with
the edges of $`K_4`$. Remove from the bases the four sets $`T\cup L`$ for
triangles $`L`$ of $`K_4`$. All four are bases before removal, as are all their
one-element replacements, and no two of the four are one-element
replacements of each other. Hence the remaining bases satisfy basis
exchange. If a replacement toward a second remaining basis would give a
removed set, there must be another possible incoming element of that second
basis, since otherwise the removed set would be the second basis. This
alternative gives a neighbor of the removed set and so works.

Before removal the dual has the same description with $`H^c,Z^c`$ in place of
$`Z,H`$, by complementing the bases. Both girths are $`n-c`$, witnessed by $`Z`$
and $`H^c`$, respectively. They stay the same after removal. Indeed in either
matroid every smaller independent set that extended to a removed basis
still extends to a neighboring basis, by changing an element outside that
set. Thus the two deficits sum to $`2(c+1)\le n/10`$. The ground set splits
into two bases by dividing each of $`Z,H-Z,H^c`$ as evenly as possible,
assigning any two surplus elements to opposite sides. The resulting
$`n`$-sets each contain more than $`c+3`$ elements of $`H`$, so neither was
removed.

There are no loops or coloops by the girths. Every component contains both
a circuit and a cocircuit, hence has rank and dual rank at least $`n-c-1`$.
Two such components already require more than $`2n`$ elements, so the matroid
is connected. It is nonbinary. In a binary representation in basis
coordinates, each outside column would have at most $`c+1`$ zero entries by
the girth bound. Two such columns sum to a vector of weight at most
$`2(c+1)`$, giving a dependence of size at most $`2(c+1)+2<n-c`$.

The set $`Z`$ remains a circuit. Any $`n`$-set inside $`H`$ meeting $`Z`$ in
$`n-c-1`$ elements is a second circuit, since all its one-element deletions
are independent and can still be extended after the removals. In a
connected split presentation every circuit of size at most $`n`$ must be
contained in a constraint set with capacity one below its size, by
minimality of a violated constraint. The two capacities here are different.
Condition (H1) would bound the intersection by $`(n-c-1)+(n-1)-n=n-c-2`$,
less than the actual intersection.

Finally contracting $`T`$ and restricting to the six edges gives the cycle
matroid of $`K_4`$, since precisely its triangles fail the basis test. The
two trees $`12,23,34`$ and $`13,14,24`$ have no symmetric exchange bijection,
as both $`12`$ and $`34`$ can swap only with $`14`$. Adding $`T`$ to both trees
gives the same obstruction in our matroid, since any such bijection must
fix their common elements.
