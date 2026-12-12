# Signed complementary minors and greedy serial exchanges

Let $`A,B`$ be labeled bases in a complex representation of a matroid.
Use parallel copies for shared elements. Normalize the columns of
$`A\sqcup B`$ to $`[I\mid H]`$, where $`H`$ is nonsingular of order $`n\ge1`$.
We investigate [Gabow's two-block problem](../README.md#the-open-problem) for this
specific pair. No sign or metric hypothesis below is asserted for all
pairs in the represented matroid.

For $`X\subseteq A`$, $`Y\subseteq B`$, $`|X|=|Y|=t`$, set
```math
 w(X,Y)=
 (-1)^{\sum X+\sum Y}
 \frac{\det H[X,Y]\det H[A-X,B-Y]}{\det H},
```
using the indices $`1,\ldots,n`$ in the two bases. This weight is nonzero
exactly for the feasible pairs, those for which
$`C=A-X+Y`$ and $`D=B-Y+X`$ are bases. It is unchanged on complementing
both sets. All determinants use the given order and an empty determinant
is one.

## Prescribed orders

**Proposition.** Suppose that whenever $`w(X,Y)\ne0`$ and $`X'`$ is
obtained from $`X`$ by a single replacement,
```math
 \operatorname{Re}\big(w(X',Y)/w(X,Y)\big)\ge0.
```
Then every feasible pair can be made a cut in a full serial symmetric
exchange, with the order of $`A`$ arbitrarily prescribed subject to $`X`$
coming first. Any feasible prefix admits any prescribed order of the
unused $`A`$-elements in its continuation. The analogous statements with
the two sides interchanged follow from the corresponding condition in
$`Y`$. In particular all these conclusions hold if all weights are real
and nonnegative.

Indeed, write
$`p_\pi=\operatorname{sgn}(\pi)\prod_i H_{i,\pi(i)}/\det H`$.
Permutation expansion gives $`w(X,Y)=\sum_{\pi(X)=Y}p_\pi`$, since moving
$`X,Y`$ to the front contributes the displayed sign. For each $`a\notin X`$,
```math
 \sum_{b\notin Y} w(X+a,Y+b)
 =
 w(X,Y)+\sum_{x\in X}w(X-x+a,Y).
```
A contributing permutation maps $`X`$ to $`Y`$ or maps $`a`$ into $`Y`$ and
a unique $`x\in X`$ outside $`Y`$. Dividing by $`w(X,Y)\ne0`$ and taking real
parts shows some summand on the left is nonzero. Thus greedy extension
works with any specified next $`a`$. To reach the specified cut, extend
its complement using the elements of $`X`$ in reverse prescribed order.
Reverse and complement this chain to obtain the prefix. Extend directly
from the cut for the suffix.

## Arbitrary greedy prefixes

Let $`J`$ be the coordinate matrix of $`D`$ in $`C`$ at a feasible state.
For $`c\in C,d\in D`$ let
```math
 R_{cd}=J_{cd}(J^{-1})_{dc}.
```
Its row and column sums are all one. For a forward exchange
$`c\in A-X,d\in B-Y`$, or a backward exchange $`c\in Y,d\in X`$, this
entry equals the new weight divided by the current weight. To check
signs, let $`M=[I\mid H]`$ and assign to the ordered pair of complementary
sets $`(C,D)`$ the number
```math
 f(C,D)=\operatorname{sgn}(C,D)\det M_C\det M_D,
```
where the sign is for concatenation in the global order $`A,B`$. This
does not depend on the chosen orders within $`C,D`$. Order $`C,D`$ by starting from $`A,B`$
and swapping the elements of $`X,Y`$ in their original slots, matching
them in increasing index order. The concatenation has sign $`(-1)^t`$,
while $`\det M_C=\det H[X,Y]`$ and
$`\det M_D=(-1)^{\sum X+\sum Y}\det H[A-X,B-Y]`$ by expansion in the
identity columns.
Thus $`f(C,D)=(-1)^t w(X,Y)\det H`$. Interchanging two slots in different
bases multiplies $`f`$ by $`-R_{cd}`$ by the one-column determinant formula.
For a forward or backward exchange the parity of $`t`$ changes, as claimed.

Subtracting the sum of the columns indexed by $`X`$ from the sum of the
rows indexed by $`A-X`$ now gives
```math
 \sum_{a\in A-X,b\in B-Y}R_{ab}
 -\sum_{y\in Y,x\in X}R_{yx}=n-2t.
```
At the end of *any* maximal greedy prefix the forward block vanishes
entrywise. Hence the following bounds apply.

1. If $`|R_{yx}|\le K`$ at every feasible state for all backward entries,
   where $`K>0`$, then $`n-2t\le Kt^2`$ and
   $`t\ge n/(1+\sqrt{1+Kn})`$. In particular if two adjacent bases in
   the restriction to $`A\sqcup B`$ have nonzero determinant magnitudes
   within a factor $`L`$ of one another, uniformly over adjacent bases,
   we may take $`K=L^2`$ by the one-column formula. This gives
   $`\Omega_L(\sqrt n)`$ for bounded ratios. It includes integer
   representations with every nonzero maximal minor of magnitude at
   most $`L`$. For regular matroids the full exchange is known
   [BMS-R, Theorem 1.2](../references.md#prescribed-and-composite-exchanges).
2. If $`\sum_{d\in D}|R_{yd}|\le L`$ for each $`y\in Y`$ at every feasible
   state, then $`t\ge 2n/(3+L)`$. Indeed the negative parts of the real
   entries $`\operatorname{Re} R_{yd}`$ in each such row sum to at most
   $`(L-1)/2`$. A sufficient hypothesis is that each $`J`$, after
   state-dependent row and column scalings by nonzero scalars, has
   spectral condition number at most $`L`$. The scalings leave $`R`$
   invariant and Cauchy–Schwarz bounds the row mass by
   $`\|J\|_2\|J^{-1}\|_2`$.

Under each promise a maximal prefix can be found by greedy basis tests
in polynomially many oracle calls. Likewise under the first proposition
one can use basis tests in the specified row order. The algorithms do
not test the promises.

## Examples

Unitary $`H`$ has $`w(X,Y)=|\det H[X,Y]|^2`$, by the complementary-minor
identity applied to $`H^{-1}=H^*`$. Indeed, after moving $`X,Y`$ to the
front, the determinant of the leading $`t`$-square block of the inverse
is the determinant of the trailing complementary block divided by the
determinant of the matrix, by the Schur complement formula and continuity.
Row and column scalings leave $`w`$ invariant.

For every $`m\ge4`$ use the Walsh matrix of order $`n=2^m`$,
$`H_{a,b}=(-1)^{a\cdot b}`$ for $`a,b\in\mathbb F_2^m`$. It is unitary
after scaling by $`1/\sqrt n`$. Either keep $`H`$ or add $`1/(2n!)`$ to
its entry in row $`e_4`$, column $`0`$. Every nonzero minor keeps its sign
by the cofactor bound $`(n-1)!`$. In a complementary pair of minors both
originally singular, at least one is unchanged since the two blocks
are disjoint. Thus the perturbation preserves the set of feasible pairs
and the nonnegativity of all weights. It destroys diagonal equivalence
to a unitary matrix. Orthogonality of the unaffected rows would force
the squared magnitudes of the column scalings to be constant, since
each nonzero binary frequency is a sum of two unaffected row indices
and the Walsh characters form an orthogonal basis. The perturbed row
would then have nonzero inner product with every unaffected row.

These pairs do not admit a single bijection $`\pi:A\to B`$ allowing
all subset exchanges. In fact feasibility of every two-element exchange
would imply $`(x+y)\cdot(\pi x+\pi y)=1`$ for all distinct binary indices
$`x,y`$ by testing the unperturbed two-by-two minors. Translate the values
of $`\pi`$ to make $`\pi(0)=0`$. Then $`x\cdot\pi x=1`$ for $`x\ne0`$, so
$`L=(x\cdot\pi y)_{x,y\ne0}`$ over $`\mathbb F_2`$ has
$`L+L^T=I+\mathbf1\mathbf1^T`$. The latter has rank $`n-2`$, whereas
$`\operatorname{rank} L\le m`$ and $`n-2>2m`$.

The matroids are neither binary nor split. Contract all identity columns
except those indexed by $`0,e_1,e_2,e_3`$, and keep just those four
identity columns and Walsh columns $`b=0,b'=e_4,c=e_1`$. This connected
rank-four minor has a parallel pair $`b,b'`$ and a circuit consisting of
$`b,c`$ and the identity column indexed by $`e_1`$. Connectedness follows
from the full support of each Walsh column. Contracting the identity
columns indexed by $`e_2,e_3`$ and discarding $`b'`$ gives $`U_{2,4}`$.

If the rank-four minor were split, use the elementary presentation
from [BS, Propositions 4(a), 5 and Lemma 6](../references.md#prescribed-and-composite-exchanges),
as in the [split argument](split-prefix.md). Each of the two circuits
$`Z`$ just exhibited is contained in a hyperedge of bound $`|Z|-1`$.
Indeed extend $`Z-b`$ to a basis $`F`$. For each $`u\in F-(Z-b)`$ the
replacement $`F-u+b`$ is dependent and so violates a hyperedge tight on
$`F`$ containing $`b`$ and missing $`u`$. By the intersection inequality at
most one tight hyperedge contains $`b\notin F`$. It therefore misses
all such $`u`$ and must contain every member of $`Z-b`$, since replacing
any of those by $`b`$ succeeds. Its bound is $`|Z|-1`$. This gives distinct
hyperedges of bounds one and two, violating the intersection upper
bound $`1+2-4`$. Minor closure excludes splitness of the original matroids.

## Sharpness for greedy exchanges, even with positive weights

There are pairs in simple graphic matroids with a maximal greedy prefix
of order $`\sqrt n`$ along which every weight is one. Thus even taking
a largest positive weight ratio at each step can attain the square-root
order in the greedy bound. This concerns greedy choices only. A full
exchange exists by the regular case.

Fix $`m\ge6`$. Use the vertices
```math
 (i,j),\qquad i,j\ge1,\qquad i+j\le m+1,\quad j\le m-1.
```
Write $`h(i,j)`$ for a unit edge to the right, from $`(i,j)`$ to $`(i,j+1)`$,
and $`v(i,j)`$ for a unit edge down, from $`(i,j)`$ to $`(i+1,j)`$. Let
$`C`$ be the path through the rows in increasing order of $`i`$, visiting
each row from left to right. Let $`D`$ be the path through the columns
in increasing order of $`j`$, visiting each column from bottom to top.
Besides the horizontal edges of $`C`$ and vertical edges of $`D`$, there
are the transitions
```math
 a_i:(i,\min(m-1,m+1-i))\longrightarrow(i+1,1),
 \qquad 1\le i\le m-1,
```
```math
 b_j:(1,j)\longrightarrow(m-j,j+1),
 \qquad 1\le j\le m-2.
```
These paths are edge-disjoint and their union is simple.

No horizontal edge of $`C`$ exchanges symmetrically with a vertical
edge of $`D`$. Indeed $`v(k,l)`$ on the $`D`$-path joining the endpoints
of $`h(i,j)`$ requires $`l=j,k<i`$ or $`l=j+1,k\ge i`$.
Conversely $`h(i,j)`$ on the $`C`$-path joining the endpoints of $`v(k,l)`$
requires $`i=k,j\ge l`$ or $`i=k+1,j<l`$. These are incompatible.

Represent the cycle matroid by the signed incidence matrix with one
row removed. Every tree has determinant of magnitude one by leaf
expansion. An edge expressed in a tree basis has coefficients $`+1,-1`$
along its oriented path according as the traversal agrees or disagrees
with the edge orientations, and zero elsewhere, by telescoping.
Consequently an exchange has $`R=1`$ when the two traversals of the
exchanged edges in the opposite trees have equal nonzero signs.

Starting with $`C,D`$, do the following exchanges. The left entry of
each pair comes from $`C`$ and the right entry from $`D`$.

1. Exchange $`a_i,v(i,1)`$ for $`i=1,\ldots,m-1`$, in order.
   The first tree has entire rows, and replacing $`a_i`$ by $`v(i,1)`$
   joins the same consecutive rows. In the second tree the part
   of column $`1`$ from row $`i`$ down is attached to the rest at
   $`(i,1)`$ by $`b_1`$ if $`i=1`$ or by $`a_{i-1}`$ otherwise.
   Thus the path for $`a_i`$ traverses $`v(i,1)`$ downwards.
   Both signs are positive.
2. Exchange $`h(m-j,j),b_j`$ for $`j=m-2,m-3,\ldots,3`$, in that order.
   The first tree consists of rows joined along column $`1`$.
   Each exchange detaches the rightmost vertex of a different row
   and reattaches it to the top row. In the second tree, contracting
   the vertical columns $`2,\ldots,m-1`$ gives a path through these
   columns, with vertices of column $`1`$ attached as leaves.
   Each move replaces a link of this path by another link between
   the same two columns. Again both signs are positive.
3. Make the four exchanges in this table, in order.
   The last column lists the common traversal sign.

| First tree | Second tree | Sign |
| --- | --- | --- |
| $`h(1,1)`$ | $`v(1,2)`$ | $`-`$ |
| $`h(2,1)`$ | $`b_2`$ | $`-`$ |
| $`h(1,2)`$ | $`v(2,m-2)`$ | $`+`$ |
| $`h(m-1,1)`$ | $`b_1`$ | $`+`$ |

For the first line the path for $`v(1,2)`$ goes left to column $`1`$,
and the path for $`h(1,1)`$ follows $`b_1`$ to the bottom of column $`2`$
and then goes up. For the second line the path for $`b_2`$ now starts
down $`v(1,2)`$ and left along $`h(2,1)`$. The path for $`h(2,1)`$ starts
by reversing $`a_1`$ and follows the chain of columns back through
$`b_2`$ to the top of column $`2`$ before entering that column from
below via $`h(1,1)`$ and $`b_1`$.

For the third line the path for $`v(2,m-2)`$ goes left along row $`2`$,
up to $`(1,2)`$ and right along the top row to $`b_{m-3}`$.
The path for $`h(1,2)`$ reaches the last column via $`(2,1)`$ and $`a_1`$
and runs back towards column $`3`$. It enters column $`m-2`$ in row $`2`$
and leaves it in row $`3`$. Finally the path for $`b_1`$ goes down
column $`1`$ and right along $`h(m-1,1)`$. The other path starts by
reversing $`a_{m-2}`$ into column $`3`$ and now proceeds to the top
of column $`1`$ via $`h(1,2)`$ and $`h(1,1)`$, then takes $`b_1`$.

Let $`A,B`$ be the resulting trees. From $`A,B`$ reversing the listed
exchanges gives a prefix of length $`2m-1`$ with every ratio one, since
the reverse ratios are reciprocal. Back at $`C,D`$ all transitions have
been used, leaving only horizontal against vertical edges. Therefore
the prefix is maximal, and the rank is $`n=m(m+1)/2-2`$.

## A criterion from the initial Gram matrix

Keep the notation $`[I\mid H]`$ for a complex representation and put
$`S=HH^*`$. Here $`H^*`$ denotes conjugate transpose. For a prescribed
order on $`A`$ let $`X_t`$ denote its first $`t`$ rows. Write $`S[X]`$ for a
principal submatrix, and put
```math
 d(X)=1-\frac{1}{\det S[X]\det S^{-1}[X]} .
```
If
```math
 \sum_{t=1}^k d(X_t)<1,
```
there is a serial prefix of length $`k`$ in this order. In particular
$`k=n-1`$ suffices for full exchange, since the last remaining pair may
then be exchanged. The criterion needs no conditions on the matrices
encountered during the path.

For each $`t`$ there is a probability distribution on the $`t`$-sets of
$`B`$ given by
```math
 p_t(Y)=\frac{|\det H[X_t,Y]|^2}{\det S[X_t]}.
```
By Cauchy–Binet it sums to one. These distributions admit a joint
realization on a nested chain $`Y_1\subset\cdots\subset Y_k`$. To see
this, orthonormalize the rows in order and write $`\omega_t`$ for the
exterior product of the first $`t`$ orthonormal rows. In the orthonormal
coordinate basis the squared magnitudes of its coefficients are
$`p_t(Y)`$, since orthonormalization only rescales the wedge. For a
collection $`\mathcal D`$ of $`(t+1)`$-sets write $`\partial\mathcal D`$
for the $`t`$-sets contained in some member. Projecting $`\omega_{t+1}`$
onto $`\mathcal D`$ gives the same result as first projecting
$`\omega_t`$ onto $`\partial\mathcal D`$, then wedging with the next
orthonormal row and projecting onto $`\mathcal D`$. Wedging with a unit
vector has norm at most one, as seen in an orthonormal basis containing
that vector. Thus
```math
 p_{t+1}(\mathcal D)\le p_t(\partial\mathcal D).
```
These are precisely the bipartite transportation inequalities for
coupling adjacent levels along inclusions. For example, use source
capacities $`p_{t+1}`$ on the larger sets, sink capacities $`p_t`$ on
the smaller sets, and capacities one on the inclusion edges.
Every cut has capacity at least one, giving a unit flow. Using the
conditional transitions of these couplings in sequence gives the chain.

Put $`K=H^{-T}`$ with ordinary transpose. Its minors satisfy
$`w(X,Y)=\det H[X,Y]\det K[X,Y]`$ by the complementary-minor identity.
For fixed $`X=X_t`$, summing only over feasible $`Y`$ and using
Cauchy–Schwarz gives
```math
 1=\left|\sum_Y w(X,Y)\right|^2
 \le \Pr[(X,Y_t)\text{ feasible}]\,
        \det S[X]\det S^{-1}[X].
```
Here $`KK^*=\overline{S^{-1}}`$ and Cauchy–Binet bounds the sum of
squared $`K`$-minors by the last determinant. Thus $`d(X_t)`$ bounds
the failure probability at level $`t`$, and the sum condition proves
the result by the union bound.

For an order-independent consequence let $`\kappa`$ be the spectral
condition number of $`H`$. Put $`\theta=(\kappa-\kappa^{-1})^2/4`$.
Then
```math
 d(X)\le 1-(1+\theta)^{-\min(|X|,n-|X|)}
 \le \theta\min(|X|,n-|X|).
```
Indeed, for the smallest and largest eigenvalues $`l,u`$ of $`S`$
we have $`S+lu S^{-1}\preceq(l+u)I`$ by diagonalization. Restrict
to $`X`$, multiply on both sides by $`S[X]^{1/2}`$, and use
$`(l+u)S[X]-S[X]^2\preceq (l+u)^2 I/4`$. This bounds
$`\det S[X]\det S^{-1}[X]`$ by
$`((l+u)^2/(4lu))^{|X|}=(1+\theta)^{|X|}`$.
The product is unchanged by complementing $`X`$, by the complementary-minor
identity. Consequently every order is possible when
```math
 \theta\lfloor n^2/4\rfloor<1.
```
For example this holds when $`\kappa\le1+2/n`$. Nonzero diagonal scalings
of the rows and columns of $`H`$ preserve all feasible states, so the
criterion may be applied after such scalings.

The Gram condition can apply even when some horizontal weight ratios
are negative. In the Walsh example of order $`n=2^m`$, $`m\ge4`$, use
two perturbations at row-column positions $`(e_4,0)`$ and
$`(e_4+e_2,e_4)`$, leaving all other entries unchanged. Consider
$`X=\{0,e_4\}`$ and $`Y=\{0,e_2\}`$. Initially $`H[X,Y]`$ is all ones.
Its determinant becomes nonzero under the first perturbation. The
complementary block has corank one. Indeed its right kernel consists
of the vectors supported off $`Y`$ mapped by the full Walsh matrix to
vectors supported on $`X`$. By Walsh inversion this kernel is spanned
by the difference of characters indexed by $`0,e_4`$, nonzero at
$`e_4`$. Similarly its left kernel is spanned by the difference of
characters indexed by $`0,e_2`$, nonzero at $`e_4+e_2`$. Therefore the
cofactor at the second perturbation is nonzero, by the adjugate
identity for a matrix of corank one.

Take sufficiently small equal magnitudes and choose the signs to
give $`w(X,Y)<0`$. Replacing row $`e_4`$ of $`X`$ by $`e_2`$ still gives
a positive weight by continuity, so the sign criterion fails.
The Gram criterion holds by continuity as well. No single bijection
can realize all subset exchanges, since on the $`n-2`$ unaffected rows
the two-by-two condition of the Walsh example still holds. Its
rank argument on the $`n-3`$ nonzero unaffected rows gives
$`n-4\le 2m`$, a contradiction.
