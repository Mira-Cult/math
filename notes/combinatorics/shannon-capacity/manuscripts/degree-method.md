# A single tensor product test at growing orders

Suppose
$`T=A_1\otimes\cdots\otimes A_n`$ is a product of order-$`k`$
tensors on $`C_7`$, with nonzero diagonal, over any common field.
Assume $`T`$ restricts diagonally to $`I^k`$ for every independent
set $`I`$ of $`C_7^{\boxtimes n}`$. Only this one product is
tested. When $`k=o(n^{2/3})`$ its geometric rank over the
algebraic closure has lower exponential rate at least $`7/2`$.
This also bounds partition and slice rank from below. In
particular none of these ranks can give an asymptotic improvement
over the Lovász bound in this regime.

The [matching argument](tensor-rank.md#a-single-test-on-a-product-of-different-tensors)
works for $`k=o(\sqrt n)`$. To reach larger orders we allow
some nonconfusable pairs to occur, controlling their weights.
A degree estimate handles these exceptions at a single
coordinate. We then find a subset of legs on which to apply
the estimate, and merge them on the words left over. At the
end we give examples limiting the range of this selection
argument. The exact capacity remains open.

## A one-coordinate estimate

Work over an algebraically closed field $`K`$ of arbitrary
characteristic. Use [geometric rank](tensor-rank.md#geometric-rank-after-merging-two-legs)
over $`K`$, passing to an algebraic closure when necessary.
Let $`T`$ be a tensor of order $`k\ge2`$ on spaces
$`\bigoplus_{i\in V} U_{ji}`$, $`1\le j\le k`$, where
$`V=\mathbb Z/7`$ and the $`U_{ji}`$ are arbitrary finite-dimensional
spaces, including zero spaces. Write $`T_{i_1,\ldots,i_k}`$
for its block on the indicated summands, and put
```math
 T_i=T_{i,\ldots,i},\qquad g_i=\operatorname{GR}(T_i),\qquad
 G=\sum_i g_i .
```

Let $`M\ge2`$ be an integer. After choosing a distinguished leg,
numbered first, suppose there exist positive integers
$`a_2,\ldots,a_k`$ such that at every nonzero block with
$`i_1=i`$,
```math
 M \sum_{j:\,i_j\notin\{i-1,i,i+1\}} a_j
        \ \le\ \sum_{j:\,i_j\ne i} a_j.                          \tag{1}
```
Then
```math
       \operatorname{GR}(T)\ \ge\
          \left(\frac12-\frac{4}{\log_2 M}\right)G .               \tag{2}
```
For instance, if each nonzero block separates at most one pair
of legs, take all weights one and $`M=k-1`$ when $`k\ge3`$.
Indeed, if a leg is separated from the distinguished leg, no
further leg can have the distinguished letter, as that would
give another separated pair.

### Reducing the number of variables

The case $`G=0`$ is immediate. Introduce vectors
$`y_i\in K^{g_i}`$, omitting the variables for $`g_i=0`$.
Write $`y^{[a]}`$ for coordinatewise powering to $`a`$.
For each input block $`x_{j,i}\in U_{ji}`$, $`j\ge2`$, substitute
```math
                       x_{j,i}=L_{j,i}y_i^{[a_j]}
```
using linear maps $`L_{j,i}:K^{g_i}\to U_{ji}`$. For $`g_i=0`$
this means $`x_{j,i}=0`$. Choose these maps so that for each
$`i`$ with $`g_i>0`$,
```math
 T_i(\,\cdot\,,L_{2,i}y_i^{[a_2]},\ldots,L_{k,i}y_i^{[a_k]})=0
       \quad\Longrightarrow\quad y_i=0.                           \tag{3}
```
Such a choice exists. For fixed nonzero $`y_i`$, evaluation
at the indicated powers of $`y_i`$ is surjective and linear in
the coefficients of the maps. Hence the failure set has
codimension $`g_i`$ in the space of coefficients by the
definition of geometric rank. The condition depends only on
$`[y_i]\in\mathbb P^{g_i-1}`$. The incidence set of failures
therefore has dimension at most the dimension of the coefficient
space minus one. A general choice works simultaneously.

Let $`W`$ be a largest irreducible component of the common zero
set of the equations $`T(\,\cdot\,,x_2,\ldots,x_k)=0`$ after
substitution, and $`d=\dim W`$. Then
```math
                       G-d\le\operatorname{GR}(T).                \tag{4}
```
Indeed, take a largest component of the original zero set in the
space of all $`x`$ and multiply it by the $`G`$-dimensional space
of all $`y`$. This product contains the origin, since the original
zero set is a cone and scalar multiplication preserves each
irreducible component. Intersect with the graph of the substitution.
The intersection contains the origin and the number of equations
used to define this graph is the dimension of the space of $`x`$.
The dimension bound for successive hypersurface cuts gives (4),
since the graph projects isomorphically onto the $`y`$-space.

### Dimensions of polynomial spaces on $`W`$

For $`S\subseteq V`$ and each positive integer $`D`$, let $`V_S(D)`$
be the space of restrictions to $`W`$ of polynomials with total
degree in the variables of each block $`y_i`$ bounded by $`MD`$
for $`i\in S`$ and $`D`$ for $`i\notin S`$. Put
```math
 h(S)=\lim_{D\to\infty}\log_M
       \frac{\dim V_S(D)}{\dim V_{\varnothing}(D)},\qquad
 e=d\log_M 2.
```
The dimensions here are values of a multigraded Hilbert function.
For clarity, compactify $`W`$ in $`\prod_i\mathbb P^{g_i}`$ by sending
each block to $`[1:y_i]`$ and taking the closure. Homogenize
separately in each block to see that the restrictions above give
precisely the corresponding homogeneous component of the
coordinate ring of the closure. By
[D’Andrea, Krick and Sombra, §1.2, Proposition 1.8 and Definition 1.9](../references.md#mixed-degrees-and-differentials),
```math
 \dim V_S(D)=D^d P(\mathbf a_S)+O(D^{d-1}),\qquad
 (\mathbf a_S)_i =
 \begin{cases}
  M & i\in S,\\
  1 & i\notin S ,
 \end{cases}
```
where $`P`$ is a nonzero homogeneous polynomial of degree $`d`$
with nonnegative coefficients and degree at most $`g_i`$ in the $`i`$-th
variable. Consequently the limits exist, $`h(\varnothing)=0`$,
$`h(V)=d`$, and adding letter $`i`$ increases $`h`$ by
at most $`g_i`$.

We need the estimate
```math
 h(S\cup R)+h(S\cap R)\le h(S)+h(R)+e.                           \tag{5}
```
For nonzero finite-dimensional subspaces $`P_0,B,C`$ of a field
extension of $`K`$, write a product for the $`K`$-linear span of
the products. We use
```math
          \dim(BC)\dim P_0\le\dim(P_0 B)\dim(P_0 C).
```
Here is the minimal-growth argument of
[Lecouvey, §3.1, Proposition 3.1 and Corollary 3.2](../references.md#growth-of-product-spaces).
Choose a nonzero subspace $`X\subseteq P_0`$ minimizing
$`r=\dim(XB)/\dim X`$. Then
$`\dim(XBC)\le r\dim(XC)`$. To see this, adjoin the elements
of a basis of $`C`$ successively. If $`C_0`$ is the span of
the previously adjoined elements and $`c`$ is next, write
$`Z=\{x\in X:cx\in XC_0\}`$. The increment on the right before
the factor $`r`$ is $`\dim X-\dim Z`$. On the left the increment
is at most $`\dim(XB)-\dim(ZB)`$, since $`cZB\subseteq XBC_0`$.
This is at most $`r(\dim X-\dim Z)`$ by minimality. Now use
$`\dim(BC)\le\dim(XBC)`$ by multiplication by one nonzero
element of $`X`$, and $`r\le\dim(P_0B)/\dim P_0`$.

Apply this inequality in the function field of $`W`$, using
$`P_0=V_{S\cap R}(D), B=V_S(D)`$, and $`C`$ the restrictions
of polynomials in just the blocks of $`R\setminus S`$ of degree
at most $`(M-1)D`$ in each. Splitting monomials by degree gives
$`BC=V_{S\cup R}(D)`$ and $`P_0C=V_R(D)`$, while
$`P_0B\subseteq V_S(2D)`$. Taking logarithms and passing to the
limit proves (5).

### Using the support

If $`i\notin S`$ and $`i-1,i+1\in S`$, we claim that
```math
                         h(S\cup\{i\})\le h(S)+e.                 \tag{6}
```
If $`g_i=0`$ this is immediate. Otherwise in the output block
$`i`$ the equations after substitution are homogeneous of degree
$`\sum_{j=2}^k a_j`$. The terms of that full degree in $`y_i`$
are exactly the components in (3). By (3) and the Nullstellensatz,
the ideal of these forms contains every monomial of sufficiently
large degree in $`y_i`$, say all degrees at least $`b`$.
Write such monomials as sums of the leading forms with homogeneous
polynomial coefficients in $`y_i`$ of the complementary degree.

On $`W`$, replace each leading form by the negative of the
remaining terms in its equation. In each resulting monomial the
degree in $`y_i`$ decreases by a positive integer $`s`$. The other
blocks gain total degree $`s`$, and those outside the closed
neighborhood of $`i`$ gain total degree at most $`s/M`$ by (1).
Repeat until the degree in $`y_i`$ is less than $`b`$. Starting
from a monomial in $`V_{S\cup\{i\}}(D)`$, the cumulative decrease
on each path is at most $`MD`$. Hence neither neighbor gains more
than $`MD`$, and all remote variables together gain at most $`D`$.
For $`D\ge b`$ this proves
$`V_{S\cup\{i\}}(D)\subseteq V_S(2D)`$. The dimension formula
gives (6).

### The cycle inequality

Set $`f(S)=\sum_{i\in S}g_i+h(V\setminus S)-d`$.
Then $`f(\varnothing)=0,\ f(V)=G-d`$, and $`f`$ is increasing by
the increment bound. It satisfies (5) with $`f`$ in place of $`h`$,
by complementation. When $`i\notin S`$ has no neighbor in $`S`$,
equation (6) yields $`f(S\cup\{i\})-f(S)\ge g_i-e`$.
Abbreviate vertex sets by their labels. We have
```math
 f(01)+f(12)\ge f(1)+f(012)-e\ge g_0+g_1+g_2-4e
```
by $`f(012)\ge f(02)`$. Add $`3,5`$ to $`01`$, and $`4,6`$ to
$`12`$, then use monotonicity. This gives $`2f(V)\ge G-8e`$.
Now (4) and $`e\le G/\log_2 M`$ prove (2).

## Iterating on words

Let $`T`$ be a tensor on a subset $`I`$ of words in $`V^n`$,
with nonzero diagonal. Suppose that on each of $`r`$ chosen
coordinates the letter tuples of all nonzero entries satisfy
(1) for the same $`M>256`$. The distinguished leg and weights
may vary between coordinates. Then
```math
 \operatorname{GR}(T)\ge
       \left(\frac12-\frac4{\log_2 M}\right)^r
       \frac{|I|}{7^{n-r}} .
```
In fact split the spaces by one chosen coordinate at a time and
apply (2). The diagonal blocks are restrictions to words with
that coordinate fixed. They retain every remaining hypothesis.
At the leaves a nonempty restriction has rank at least one since
some diagonal entry survives. Each leaf contains at most
$`7^{n-r}`$ words.

For example, suppose each supported tuple of each factor
of a product on all words separates at most one pair. A pair
is separated when its labels are different and nonadjacent.
One can take $`M=k-1`$ and $`r=n`$, so when $`k\to\infty`$
the lower exponential rate is at least $`7/2`$. This includes
arbitrary mixtures of clique tuples and witnesses with one
separated pair. It requires no concentration of labels.

This example arises naturally for a repeated tensor with nonzero
diagonal and [no forced pair](tensor-rank.md#recognizing-the-support-condition)
passing the diagonal test at $`n=\binom k2-1`$ for $`k\ge3`$.
Indeed, if a tuple separated two pairs, choose it in one position
and a witness for each remaining pair in a separate position.
Pad by constant diagonal entries to reach length $`n`$. This would
give a nonzero entry on $`k`$ distinct mutually nonadjacent words.

## A single test at varying orders

Write $`x\sim y`$ for equality or adjacency in $`C_7`$.
Let $`A_1,\ldots,A_n`$ be order-$`k\ge2`$ tensors on $`C_7`$, over any
common field, with nonzero diagonal. Suppose the one product
$`T=\bigotimes_{i=1}^n A_i`$ restricts diagonally to every independent
subset of $`C_7^{\boxtimes n}`$. Fix an integer $`M>256`$, put
$`b=1/2-4/\log_2 M`$, and write $`D=\lceil20 M k^{3/2}\rceil`$.
Then
```math
     \operatorname{GR}(T)\ \ge\ 7^n b^n 7^{-D}.                 \tag{7}
```
In particular, if $`k=o(n^{2/3})`$, one can take $`M\to\infty`$
slowly enough that $`D=o(n)`$. The lower exponential rate is then
at least $`7/2`$. The conclusion holds for geometric rank over the
algebraic closure, and hence for partition and slice ranks over the
original field. No equality among the factors is assumed.

### Selecting a subset of legs

At any stage partition the original legs into $`a\ge2`$ blocks and
form the $`a`$-leg factors by requiring equality of labels within
each block. These factors still have nonzero diagonal and the same
product test, by repeating the labels on the merged legs. Call the
$`a`$ blocks the current legs. Put
```math
       \lambda=\frac1{2M}, \qquad \delta=\lambda^2 .
```

We show that some set $`P`$ of at least two current legs, a
distinguished $`p\in P`$, and positive integer weights $`w_j`$ on
$`P\setminus\{p\}`$ satisfy
```math
 M\!\sum_{j\in P\setminus\{p\}:u_j\not\sim u_p}w_j
 \ \le\ \sum_{j\in P\setminus\{p\}:u_j\ne u_p}w_j             \tag{8}
```
for every supported tuple $`u`$ of each current factor outside at
most $`D`$ positions. Importantly, the tuple is unrestricted on
the other legs.

Begin with the complete graph $`E`$ on the current legs, its edges
representing pairs still to be separated. If $`e=|E|>0`$, set
$`L=e^2/(4a^3)`$. Whenever a remaining position admits a supported
tuple separating at least $`\delta L`$ edges of $`E`$, take the
tuple, delete these edges and remove the position. Here separating
means assigning distinct nonadjacent symbols. We cannot delete all
edges. Otherwise the chosen tuples, padded by constant entries at
unused positions, would give a nonzero entry on $`a`$ distinct
mutually nonadjacent words, contradicting the product test.

The number of removed positions is at most $`D`$. Indeed at each
step at least $`\max(1,e^2/Q^2)`$ edges disappear, where
$`Q=2a^{3/2}/\sqrt\delta=4M a^{3/2}`$.
For steps starting and ending above $`Q`$, $`1/e`$ increases by
at least $`1/Q^2`$, so there are at most $`Q`$ such steps.
There is at most one step crossing $`Q`$, and at most $`Q`$ further
steps. This gives the asserted bound.

At termination keep the nonempty graph $`E`$ with its final values
of $`e,L`$. Delete vertices of degree less than $`e/a`$ until none
remain. A nonempty subgraph of minimum degree at least $`e/a`$
survives, since deleting all vertices would remove fewer than $`e`$
edges. Pick any surviving vertex $`p`$. Make a bipartite graph
between a copy of the surviving vertex set and a copy of the
surviving neighbors of $`p`$, using the surviving edges. It has
at least $`e^2/a^2`$ edges. Peel vertices of degree less than
$`L=e^2/(4a^3)`$ on either side. Since there are at most $`2a`$
vertices, fewer than $`e^2/(2a^2)`$ edges can be removed. Denote
the remaining sides by $`X,Y`$ and the bipartite degrees by $`d_v`$
with the side understood. The minimum degree is at least $`L`$.
The sides may overlap as sets of current legs, and $`Y`$ consists
of neighbors of $`p`$ in $`E`$.

Fix a supported tuple at a remaining position. For $`Z=X,Y`$
write $`F_Z`$ for the sum of degrees on the side $`Z`$ whose labels
are nonconfusable with $`u_p`$, and $`D_Z`$ for the sum whose labels
differ from $`u_p`$. Fewer than $`\delta L`$ vertices of $`Y`$ are
nonconfusable with $`u_p`$, since each gives a separated edge from
$`p`$. Fewer than $`2\delta L`$ bipartite edges are separated, since
each edge of $`E`$ occurs at most twice. In counting edges incident
with nonconfusable vertices of $`Y`$, those whose other endpoint
has label $`u_p`$ are separated. Each of the other endpoints in
$`X`$ can contribute at most $`\delta L\le\delta d_v`$ edges.
Thus
```math
  F_Y\le\delta D_X+2\delta L,\qquad
  F_X\le D_Y+2\delta L .
```
The second inequality counts edges from nonconfusable vertices of
$`X`$ and bounds contributions from the other endpoints by their
full degrees. Each positive $`F_Z`$ is at least $`L`$, so
```math
 (1-2\delta)(F_Y+\lambda F_X)
       \le \delta D_X+\lambda D_Y
       =\lambda(D_Y+\lambda D_X).
```
Since $`\lambda/(1-2\delta)\le1/M`$, this proves (8) for
$`P=\{p\}\cup X\cup Y`$ by giving each vertex in $`Y`$ its degree
and each in $`X`$ its degree times $`\lambda`$, adding weights on
overlap, omitting $`p`$, then clearing denominators. This argument
uses no choices depending on the particular supported tuple.

### Merging without accumulation of the loss

For every partition into $`a`$ current legs and every subset
$`S\subseteq V(C_7^{\boxtimes n})`$, let $`U`$ be the product of the
current factors restricted to $`S^a`$. We show by induction on
$`a\ge2`$ that
```math
                 \operatorname{GR}(U)\ \ge\ b^n 7^{-D}|S|.    \tag{9}
```
We only use the product test on the full word alphabet to select
$`P`$ as above, even if the rank estimate is needed on a subset.

First note that *any* tensor on $`|P|`$ legs supported on projections
of entries of $`U`$ to $`P`$, and with nonzero diagonal on a subset
$`I\subseteq S`$, has geometric rank at least $`b^n7^{-D}|I|`$.
Restrict to $`I`$, and then to a largest class of words agreeing at
all the removed positions, of size at least $`7^{-D}|I|`$.
The remaining positions satisfy (8) on every projected support entry.
With $`d'\le D`$ positions removed, applying (2) at each of
the $`n-d'`$ remaining positions gives at least $`b^{n-d'}`$
times this size. Each surviving singleton word contributes one
at the leaves.

If $`P`$ consists of every current leg we are done. This includes
$`a=2`$. Otherwise leave one leg of $`P`$ free in the zero-set definition
of geometric rank. Choose a generic point $`(x,y)`$ of a largest
irreducible component of this zero set, where $`x`$ consists of
the vectors for the legs outside $`P`$ and $`y`$ the other input
vectors. Write $`W`$ for the closure of the projection of the
component onto the $`x`$-space. Contract the legs outside $`P`$
against $`x`$, obtaining a tensor $`U_x`$ on $`P`$ with entries
in $`K(x)`$, and let $`r`$ be its geometric rank over
$`\overline{K(x)}`$. Then
```math
               \operatorname{GR}(U)\ge r+\operatorname{codim} W .
```
Indeed $`\operatorname{trdeg}_K K(x)=\dim W`$. The further
transcendence degree contributed by $`y`$ is at most
$`(|P|-1)|S|-r`$, since $`y`$ belongs to the zero set of $`U_x`$.
The total is the dimension of the chosen component, proving the
inequality.

Let $`I=\{z\in S:U_x(z,\ldots,z)\ne0\}`$.
Each entry of $`U_x`$ can be nonzero only on the projected support,
so $`r\ge b^n 7^{-D}|I|`$ by the preceding estimate. Merge the
legs in $`P`$ into one common label and restrict that leg to
$`J=S\setminus I`$. The new zero set with this leg free contains
$`W`$, since the corresponding polynomials vanish at its generic point.
Restrict the other legs also to $`J`$, which cannot increase
geometric rank. The resulting tensor is the product for the
coarser partition restricted to $`J`$, so induction gives
$`\operatorname{codim} W\ge b^n 7^{-D}|J|`$.
Adding proves (9), and the discrete partition with the full
alphabet gives (7).

In particular no factor $`7^{-D}`$ is charged twice on a given
word. The omitted positions are used only for the estimate on
$`I`$. The induction on $`J`$ retains all the original positions.

## Limitation of the weighted-leg selection argument

The exponent $`2/3`$ in the selection argument cannot be enlarged
without further ideas. For infinitely many orders $`k\sim 2n^{2/3}`$
there is a repeated factor passing the product test at length $`n`$
which admits no weighted selection (8) even in a single position,
on any subset of at least two legs, with $`M>2`$. This concerns
the selection method only.

Let $`q`$ be a prime, and use the following bipartite graph $`E`$
on $`k=2(q^2+q+1)`$ legs. The parts consist of the one- and
two-dimensional subspaces of $`\mathbb F_q^3`$ with edges given
by inclusion. There are $`q^2+q+1`$ one-dimensional subspaces
by counting nonzero vectors up to scaling, and as many
two-dimensional subspaces by duality. Each vertex has degree
$`d=q+1`$ by counting the lines in a two-space or a quotient
two-space. There is no four-cycle since two distinct
one-dimensional subspaces span a unique two-space.

Take the tensor over any field with entries one at the following
tuples and zero elsewhere. Use $`N(p)`$ for the neighbors in $`E`$.

* Include all constant tuples.
* For every $`p`$ include $`V_p`$ with label $`0`$ on $`p`$,
  $`1`$ on $`N(p)`$, and $`2`$ elsewhere.
* For each ordered edge $`pr`$ include $`U_{p,r}`$ with label $`2`$
  on $`r`$, $`1`$ on $`N(r)\setminus\{p\}`$, and $`0`$ elsewhere.

One may freely add all tuples whose labels lie in a clique of
$`C_7`$, and all rotations or reflections of the displayed letter
assignments in $`C_7`$. Every pair of legs can be separated. An
edge $`pr`$ is separated by $`U_{p,r}`$, and a nonedge from $`p`$
by $`V_p`$. Each $`V_p`$ separates no edge of $`E`$, whereas
$`U_{p,r}`$ separates exactly the edge $`pr`$.

To check the product test, undo any rotations or reflections
separately at each position. This preserves both equality and
confusability. Suppose a sequence of supported tuples
gives a nonzero off-diagonal entry on an independent set of words.
Then any two legs differing in at least one position must be
separated somewhere. At least one position is of type $`U`$ or
$`V`$, since otherwise all words are pairwise confusable. Such
a position has a label occurring exactly once, so every edge at
its unique vertex must be separated. The set $`F`$ of vertices
whose incident edges are all separated is therefore nonempty.

Every $`r\in F`$ has at least $`d-1=q`$ neighbors in $`F`$.
If $`U_{p,r}`$ occurs for some $`p`$, every neighbor $`s\ne p`$
of $`r`$ has label $`1`$ there and all its neighbors have labels
$`0`$ or $`2`$, by bipartiteness. Thus $`s`$ differs from each
of them and belongs to $`F`$. If no such $`U_{p,r}`$ occurs,
each edge $`rs`$ must be separated by $`U_{r,s}`$. Then the
label at $`s`$ occurs just once and $`s\in F`$ again.

A bipartite graph without a four-cycle and with minimum degree
at least $`q`$ has at least $`2(1+q(q-1))`$ vertices. In each
part a chosen vertex has at least $`q(q-1)`$ distinct other
vertices at distance two. Applied to $`E[F]`$, this gives
```math
   \#\{\text{separated edges}\} \ \ge\ d |F|/2
        \ \ge\ (q+1)(q^2-q+1)=q^3+1.
```
Since no position separates more than one edge, the test passes
at $`n=q^3`$.

Finally fix any distinguished $`p`$ and any nonnegative weights
on the other legs with sum one, allowing zero weights to ignore
legs outside a proposed selection. Let $`a`$ be the weight of
$`N(p)`$. In $`V_p`$ the weight nonconfusable with $`p`$ is
$`1-a`$, and the weight different from $`p`$ is one. Summing
these two quantities for $`U_{p,r}`$ over $`r\in N(p)`$ gives
$`a`$ and at most one, respectively. Indeed the sets
$`\{r\}\cup(N(r)\setminus\{p\})`$ are disjoint by bipartiteness
and the absence of four-cycles. Applying (8) to these tuples
would give $`M(1-a)\le1`$ and $`Ma\le1`$, hence $`M\le2`$.
