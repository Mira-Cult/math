# A local inequality for fractional Haemers and categorical products

In this note an edge means distinguishability. All graphs are
nonempty, finite and simple. Fix any field $`\mathbb F`$ and put
```math
                  T(H)=H_{\mathbb F}(\overline H),
```
the [fractional Haemers bound](mycielski-layers.md#fractional-haemers-reaches-the-bound)
of the complement. Write $`H\times K`$ for the categorical
product, in which a pair is adjacent if and only if its
projections to both factors are adjacent.

**Theorem.** For vertex-transitive $`H,K`$,
```math
                    T(H\times K)=\min\{T(H),T(K)\}.              \tag{1}
```
The formula also holds for any two graphs obtained from
vertex-transitive graphs by iterating categorical products,
disjoint unions, complete joins, lexicographic products,
disjunctive products and Mycielski constructions with arbitrary
layer counts. In the lexicographic case we can even substitute
different graphs of a common value for the outer vertices.

[Simonyi's Theorem 4 and Zeiss's Theorem 4](../references.md#categorical-products)
relate the analogous minimum law for Shannon OR-capacity to
the behavior of individual spectral points. Zeiss gives
counterexamples using interpolated points. Here we treat
a fixed field and give no conclusion about the minimum law
for OR-capacity on the class above. We establish (1) by a
local inequality whose optimal constant satisfies the minimum
law on **all** graphs. In a [companion construction](frame-obstruction.md)
we give a single graph with $`T>3`$ over every field whose
local constant is three. Even the supremum of $`T`$ over
vertex-transitive graphs mapping to it is only three.
The unrestricted minimum law for $`T`$ is left unresolved.

## A local constant

Let $`V`$ have dimension $`N>0`$. At each vertex $`i`$ of $`H`$
take subspaces $`A_i\subseteq V,\ B_i\subseteq V^*`$, subject to
```math
                        B_i A_j=0\quad(i\sim j).
```
Denote their dimensions by $`a_i,b_i`$, the rank of the
pairing at $`i`$ by $`e_i`$, and the sum of the dimensions of
its two kernels by $`L_i=a_i+b_i-2e_i`$.
Thus $`L_i+e_i\le N`$. In an ordinary representation for
$`T(H)`$, $`a_i=b_i=e_i=d>0`$ at every vertex, and one
minimizes $`N/d`$ by taking the infimum. Allow arbitrary
families of the above kind and put
```math
                 \tau(H)=\inf_{e_i>0\ \forall i}
                               \max_i\frac{N-L_i}{e_i}.         \tag{2}
```
This is homomorphism monotone by pulling back families, and
$`1\le \tau(H)\le T(H)`$.

**Dual form.** The largest real $`t`$ admitting a probability
vector $`p`$ with
```math
                     \sum_i p_i(L_i+t e_i)\le N               \tag{L}
```
for **all** families, including those with zero pairing ranks,
is $`\tau(H)`$. Indeed such an inequality implies $`t\le\tau(H)`$.
Conversely consider the closure of the vectors
$`((L_i+t e_i)/N)_i`$ for $`t=\tau(H)`$. The set is convex
by direct sums with repetitions, which give every rational
mixture. It cannot intersect the open orthant of vectors
strictly larger than one in every coordinate, since this
would hold already for an actual family with all $`e_i>0`$.
A separating functional is nonnegative, as the orthant
is unbounded upwards in every coordinate. Normalize its
coefficients to sum to one, proving (L).

Inequality (L) persists over finite-degree extensions of the
field. Replace each entry of column and row basis matrices
by the matrix of multiplication by that entry. Products are
preserved and each dimension and rank is multiplied by
the degree of the extension.

### Vertex-transitive graphs

Here (L) holds at $`t=T(H)`$ for uniform $`p`$. Take a direct
sum over all translates of a family by automorphisms. This
makes all the dimensions and ranks constant, multiplying
their averages and $`N`$ by the same factor. Write $`a,b,e,N`$
for the resulting constants. The claim is immediate for
$`e=0`$. Otherwise restrict to a generic subspace $`W`$
of codimension $`a-e`$. Each $`A_i\cap W`$ has dimension $`e`$
and pairs with $`B_i`$ in rank $`e`$, since it avoids the
$`(a-e)`$-dimensional kernel of the original pairing. The
rows in $`B_i`$ retain dimension $`b`$ on $`W`$ since
$`N-a+e\ge b`$.

In $`W`$ take a generic subspace $`D`$ of dimension $`b-e`$.
In $`W/D`$ retain the images of $`A_i\cap W`$ and the rows
of $`B_i|_W`$ vanishing on $`D`$. Their pairing is perfect
in dimension $`e`$. Indeed the subspace of $`B_i|_W`$
annihilating $`A_i\cap W`$ has dimension $`b-e`$, so its
restriction to $`D`$ is generically invertible. The rows
vanishing on $`D`$ form a complement to that kernel.
All edge zeros persist.

The generic choices here require only finitely many nonzero
minors simultaneously, each individually possible. Their product
is a nonzero polynomial in the entries of the chosen basis
matrices, so it can be made nonzero over the algebraic closure,
hence over a finite-degree extension. Restricting scalars as
above gives $`T(H)e\le N-a-b+2e`$, as required. In particular
$`\tau(H)=T(H)`$ for every vertex-transitive graph.

## The product law

In every graph take (L) at $`t=\tau(H)`$. For arbitrary
columns $`A_i`$, use the annihilator of the neighbor span
$`W_i=\sum_{j\sim i}A_j`$ for the rows. This gives
```math
    \mathbb E_p(\dim W_i-a_i)
             \ \ge\ (t-2)\mathbb E_p \dim(A_i\bmod W_i),        \tag{3}
```
where the last dimension is that of the image in $`V/W_i`$.

**Theorem.** $`\tau(H\times K)=\min\{\tau(H),\tau(K)\}`$.
Projections give the upper bound. Edgeless factors are
immediate. Otherwise the smaller value $`u`$ is at least two
by the vertex-transitive case applied to an edge. Take
probability vectors $`p,q`$ witnessing (L) on $`H,K`$
and any family on their product. Set
```math
   W_{ij}=\sum_{h\sim i} A_{hj},\qquad
   Z_{ij}=\sum_{k\sim j} B_{ik},\qquad
   c_{ij}=\dim(A_{ij}\bmod W_{ij}),\quad
   d_{ij}=\dim(B_{ij}\bmod Z_{ij}).
```
Product adjacency gives $`Z_{ij} W_{ij}=0`$. Consequently
$`\dim W_{ij}+\dim Z_{ij}\le N`$ and $`e_{ij}\le c_{ij}+d_{ij}`$.
For the latter, restrict the pairing to $`A_{ij}\cap W_{ij}`$
and $`B_{ij}\cap Z_{ij}`$, where it is zero. Restoring the
omitted columns and rows adds at most their total dimension
to its rank.

Apply (3) in $`H`$ at each fixed $`j`$ and in $`K`$ at each
fixed $`i`$, to columns and rows respectively. With expectations
under $`p\otimes q`$, this gives
```math
 \begin{aligned}
 N&\ge\mathbb E(\dim W_{ij}+\dim Z_{ij})\\
  &\ge\mathbb E(a_{ij}+b_{ij}+(u-2)(c_{ij}+d_{ij}))\\
  &\ge\mathbb E(L_{ij}+u e_{ij}).
 \end{aligned}
```
Thus the product probabilities witness (L) for $`u`$.

Whenever $`\tau=T`$ in both factors, projections and
$`\tau\le T`$ now give (1) and $`\tau=T`$ in the product.
The same reasoning proves (1) if both local constants are
at least the smaller $`T`$-value. To finish the main theorem
it remains to check the other closure properties.

## Joins and substitution

Suppose the graphs in question admit (L) at $`t=T`$, each with a fixed
probability vector. So do their disjoint unions, complete joins
and lexicographic products. In the last case the inner graph can
even depend on the outer vertex provided all inner values agree.
The same conclusion holds for the disjunctive product of two
graphs.

To see this, take any family on a collection of fibers. For
fiber $`i`$ let $`A_i,B_i`$ be the spans of all its columns and
rows, with dimensions $`a_i,b_i`$ and pairing rank $`r_i`$. If
the inner graph on this fiber has value $`s_i`$ and (L), then
```math
    \mathbb E_{j\mid i}(L_{ij}+s_i e_{ij})\le a_i+b_i-r_i,
          \qquad s_i \mathbb E_{j\mid i} e_{ij}\le r_i.          \tag{J}
```
Indeed quotient both spaces by the radicals of the pairing.
In the resulting perfect pairing of dimension $`r_i`$, every
pairing rank is unchanged and at most $`a_i+b_i-2r_i`$ total
dimensions are lost per vertex. Apply (L) and nonnegativity
of the new kernel dimensions. The zero-dimensional case of
(L) throughout these arguments is the identity $`0\le0`$.

In a complete join of two graphs, one has
$`r_2\le N-a_1-b_1+r_1`$ since $`A_2,B_2`$ lie in
$`B_1^\perp,A_1^\perp`$, whose pairing has this rank.
Consequently (J) for the first part gives
```math
  \mathbb E_{j\mid 1}(L_{1j}+(s_1+s_2)e_{1j})
       \le N-r_2+(s_2/s_1)r_1 .
```
Weight this and its counterpart in proportion to $`s_1,s_2`$.
This gives (L) for the join, whose upper bound follows from
direct sums. Disjoint unions use a part of maximum value, with
the upper bound given by placing representations in a common
ambient space after equalizing block sizes by repetition.

For lexicographic substitution take $`s_i=s`$ and let $`t`$
be the outer value. Now (J) gives
```math
     \mathbb E_{j\mid i}(L_{ij}+st e_{ij})
                   \le a_i+b_i+(t-2)r_i .
```
Average with the outer probabilities and apply (L) to the
fiber spans. This is valid also for disjunctive products, which
contain the corresponding lexicographic product on the same
vertices. In either case tensoring representations gives the
upper bound $`st`$, equalizing inner dimensions and padding to
their maximum if necessary.

## Every Mycielski layer count

Use the notation of the [layer result](mycielski-layers.md).
In particular $`M_r(H)`$ has $`r`$ copies indexed by $`0,\ldots,r-1`$
and an apex. Edges between nonapex vertices require adjacent
labels and levels which both equal zero or differ by one.
The apex sees exactly level $`r-1`$, and
$`D_r(t)=\sum_{j=0}^{r-1}(t-1)^j`$.

Suppose $`H`$ has (L) with $`p`$ at $`t=T(H)\ge2`$.
For each $`r\ge2`$ write
```math
 z_j=\frac{(t-1)^{r-1-j}}{D_r(t)}\quad(0\le j\lt r),
 \qquad q=z_{r-1},\qquad T=t+q .
```
Then $`M_r(H)`$ has (L) at its value $`T`$, with probability
$`t p_i z_j/T`$ at $`(i,j)`$ and $`q/T`$ at the apex. The
value is from [the layer result](mycielski-layers.md#fractional-haemers-reaches-the-bound).
The case $`r=1`$ is a complete join and edgeless inputs with
$`r\ge2`$ give bipartite graphs with an edge, where the
uniform distribution on an edge works.

Take families $`A_{ij},B_{ij}`$ and $`A_*,B_*`$ as in (L) for
the layered graph. Let bars denote averages over the nonapex
levels with probabilities $`p_i z_j`$. Set
$`F=\overline L+t\overline e`$. The desired inequality,
after multiplication by $`T`$, is equivalent to
```math
                T(N-F-q e_*)\ge q(L_*-\overline L).           \tag{M}
```
Write
```math
\begin{gathered}
 S=A_*\cap B_*^\perp,\qquad R=B_*\cap A_*^\perp,\\
 S_i=S\cap\bigcap_{j\lt r} A_{ij},\qquad
 R_i=R\cap\bigcap_{j\lt r} B_{ij},\\
 \Delta=L_*-\sum_i p_i(\dim S_i+\dim R_i).
\end{gathered}
```
We prove
```math
 N-F-q e_*\ge q\Delta,\qquad
 L_*-\overline L\le\frac{t}{t-1}\Delta .                       \tag{N}
```
Since $`T\ge t/(t-1)`$ and $`\Delta\ge0`$, this suffices.

Use the [auxiliary maps](mycielski-layers.md#auxiliary-dimensions)
of the layer proof for an auxiliary representation of $`H`$
of ratio $`\ell/m`$, which we may take arbitrarily close to
$`t`$. Here $`\ell/m\ge t\ge2`$. Denote the auxiliary dimensions
by $`n_j=(\ell-m)^{r-1-j}m^j,\ n=\sum_j n_j`$, so that
$`n_j/n\to z_j`$. Write $`C_{ij}\subset E,\ Q_{ij}\subset E^*`$
for the column and row spaces of the auxiliary maps, where
$`E=\bigoplus_j E_j`$ and $`\dim E_j=n_j`$. At label $`i`$ use
the sums
```math
       A'_i=\sum_j A_{ij}\otimes C_{ij},\qquad
       B'_i=\sum_j B_{ij}\otimes Q_{ij}.
```
These have cross zeros on edges of $`H`$ exactly as in the layer
proof. We choose the auxiliary isomorphisms so that:

* the pairing rank at $`i`$ is at least $`\sum_j n_j e_{ij}`$,
* each of $`C_{ij},Q_{ij}`$ projects isomorphically to its
  $`j`$-th summand and, when $`j>0`$, injectively to the
  $`(j-1)`$-st summand.

All are simultaneous open rank conditions over a suitable
finite-degree extension. For the first, specialize separately
at each $`i`$ to the maps supported on their own summands,
as in the layer proof. The others are individually possible
by $`n_{j-1}\ge n_j`$ and the free isomorphisms on the two
summands, acting contragrediently on the dual. Multiply
nonzero determinant numerators and the determinants of all
isomorphisms to realize them together. Both sums are direct
by the projections to the highest summands.

On the last summand, columns lie in $`B_*^\perp\otimes E_{r-1}`$
and rows in $`A_*^\perp\otimes E_{r-1}^*`$.
Use these restrictions there and the full spaces elsewhere.
Quotienting by the radicals $`S\otimes E_{r-1}`$ and
$`R\otimes E_{r-1}^*`$ leaves ambient dimension
$`nN-n_{r-1}(e_*+L_*)`$.
The column loss at $`i`$ is exactly $`n_{r-1}\dim S_i`$.
Indeed a vector supported at the last summand must be lifted
using its unique preimage in the last tensor summand of
$`A'_i`$, then its penultimate component canceled by the
unique lift at the preceding level, continuing down to zero.
The induced maps from each auxiliary space to the preceding
one are injective. Thus at every step the span of the first
tensor coefficients is unchanged and has to lie in $`A_{ij}`$.
Conversely these inclusions suffice to make all the lifts.
This gives precisely $`S_i\otimes E_{r-1}`$ as the intersection
with the column radical. The row loss is similarly
$`n_{r-1}\dim R_i`$.

Apply (L) for $`H`$ after this quotient. The ranks of the
pairings are unchanged and their coefficient $`t-2`$ is
nonnegative. Using the exact dimension losses, dividing by
$`n`$ and passing to the limit gives
```math
 F-q\sum_i p_i(\dim S_i+\dim R_i)
           \le N-q(e_*+L_*).
```
This is the first inequality in (N).

For the second, inside $`S`$ let $`W_i=\sum_{h\sim i} S_h`$
and set $`b_i'=\dim(S_i\bmod W_i)`$.
Using $`S_i`$ and the annihilator of $`W_i`$ in (L) gives
```math
 \sum_i p_i(\dim W_i-\dim S_i)\ge(t-2)\sum_i p_i b_i'.
```
Since $`\dim W_i+b_i'\le\dim S`$, it follows that
```math
 \sum_i p_i\dim(S_i\cap W_i)\ge
   \dim S-\frac{t}{t-1}\left(\dim S-\sum_i p_i\dim S_i\right).
```
Each $`B_{ij}`$ annihilates $`W_i`$, using an adjacent level
for $`S_h\subset A_{h,j\pm1}`$, and $`S_i\subset A_{ij}`$.
Thus the left side bounds the mean column kernel dimension
from below on every level. Repeat on the row side with $`R`$
and add. This proves (N) and (M).

This finishes the proof of the main theorem.
