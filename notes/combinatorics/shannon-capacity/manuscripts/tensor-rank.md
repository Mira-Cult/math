# Geometric rank when every tensor power restricts diagonally

Suppose a
tensor has nonzero diagonal and all its powers restrict to diagonal
tensors on independent sets of the corresponding graph powers.
We characterize this condition on the support and prove a lower
bound on geometric rank by fitting matrix rank. For $`C_7`$ the
optimal exponential base is $`7/2`$ in every field, even with
tensor order varying by block length. The Shannon capacity remains
open.

Let $`G`$ be a finite nonempty simple graph on $`V`$, let
$`x\sim y`$ mean equality or adjacency, and let $`T`$ be a
$`k`$-tensor on $`V`$ over a field $`\mathbb F`$, $`k\ge2`$.
Suppose $`T(i,\ldots,i)\ne0`$ for all $`i\in V`$. We consider
the condition
```math
 \text{for every }m\ge1\text{ and independent }I\subseteq
 V(G^{\boxtimes m}),\qquad T^{\otimes m}|_{I^k}
 \text{ is diagonal}.                                          \tag{1}
```
The entry at $`k`$ words is the product of the $`m`$ entries at
their symbols in each position. Thus (1) asks that every nonzero
entry on such $`I^k`$ has its $`k`$ words all equal.

Write $`H_K(G)`$ for the minimum rank of a matrix over $`K`$ on
$`V\times V`$ with nonzero diagonal and zeros whenever $`x\not\sim y`$.
Use $`K=\overline{\mathbb F}`$, the algebraic closure.
We show that (1) implies
```math
  H_K(G)\ \le\ \operatorname{GR}_K(T)
            \ \le\ \operatorname{pr}_{\mathbb F}(T)
            \ \le\ \operatorname{sr}_{\mathbb F}(T).            \tag{2}
```
Here $`\operatorname{GR}`$ is geometric rank. Partition rank
$`\operatorname{pr}`$ is the minimum number of summands, each a
product across some nontrivial bipartition of the legs. Slice rank
$`\operatorname{sr}`$ requires one part of each bipartition to be a
singleton. In particular (2) applies with no field-size restriction,
with the lower bound taken over the algebraic closure.

[Mergen, Theorems 1–3](../references.md#tensor-ranks) gives a
contraction argument and asymptotic minrank bounds for tensors supported on tuples lying in a clique.
Condition (1) allows broader supports. The all-powers requirement
matters for the possible relaxations discussed in that work, §VI.
For $`k\ge3`$ it cannot in general be replaced by testing $`m=1`$.

## Recognizing the support condition

Call a pair of distinct legs forced if their two labels satisfy
$`x\sim y`$ at every nonzero entry. At any stage with more than one
leg, find a forced pair, retain only entries with equal labels on
that pair and replace the pair by a single leg. Then (1) holds if
and only if this procedure reaches one leg. Any choice of forced
pair works. In fact it suffices to test (1) at $`m=\binom{k}{2}`$.

Indeed, for a nonzero entry of a tensor power on independent words
the two words in a forced pair must be equal, since they are
coordinatewise equal or adjacent. Replacing the two legs by their
common leg therefore preserves (1) in both directions. If the
procedure stops with $`a\ge2`$ legs and no forced pair, choose,
for each pair, a nonzero entry witnessing that its labels fail
$`x\sim y`$. Place the $`\binom a2`$ entries in successive positions
of the tensor power. The resulting $`a`$ words are distinct and
pairwise nonadjacent, and their tensor entry is nonzero. Pad with
any constant diagonal entry to reach $`\binom k2`$ positions, and
duplicate the merged legs to get a failure for the original tensor.

For example (1) holds if $`x_i\sim x_j`$ is required along the
edges of any fixed connected graph on the $`k`$ legs. The procedure
also works in cases where the initial forced pairs are disconnected.
On $`C_7`$ consider the indicator on four legs
$`a,b,c,d`$ requiring $`a\sim b,\ c\sim d`$, and imposing
$`(a=b\ \text{and}\ c=d)\Rightarrow a\sim c`$. The initial forced pairs
are just the two disjoint edges, yet the procedure succeeds.

**The threshold is sharp on $`C_7`$.** For each $`k\ge2`$ take a
tensor supported on all constant tuples and the following
$`\binom k2`$ witnesses, nonzero throughout this support. For each
pair $`a<b`$, put $`0,2`$ on legs $`a,b`$ respectively and
$`1`$ on all other legs. We may also allow translations or
reflections of any of these witnesses, as well as tuples having
all labels equal except for one label adjacent to that common value.

The only tuples with a nonconfusable pair are the witnesses
and their translates and reflections. In such a tuple only the
indicated pair is nonconfusable. Suppose a nonconstant entry in a
tensor power survives on independent words. Two distinct words
require a position witnessing their nonconfusability. At this
position the word on either endpoint leg differs from every other
word. Independence therefore requires a witness against each other
leg. Hence every leg occurs as an endpoint of a witnessing pair.
Its word therefore differs from every other word. All
$`\binom k2`$ pairs now require distinct witnessing positions.
Taking each original witness once shows equality.

## Geometric rank after merging two legs

Recall from [Kopparty, Moshkovitz and Zuiddam, §§1.5 and 3](../references.md#tensor-ranks)
that the geometric rank over $`K`$
is the codimension of the zero set
```math
 \{(x_2,\ldots,x_k): T(\,\cdot\,,x_2,\ldots,x_k)=0\},
```
where the entries of $`T`$ are extended multilinearly and the
$`x_i`$ range over $`K^V`$. Any leg may be left free. Geometric
rank cannot increase under coordinate restrictions. In fact one
may leave the leg being restricted free, in which case the
restriction discards some equations. We use the formula
```math
 \operatorname{GR}_K(T)
 =\min_t\bigl(t+\operatorname{codim}\{x:
       \operatorname{rank}M(x)=t\}\bigr),\quad
 M(x)_{ij}=T(e_i,e_j,x_3,\ldots,x_k),                          \tag{3}
```
where $`x=(x_3,\ldots,x_k)`$ and empty strata are omitted. This is
the higher-order form of their Theorem 3.1(ii). Over a rank-$`t`$
stratum the remaining equation $`M(x)x_2=0`$ has a kernel of
dimension $`|V|-t`$, parametrized on each chart with a fixed
invertible $`t`$-minor by choosing the remaining coordinates freely.
The same formula also gives independence of the free leg by
swapping the two matrix indices. The upper bounds in (2) follow
from their Theorem 5, scalar extension of partition decompositions,
and the definitions.

We prove the first bound in (2) by induction on $`k`$. For $`k=2`$
the matrix fits $`G`$ and geometric rank is ordinary rank. Otherwise
choose a forced pair as the first two legs. Split the strata of (3)
further by the subset
```math
             I=\{i:M(x)_{ii}\ne0\},\qquad J=V\setminus I .
```
The dimension of a finite union of locally closed sets is their
maximum dimension. Thus some nonempty refined stratum $`W`$ gives
$`\operatorname{GR}_K(T)=t+\operatorname{codim}W`$.
Choosing any $`x\in W`$, the submatrix $`M(x)[I,I]`$ fits $`G[I]`$
since the first two legs are forced. Its rank is at most $`t`$.

Now merge those two legs and restrict the common leg to $`J`$,
leaving the other legs unrestricted for the moment. The resulting
tensor has entries
```math
 U(j,i_3,\ldots,i_k)=T(j,j,i_3,\ldots,i_k),\quad j\in J .
```
Its zero set with the first leg free contains $`W`$, by the
definition of $`J`$. Consequently $`\operatorname{GR}_K(U)\le
\operatorname{codim}W`$. Restrict every remaining leg to $`J`$.
Geometric rank does not increase, and the new tensor satisfies (1)
for $`G[J]`$ by the merging rule and induced-subgraph restriction.
Induction gives a fitting matrix on $`J`$ of rank at most
$`\operatorname{codim}W`$. Combining the two fitting matrices by
block diagonal sum, omitting empty parts, proves (2).

## Consequences for arbitrary orders and fields

The same hypothesis holds for $`T^{\otimes m}`$ on
$`G^{\boxtimes m}`$, by grouping words into blocks. Hence even
the lower limit of its geometric ranks to the power $`1/m`$ is at
least the regularized matrix minrank
```math
 H_{\infty,\mathbb F}(G)=\lim_{m\to\infty}
                      H_{\mathbb F}(G^{\boxtimes m})^{1/m}.
```
This limit exists by tensoring fitting matrices and subadditivity
of log rank. It is unchanged by passing from $`\mathbb F`$ to $`K`$.
Indeed, fix $`m`$ and a rank-$`h`$ fitting matrix on that power
over $`K`$. Its entries lie in some finite extension of degree $`b`$.
Normalize the diagonal to one. All $`t`$th tensor powers use that
same extension, and applying an $`\mathbb F`$-linear functional
taking $`1`$ to $`1`$ entrywise gives fitting matrices over
$`\mathbb F`$ of rank at most $`b h^t`$, by
[Mergen's descent argument, Appendix Lemma 3](../references.md#tensor-ranks).
To see the rank bound, expand the left factor of a rank factorization
in a basis of the extension and apply the functional to the right
factor multiplied by each basis element. Taking $`mt`$-th roots and
letting $`t`$ tend to infinity gives $`H_{\infty,\mathbb F}(G)\le
h^{1/m}`$. Taking the infimum over $`m`$ gives one direction, and
scalar extension gives the reverse.

Conversely any fitting matrix $`L`$ over $`\mathbb F`$ lifts to the
tensor $`L_{i_1 i_2}\prod_{j=3}^k\mathbf1_{i_j=i_2}`$ satisfying
(1) and having slice rank at most $`\operatorname{rank}L`$ by a
rank factorization. Thus for **any** choice of orders $`k_n\ge2`$
the minima of all three ranks in (2) over tensors satisfying (1)
on $`G^{\boxtimes n}`$ have limiting $`n`$th roots
$`H_{\infty,\mathbb F}(G)`$. For $`G=C_7`$ this gives $`7/2`$
by [Mergen, Theorem 3](../references.md#tensor-ranks).
At lengths two and three, the minima over the larger class of
supports considered here are still exactly $`14`$ and $`49`$ for
each order and field. Indeed, in (2) the matrix minima over both
the field and its closure are those integers by the same theorem.

## A block-rank argument for cycles and related graphs

We give a direct proof of the rate in a more general setting. We
will use a decomposition for arbitrary matrices over arbitrary fields.

Let $`E\subseteq I\times J`$ be a finite bipartite relation.
A biclique will mean $`R\times C\subseteq E`$ with both $`R`$
and $`C`$ nonempty. Let $`T`$ be a matrix over an arbitrary
field, partitioned into row blocks $`i\in I`$ and column blocks
$`j\in J`$, with $`T_{ij}=0`$ when $`(i,j)\notin E`$.
Write $`r_i`$ for the rank of the entire row block $`i`$,
$`s_j`$ for the rank of the entire column block $`j`$, and
$`r=\operatorname{rank}T`$.

**Lemma.** There is a list of $`r`$ bicliques in which row $`i`$
occurs $`r_i`$ times and column $`j`$ occurs at least $`s_j`$
times. In particular, given nonnegative real weights $`a_i,b_j`$
such that
```math
                 \sum_{i\in R}a_i+\sum_{j\in C}b_j\le1
             \qquad(R\times C\text{ a biclique}),
```
we have
```math
               \sum_i a_i r_i+\sum_j b_j s_j\le r.             \tag{4}
```

**Proof.** By a rank factorization we can represent $`T`$ as a
pairing between row vectors in $`W^*`$ and column vectors in
$`W`$, each family spanning, with $`\dim W=r`$. Let $`U_i`$
and $`V_j`$ be the spans in their respective blocks. Their
dimensions are $`r_i`$ and $`s_j`$. Each $`U_i`$ annihilates
$`V_j`$ when $`(i,j)\notin E`$.

We induct on $`r`$, the case $`r=0`$ being immediate. Choose
$`0\ne v\in V_{j_0}`$ and replace each $`U_i`$ by
$`U'_i=U_i\cap v^\perp`$. Write
$`K=(\sum_i U'_i)^\perp\subseteq W`$ and $`h=\dim K`$.
Then $`v\in K`$, so $`h\ge1`$. Passing to $`W/K`$, we have
spanning families $`U'_i`$ in the dual and
$`V'_j=(V_j+K)/K`$ in the primal space, with every required
annihilation preserved. The induction hypothesis gives $`r-h`$
bicliques for these families. One can take matrices of their
pairings in any chosen bases.

Let $`I_0`$ be the indices where $`\dim U_i-\dim U'_i=1`$.
The restrictions $`U_i|_K`$ for $`i\in I_0`$ are lines
$`\ell_i\subset K^*`$, since every vector in $`U'_i`$
vanishes on $`K`$ and some vector in $`U_i`$ is nonzero on
$`v`$. All other $`U_i`$ restrict to zero. Thus the lines span
$`K^*`$. Choose a basis from these lines and let
$`0=F_0\subset F_1\subset\cdots\subset F_h=K^*`$ be the spans of
its initial segments. Assign $`i\in I_0`$ to $`R_t`$ if $`t`$
is the first index with $`\ell_i\subseteq F_t`$. Every $`R_t`$
is nonempty. Let $`C_t`$ be all common neighbors of $`R_t`$.
They include $`j_0`$, since evaluation on $`v`$ is nonzero for
each lost row. Append the $`h`$ bicliques $`R_t\times C_t`$.

The row losses are restored exactly. For every $`j`$, each
$`t`$ with $`j\notin C_t`$ admits a row $`i_t\in R_t`$ with
$`(i_t,j)\notin E`$. The corresponding lines $`\ell_{i_t}`$
are independent by their distinct first levels in the flag.
Each annihilates $`V_j\cap K`$, so
```math
       s_j-\dim V'_j=\dim(V_j\cap K)
          \le h-\#\{t:j\notin C_t\}=\#\{t:j\in C_t\}.
```
This proves the assertion on columns. Summing the weight bound
over the list proves (4).

### Product consequence

Suppose $`I=J`$, with every diagonal pair allowed. For a matrix
on $`I^n\times I^n`$ supported by $`E^{\times n}`$, with every
diagonal block of rank at least $`d`$, we obtain
```math
       \operatorname{rank}T\ge d\left(\sum_i(a_i+b_i)\right)^n .
```
Indeed, fix one fresh coordinate at a time on the row side or
the column side, using (4) to lower bound the rank before the
split by the weighted sum of ranks after it. A previously fixed
row or column leaves the required support on every fresh
coordinate unchanged. At every leaf of this expansion exactly
one side per coordinate has been prescribed. The restrictions
are therefore consistent with the diagonal pair of a unique word,
so the remaining submatrix has rank at least $`d`$. The weights
of the leaves sum to the displayed power. Coordinate-dependent
relations and weights work identically, giving a product. With
diagonal ranks $`d_w`$ varying by word the bound is instead
$`\sum_w d_w\prod_{t=1}^n(a_{w_t}+b_{w_t})`$.

For the looped cycle of length $`q\ge4`$, each biclique has at
most four vertices counted across the two sides. A single row
has three permitted columns and two distinct rows have at most
two common columns. The column version is symmetric. Thus
$`a_i=b_i=1/4`$ gives a lower bound
$`d(q/2)^n`$.

### Homomorphisms to the pentagon

Let $`G\to C_5`$ and $`A\subseteq V(G)^n`$. We claim that a
fitting matrix on the subgraph induced by $`A`$ has rank at least
```math
          \sum_{x\in A}\prod_{j=1}^n y_{j,x_j},                \tag{5}
```
where each $`0\le y_{j,i}\le1`$ and $`y_{j,i}+y_{j,i'}\le1`$
on every edge $`ii'`$ of $`G`$. For weights $`1/2`$, group the
rows and columns by the coordinatewise map to $`C_5^{\boxtimes n}`$.
Every fiber is independent, so each diagonal block is diagonal
of rank equal to the fiber size. The off-diagonal support satisfies
the strong-product requirement. The product consequence gives the
bound $`|A|/2^n`$.

The same [weight argument as for inertia](weighted-inertia.md#transfer-to-graphs-mapping-to-the-pentagon)
applies. For weights in $`\{0,1/2,1\}`$, restrict to words with all
factors positive, then fix the positions and values of letters of
weight one. This makes the matrix block diagonal across the resulting
classes. Rank is additive on these blocks and does not increase on
taking a submatrix. Apply the preceding bound to the remaining
positions of each class, using the nonzero diagonal for a singleton
with no positions left. For arbitrary weights round independently at
each position by the threshold rule there and take expectations.

On all words use [matching weights](schatten.md#transfer-to-graphs-mapping-to-the-pentagon)
summing to the fractional clique cover number $`\bar\chi_f(G)`$.
This gives a lower bound of $`\bar\chi_f(G)^n`$. A clique partition
gives a fitting matrix of rank equal to the number of parts by
putting ones on the square of each part and zeros elsewhere.
The [clique sampling argument](weighted-inertia.md#transfer-to-graphs-mapping-to-the-pentagon)
therefore gives an upper bound of
$`\lceil(1+n\log |V(G)|)\bar\chi_f(G)^n\rceil`$.

Consequently the matrix and tensor minima above all have base
$`\bar\chi_f(G)`$ when $`G\to C_5`$. The estimates are independent
of the field, even if it varies with $`n`$. The same proof on
[empirical types](schatten.md#restricting-to-an-empirical-type) gives
the corresponding base $`e^{F(P)}`$ along types tending to $`P`$.
Indeed, with $`d=|V(G)|`$, (5) and the type size lower bound give
$`e^{nF(P)}/(n+1)^d`$ on a type $`P`$ of denominator $`n`$. Its
fractional clique cover of weight at most $`e^{nF(P)}`$ gives an
upper bound $`\lceil(1+n\log d)e^{nF(P)}\rceil`$ in every field.

## A single test on a product of different tensors

Let $`T_1,\ldots,T_n`$ be tensors of the same order $`k\ge2`$,
each with nonzero diagonal, on graphs $`G_1,\ldots,G_n`$ over a
common field. Suppose $`T=T_1\otimes\cdots\otimes T_n`$ restricts
diagonally to every independent set of $`G_1\boxtimes\cdots\boxtimes G_n`$.
This assumption concerns just this product. There is a subset $`D`$
of at most $`\binom k2-1`$ positions such that
```math
 \operatorname{GR}_K(T)\ \ge\
   \alpha\left(\mathop{\boxtimes}_{j\in D}G_j\right)
     H_K\left(\mathop{\boxtimes}_{j\notin D} G_j\right),        \tag{6}
```
with the empty product interpreted as the one-vertex graph.

Start with all positions retained and the $`k`$ legs as singleton
blocks. At a stage with $`a>1`$ blocks, form a bipartite graph
between the $`\binom a2`$ pairs of blocks and the retained positions.
Join a pair to a position if that tensor has a nonzero entry
constant on each block with distinct nonadjacent labels on the
two chosen blocks. There cannot be a matching covering the pairs.
Otherwise choose such an entry at each matched position and fill
every other position with constant diagonal entries. This yields
$`a`$ distinct pairwise nonadjacent words forming a nonzero
off-diagonal tensor entry after duplicating the legs.

There is therefore a nonempty set $`E`$ of pairs with fewer than
$`|E|`$ neighboring positions. For completeness, in a largest
matching start an alternating search at an unmatched pair, going
from pairs to positions by unmatched edges and back by matched
edges. Every reached position is matched, since otherwise the
matching could be enlarged by reversing the path. The reached
pairs include their distinct matching partners and the initial
unmatched pair, and all their neighbors have been reached.

Discard these neighboring positions and merge the connected
components of $`E`$ on the $`a`$ blocks. Each edge of $`E`$
is now forced in every remaining position when the entries are
constant on the current blocks. Thus these mergers are valid in a
common order for the retained tensors. The potential $`\binom a2`$
decreases by at least $`|E|`$, as each of those pairs disappears.
Repeating to one block discards at most $`\binom k2-1`$ positions
in all.

Choose a maximum independent set $`A`$ in the product on the
discarded positions. Fixing one vertex in every retained position
on all legs, the hypothesis for $`T`$ shows that the product on
discarded positions restricts diagonally to $`A`$. The retained
positions contribute a nonzero scalar to this test.

Now restrict the discarded positions on each leg to $`A`$, keeping
all retained positions free. The new tensor has property (1) on
the disjoint union of $`|A|`$ copies of the retained graph product.
Indeed, in any power every nonzero entry uses the same sequence of
copy indices on all legs by the preceding diagonal restriction.
Within such a sequence, independent words remain independent after
dropping the copy indices, so the common mergers on the retained
positions give equality of the words. Fitting minrank is additive
on disjoint unions because the matrices are block diagonal.
Monotonicity and (2) now give (6).

For $`G_j=C_7`$ put $`d=\min\{n,\binom k2-1\}`$. Using an
independent set of size three in each discarded position gives
```math
  \operatorname{GR}_K(T)\ge
     3^{|D|}(7/2)^{n-|D|}\ge 3^d(7/2)^{n-d}.
```
In particular $`k=o(\sqrt n)`$ suffices for a lower exponential
rate of at least $`7/2`$ under a single product test.

For $`k\ge3`$ the sharpness example above also shows that
$`\binom k2-1`$ discarded positions may be necessary for the
retained product to satisfy (1). Use that same tensor at each
of $`\binom k2-1`$ positions. Every nonempty subproduct fails (1)
by taking sufficiently many copies. This is a statement about
the support, without a sharpness claim for the rank bound.
For the whole family the [concentration argument](centered-tensors.md)
bounds the exponential rate below by $`7/2`$ as $`k\to\infty`$.

For the original witnesses alone, together with the diagonal,
the rate of geometric rank is in fact seven. Restrict all legs to
words having a prescribed number of symbols 2, choosing a largest
class of size at least $`7^n/(n+1)`$. In a supported entry, a 2 on
the first leg forces a constant tuple at that position. Every other
leg must have the same set of positions carrying 2 by the count
condition. No nonconstant position is possible, since it would
require an additional 2. The restriction is thus diagonal, with
geometric rank equal to its size by (2) on an edgeless graph and
the trivial slice decomposition. The upper bound $`7^n`$ follows
from the same decomposition on the whole space.
