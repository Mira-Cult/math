# Spectral bounds for every number of Mycielski layers

We extend the [ordinary Mycielski comparison](mycielski.md)
to arbitrary layer counts. We prove Csonka's conjecture on the
fractional Haemers bound over every field. Our upper bound
applies to every spectral point, and its sharp cases have a
unique distribution across layers. Comparing these distributions explains how
points with equal input values can have very different rates
of growth.

Write
```math
       J_r(G)=\overline{M_r(\overline G)},\qquad
       D_r(t)=\sum_{j=0}^{r-1}(t-1)^j,\qquad
       B_r(t)=t+\frac1{D_r(t)}
```
for integers $`r\ge1`$ and real $`t\ge1`$. Levels $`0,\ldots,r-1`$
contain copies of the nonempty graph's vertex set. Level $`r`$
consists of the apex. Two nonapex vertices are separated
if and only if their original labels are separated in $`G`$
and their levels either both equal zero or differ by one.
The apex is separated from level $`r-1`$ only.
Thus $`J_2=J`$ in the ordinary comparison.

[Tardif's formula](../references.md#mycielski-construction)
for fractional chromatic numbers, in our complementary
convention, says that the fractional clique cover
$`\kappa`$ satisfies $`\kappa(J_r(G))=B_r(\kappa(G))`$.
[Csonka, Theorems 1 and 2](https://arxiv.org/pdf/2507.09811v2#page=5),
proves the corresponding upper bound for fractional Haemers
and equality on edgeless inputs. He also asks in §1 whether
the value after this operation is determined by the original
value for a general spectral point.

**Theorem.** For every spectral point $`f`$,
```math
                     f(J_r(G))\le B_r(f(G)).                     \tag{1}
```
For every field, the fractional Haemers bound has equality
in (1) for every nonempty graph and every number of layers.
The same holds for [projective rank of the complement](#projective-rank).
These equalities determine the weighted values on
[more general patterns](#from-a-path-to-weighted-bipartite-patterns)
of layers by linear programming.
There is a single spectral point $`h`$ such that for the
[binary graph X on 32 vertices](algebraic-values.md#the-binary-pair)
and the edgeless graph $`I_7`$,
```math
 \begin{aligned}
       h(X)=h(I_7)&=7,\\
       h(J_r(X))&\lt h(J_r(I_7))=B_r(7) \qquad (r\ge2),\\
       \lim_{r\to\infty}\big(h(J_r(X))-7\big)^{1/r}
             &=1/7,\quad
       \lim_{r\to\infty}\big(h(J_r(I_7))-7\big)^{1/r}=1/6 .
 \end{aligned}
\tag{2}
```
In fact the equalities on the input and the strict comparison
for every $`r\ge2`$ hold throughout an infinite-dimensional
family. The points in the construction are interpolations.

## Weights from the probabilistic refinement

We use [Vrana's results](../references.md#mycielski-construction)
on the probabilistic refinement $`F_f(Y,P)`$ in bits of a
spectral point $`f`$ on a graph $`Y`$. By his §5, Theorem 5.10
and the antiblocker entropy identity preceding Lemma 5.3, there
is a compact, convex, downward closed set $`A_f(Y)`$ of
nonnegative vectors on $`V(Y)`$ with
```math
             F_f(Y,P)=H(P)+\max_{v\in A_f(Y)}
                                  \sum_a P(a)\log_2 v_a .       \tag{3}
```
In Vrana's notation take $`A_f(Y)=C_f(Y)^*`$. Omit terms
of probability zero. Maximizing first over $`P`$ gives
```math
 \max_{v\in A_f(Y)} v\cdot w
         =\max_P 2^{F_f(Y,P)}\prod_a w_a^{P(a)}                 \tag{4}
```
for nonnegative weights $`w`$, with $`0^0=1`$. This is just
the entropy maximization formula for $`\sum_a v_aw_a`$.
In particular the maximum sum of entries is $`f(Y)`$.

The expression (4) restricts to the induced subgraph on
the support of $`w`$, since the value of $`F_f`$ there is
unchanged by deleting unused letters. On a complete join
it equals the maximum of the two expressions on the parts,
by the conditional formula for $`F_f`$ in Vrana's
Corollary 3.11 and Proposition 4.3. Indeed each side of a
join contributes its conditional value multiplied by its
probability in the logarithm. We do not require a
lexicographic product identity for $`f`$.

For a convex combination $`F_h=\sum_i \lambda_i F_{f_i}`$
the resulting $`h`$ is a spectral point by Vrana's Theorems
1.1 and 1.2. By (3),
```math
     h(Y)=\max_{v^i\in A_{f_i}(Y)}\sum_{a\in V(Y)}
                                   \prod_i (v^i_a)^{\lambda_i}.  \tag{5}
```
Here we use finitely many positive coefficients summing to one.
The identity follows by maximizing first over $`P`$ as in (4).

## Inequalities on the layers

For $`v\in A_f(J_r(G))`$ let $`x_j`$ be the sum of its entries
on level $`j`$. Write $`t=f(G)`$. For $`-1\le i\le r-1`$,
```math
       \frac1t\sum_{j=0}^i x_j+
                    \sum_{\substack{j=i+2,i+4,\ldots\\j\le r}}
                       x_j\le 1 .                                \tag{6}
```
Indeed the prefix through level $`i`$ has spectral value at most
$`t`$ by forgetting levels. Each indicated remaining level is
a clique, and the subgraph on the prefix and these cliques
is their complete join. Apply (4) with the indicated weights,
including zero elsewhere. For $`i=-1`$ the prefix is empty.

Assign multipliers $`1/D_r(t)`$ to inequality $`-1`$
and $`t(t-1)^i/D_r(t)`$ to inequalities $`i=0,\ldots,r-1`$.
Every $`x_j`$ has total coefficient one. Indeed this holds
for $`j=0,1`$, and the coefficient at $`j+2`$ equals the
one at $`j`$, since the two lost prefix contributions are
replaced by one clique contribution. The multipliers sum to
$`B_r(t)`$, proving (1).

For $`t>1`$ all multipliers are positive, so equality requires
every constraint tight. Subtracting constraints with indices
two apart gives $`x_j=(t-1)x_{j+1}`$ for $`0\le j\le r-2`$.
The last two constraints give $`x_{r-1}=t x_r`$ and
$`\sum_{j<r}x_j=t`$. Thus the unique possible optimal sums are
```math
         x_j=\frac{t(t-1)^{r-1-j}}{D_r(t)}
               \quad (j\lt r),\qquad x_r=\frac1{D_r(t)} .            \tag{7}
```
At $`t=1`$ the last two constraints and equality in the objective
force $`x_{r-1}=x_r=1`$ and all earlier sums zero, also as in
(7) using $`0^0=1`$. Every distribution maximizing (3) in the
equality case has layer probabilities $`x_j/B_r(t)`$, by
equality in entropy maximization.
If $`G`$ is vertex-transitive and the bound is attained,
there is a vector in the corner with these sums which is
constant within each level. Average an optimizer over the
automorphisms acting simultaneously at every level. These
preserve the corner by (3) and uniqueness of the entropy
representation, or by Theorem 5.10.

**Interpolation.** Take $`t_k=f_k(G)`$, $`d=\prod_k t_k^{\lambda_k}`$
for an interpolation (5). For corresponding sums $`x^k_j`$
put $`x_j=\prod_k(x^k_j)^{\lambda_k}`$. Hölder inside each level
bounds the objective in (5) by $`\sum_j x_j`$. Applying Hölder
to each row of (6) shows that $`x`$ satisfies (6) at $`t=d`$.
For $`r\ge2`$, if at least two $`t_k`$ differ, then
```math
                          h(J_r(G))\lt B_r(d).                      \tag{8}
```
Indeed $`d>1`$. Equality would force every row of (6) tight for
$`x`$, and thus also for every $`x^k`$. The last row would have
equality in Hölder, so the normalized prefixes
$`(x_j^k/t_k)_{j<r}`$ would agree. This is impossible since
the ratio of the last two entries, penultimate divided by last,
equals $`t_k-1`$ by the tight constraint equations. Those
equations imply (7) also for a component with $`t_k=1`$,
using $`0^0=1`$.

In contrast, when all $`t_k=t>1`$, $`G`$ is vertex-transitive
and each point attains (1), then the simultaneous vectors
from (7), uniform on each level, give $`h(J_r(G))=B_r(t)`$.
In either case $`h(G)=d`$ on vertex-transitive inputs by the
common uniform maximizing distribution in the refinement.

## Fractional Haemers reaches the bound

Let $`H_{\mathbb F}`$ be the fractional Haemers bound over
a field $`\mathbb F`$. It is the infimum of $`R/d`$ over
block fitting representations. A representation consists
of a space $`V`$ of dimension $`R`$ and maps
```math
         U_i:\mathbb F^d\to V,\qquad P_i:V\to\mathbb F^d
```
with $`P_i U_i=I_d`$ and $`P_i U_k=0`$ for separated $`i,k`$.
These give a block fitting matrix of rank at most $`R`$, and
conversely one can factor any such matrix through its rank.
This is the parameter used on the complementary graph in
[Csonka, Definition 2](https://arxiv.org/pdf/2507.09811v2#page=4).
His subspaces can be taken as the images of the $`U_i`$.
Conversely, disjointness of each subspace from the sum of its
separated neighbors allows one to choose the $`P_i`$.

This is a spectral point. Strong-product multiplicativity is
[Bukh and Cox, Theorem 3](../references.md#ordered-matrices).
For disjoint unions the matrix is block diagonal and one
can equalize block sizes by repeating representations, giving
additivity. A separation-preserving map allows the blocks to be
pulled back, giving monotonicity. A representation over a
finite-degree field extension gives the same dimension ratio
over the original field by restriction of scalars.

**Theorem.** For every field, nonempty finite graph $`G`$
and integer $`r\ge1`$,
```math
              H_{\mathbb F}(J_r(G))=B_r(H_{\mathbb F}(G)).       \tag{9}
```
This proves the conjectured formula in
[Csonka, §1, p. 6](https://arxiv.org/pdf/2507.09811v2#page=6).

Only the lower bound is needed by (1), or by Csonka's Theorem 1.
For $`r=1`$ the graph is a disjoint union with a single vertex.
If $`G`$ is complete and $`r\ge2`$, a last-level vertex and
the apex give a code of size two, matching $`B_r(1)`$.
Assume henceforth $`r\ge2`$ and $`G`$ noncomplete.

Fix a representation of $`J_r(G)`$ in $`V`$ of dimension $`R`$
with block size $`d`$. Write $`U_{i,j},P_{i,j}`$ for its maps at
label $`i`$ and level $`j<r`$, and $`P_*`$ for the row map at
the apex. Take any representation of $`G`$ with maps $`A_i,B_i`$
through a space $`L`$ of dimension $`\ell`$, with block size $`m`$,
so $`B_i A_i=I_m`$. We will construct a representation of $`G`$
of ratio at most
```math
                      \frac{R}{d}-\frac1{D_r(\ell/m)} .         \tag{10}
```
Letting $`\ell/m`$ tend to $`H_{\mathbb F}(G)`$ and taking the
infimum over $`R/d`$ proves (9).

### Auxiliary dimensions

Set
```math
       p_j=(\ell-m)^{r-1-j}m^j,\quad
       E=\bigoplus_{j=0}^{r-1} E_j,\quad
       \dim E_j=p_j,\qquad
       n=\dim E=m^{r-1}D_r(\ell/m).
```
For every label $`i`$ define an auxiliary column map $`C_{i,j}`$
of width $`p_j`$ into $`E`$ and a row map $`Q_{i,j}`$ of height
$`p_j`$ out of $`E`$. At level zero use the inclusion and projection
for $`E_0`$. At level $`j\ge1`$ both maps are supported on
$`E_{j-1}\oplus E_j`$. The dimension identity
```math
                    p_{j-1}+p_j=\ell p_j/m
```
allows us to choose an isomorphism
$`g_j:L\otimes\mathbb F^{p_j/m}\to E_{j-1}\oplus E_j`$.
On this sum take
```math
              C_{i,j}=g_j(A_i\otimes I_{p_j/m}),\qquad
              Q_{i,j}=(B_i\otimes I_{p_j/m})g_j^{-1}.
```
The same $`g_j`$ is used at all labels. Its entries will be
chosen below. In particular $`Q_{i,j}C_{i,j}=I_{p_j}`$.

At each label $`i`$, concatenate the column maps
$`U_{i,j}\otimes C_{i,j}`$ over $`0\le j<r`$, and stack the
row maps $`P_{i,j}\otimes Q_{i,j}`$ in the same order.
The resulting block size is $`dn`$ in the ambient space
$`V\otimes E`$. For separated labels $`i,k`$, the row at $`i`$
kills the column at $`k`$ for every pair of levels $`j,h`$.

* If $`j=h=0`$ or $`|j-h|=1`$, use $`P_{i,j}U_{k,h}=0`$
  from the representation of $`J_r(G)`$.
* If $`j=h\ge1`$, use the auxiliary zero $`B_i A_k=0`$.
* If $`|j-h|\ge2`$, the auxiliary maps have disjoint supports.

### Simultaneous diagonal blocks and the apex

It suffices that the row-column product at each single label
be invertible, since left multiplication by its inverse then
normalizes that diagonal block and preserves the required zeros.
For a fixed $`i`$, choose each $`g_j`$ to send the image of
$`A_i\otimes I_{p_j/m}`$ onto $`E_j`$ and the kernel of
$`B_i\otimes I_{p_j/m}`$ onto $`E_{j-1}`$. This is possible
since these two spaces are complementary. At that choice
$`C_{i,j}`$ and $`Q_{i,j}`$ are both supported on $`E_j`$.
Hence the full diagonal block at $`i`$ is the identity.

Each diagonal determinant is thus a nonzero rational function
of the entries of the $`g_j`$. The product of their numerators
and all $`\det g_j`$ is a nonzero polynomial, so over the
algebraic closure it has a nonvanishing evaluation. The
finitely many entries lie in a finite-degree extension of the
original field. This gives simultaneous invertibility, with
restriction of scalars available as above.

Finally, only columns from level $`r-1`$ meet the summand
$`V\otimes E_{r-1}`$. There they land in
$`\ker P_*\otimes E_{r-1}`$, since the apex is separated from
the entire last level. Thus the column span has dimension at
most $`Rn-dp_{r-1}`$, as $`P_*`$ has rank $`d`$. Restricting
the rows to this span gives a representation of ratio at most
```math
              \frac{Rn-dp_{r-1}}{dn}
                 =\frac{R}{d}-\frac1{D_r(\ell/m)},
```
which is (10).

## Common inputs for every layer count

Write $`H_p=H_{\mathbb F_p}`$ for prime $`p`$.

Take $`f_1=H_2`$, $`f_2=\kappa`$, and $`h`$ obtained with
coefficients $`\lambda,1-\lambda`$ where
$`6^\lambda8^{1-\lambda}=7`$. The [binary graph calculation](algebraic-values.md#the-binary-pair)
gives $`H_2(X)=6`$ by the binary fitting matrix and a code
of size six. Also $`\kappa(X)=8`$ by vertex transitivity
and clique number four. Thus $`h(X)=7`$, and (8) applies.
At input $`I_7`$, both points have value seven and both
attain (1) by [Csonka, Theorem 2](https://arxiv.org/pdf/2507.09811v2#page=5)
and $`H_2\le\kappa`$. Hence $`h(J_r(I_7))=B_r(7)`$ as claimed.

We will also use that both points attain (1) on $`X`$.
For $`H_2`$ this follows by the copy of $`I_6`$ and
Csonka's theorem. For $`\kappa`$ this is Tardif's formula.
Here is a direct verification of the latter for any
vertex-transitive $`G`$ with $`t=\kappa(G)>1`$.
Write $`n=|V(G)|`$, $`b=\omega(G)`$, $`t=n/b`$, $`u=t-1`$.
Give every vertex in level $`j<r`$ weight
$`u^{r-1-j}/(bD_r(t))`$ and the apex weight $`1/D_r(t)`$.
Their total is $`B_r(t)`$.

Consider a clique with letter sets $`S_j`$ in its nonapex
levels and put $`y_j=|S_j|/b`$, $`a_j=\omega(G[S_j])/b`$.
Then $`y_0=a_0`$. For $`1\le j<r`$,
```math
                      y_j-a_j\le u(1-a_{j-1}) .                  \tag{11}
```
To see this take a maximum clique $`C`$ of $`G[S_{j-1}]`$
and put $`U=S_j\setminus C`$.
A maximum clique of $`G[U]`$ has size $`b'\ge |U|/t`$ by
averaging translates of a maximum clique of $`G`$.
It joins to $`C`$, since all pairs in consecutive levels
of the original clique must be confusable. Thus
$`b'\le b(1-a_{j-1})`$, and $`ba_j\ge |S_j\cap C|+b'`$.
Consequently $`b(y_j-a_j)\le |U|-b'\le (t-1)b'`$,
which proves (11). Multiply (11) by $`u^{r-1-j}`$ and sum.
The resulting telescoping bound is
```math
       \sum_{j\lt r} y_j u^{r-1-j}\le D_r(t)-1+a_{r-1}.
```
If the apex belongs to the clique, $`a_{r-1}=0`$. Thus the
total weight on any clique is at most one. This is a feasible
dual solution for the fractional clique cover, as required.

## Different exponential rates of growth

We prove the explicit estimates, for $`r\ge2`$,
```math
       \frac1{D_r(8)}
       \le h(J_r(X))-7 \le \frac3{D_r(8)}.                       \tag{12}
```
They imply both limits in (2), since $`h(J_r(I_7))-7=1/D_r(7)`$.

### Lower estimate

Set $`z_j=7^{r-1-j}/D_r(8)`$ for $`j<r`$.
For $`\kappa`$ use the vector (7) on $`J_r(X)`$, with sums
$`8z_j`$ on nonapex levels and $`z_{r-1}`$ on the apex.
For $`H_2`$ we can use $`6z_j`$ and the **same** apex mass.
Each vector is uniform on each level, so (5) gives the lower
estimate.

To justify the choice for $`H_2`$, take (7) at all lengths
$`1\le k\le r`$, with $`t=6`$. For $`k<r`$ delete the apex
and pad by zeros outside the first $`k`$ levels. These vectors
belong to $`A_{H_2}(J_r(X))`$. Indeed induced subgraphs have
the corresponding restrictions of the corner by (4) and
separation of compact convex downward closed sets by
nonnegative functionals. Downward closure allows zero padding.
For $`k=r`$ keep the apex. On the first $`r`$ levels the sums
of these vectors, divided by six, are the probability vectors
proportional to $`5^{-j}\mathbf1_{\{j<k\}}`$.

Now $`5^j z_j`$ is nonincreasing in $`j`$.
Writing it as the sum of its successive drops times the
corresponding prefix indicators expresses $`z`$ as a
nonnegative combination of the preceding probability vectors.
The coefficients sum to one. Only length $`r`$ contributes at
$`j=r-1`$, and for that vector the apex mass equals the sum on
that last nonapex level divided by six. Thus the resulting
convex combination also has the required apex mass.

### Upper estimate

Write $`b=1-\lambda`$. For any two feasible vectors in (5)
denote their sums on nonapex level $`j`$ by $`6v_j,8w_j`$
respectively and on the apex by $`a,c`$. Put
$`s=1-\sum_{j<r}v_j`$, $`q=1-\sum_{j<r}w_j`$.
The last two rows of (6) give $`s,q\ge0`$ and
```math
                     a\le s+v_{r-1},\qquad c\le q+w_{r-1}.
```
Hölder within levels bounds the objective by
$`7\sum_{j<r}v_j^\lambda w_j^b + a^\lambda c^b`$.
Use the arithmetic mean bound with weights $`\lambda,b`$
on the apex and on all terms except $`j=r-1`$. On that
last nonapex level write $`v=v_{r-1}, w=w_{r-1}`$ and use
```math
  7v^\lambda w^b
       \le 6\lambda v+7b(7/6)^{\lambda/b}w
       \le 6\lambda v+(49/6)b w ,
```
since $`\lambda<1/2`$ by $`\sqrt{48}<7`$. Altogether the
objective minus seven is at most
```math
                    -6\lambda s-6bq+(13/6)b w .                \tag{13}
```

To bound $`w`$, denote by $`e_i\ge0`$ the slack in (6)
for the second vector, at $`t=8`$. In particular $`e_{r-1}=q`$
and $`e_{r-2}=q+w-c\le q+w`$.
Subtracting pairs of rows gives
```math
     w_j=7w_{j+1}+e_{j-1}-e_{j+1}\qquad(0\le j\le r-2).
```
Write $`D_j=D_j(8)`$, with $`D_0=0`$. Iterating and summing gives
```math
 \begin{aligned}
     1-q&=D_r w+\sum_{j=0}^{r-2}D_{j+1}(e_{j-1}-e_{j+1})\\
         &\ge D_r w-D_{r-1}q-D_{r-2}(q+w).
 \end{aligned}
```
All earlier slacks have nonnegative coefficients in the sum.
Since $`D_{r-1}/D_r\le 1/7`$ and $`D_{r-2}/D_r\le 1/49`$,
we get $`w\le 49/(48D_r)+q/6`$.
Substitution in (13) gives the upper estimate in (12).

## Independent interpolation parameters

For each prime $`p>2`$ let $`H_p=H_{\mathbb F_p}`$ and
```math
            c_p=\frac{\log(8/H_p(X))}{\log(8/6)}\in[0,1].
```
For any finitely supported nonnegative sequence $`\eta_p`$
with $`\sum_p\eta_p<\min(\lambda,1-\lambda)`$, interpolate
the refinements of $`H_2,\kappa,(H_p)_{p>2}`$ with coefficients
```math
       \lambda-\sum_p c_p\eta_p,\qquad
       1-\lambda-\sum_p(1-c_p)\eta_p,\qquad
       (\eta_p)_{p>2}.
```
Call the resulting point $`h_\eta`$. On $`X`$ this preserves
the geometric mean seven and the strict comparison (8).
On $`I_7`$ every component attains (1), so $`h_\eta(J_r(I_7))`$
remains $`B_r(7)`$ for all $`r`$. Each $`h_\eta`$ is nonminimal,
as one can replace its positive weight on $`\kappa`$ by extra
weight on $`H_2`$. This decreases the value on $`X`$, and
$`H_2\le\kappa`$ on every graph implies the same order of their
refinements by the definition via restricted powers.

Here is a direct way to read off all the parameters of a point.
Let $`Y_{p,n}`$ have as vertices the $`(2p-1)`$-subsets of
$`\{1,\ldots,n\}`$. Join two different vertices when their
intersection has size $`p-1`$. These graphs are vertex-transitive.
For fixed $`p`$ we have
```math
 \lim_{n\to\infty}\frac{\log h_\eta(Y_{p,n})}{\log n}
                         =(2-\eta_p)(p-1).                      \tag{14}
```

Indeed $`H_p(Y_{p,n})`$ grows as $`n^{p-1}`$ up to constants.
All sets containing a fixed $`p`$-set form a code giving the
lower bound. For the upper bound take the matrix with entry
$`1-(s-(p-1))^{p-1}`$ over $`\mathbb F_p`$, where $`s`$ is
intersection size. This fits the graph by Fermat's theorem.
Its rank is at most $`\sum_{i=0}^{p-1}\binom ni`$, by expanding
the polynomial in one incidence vector and reducing positive
powers of binary variables to the first power.

For every prime $`q\ne p`$, $`H_q(Y_{p,n})`$ grows instead as
$`n^{2p-2}`$ up to constants, as does $`\kappa(Y_{p,n})`$.
In fact the complementary graph has a fitting matrix
$`(s-(p-1))/p`$ over $`\mathbb F_q`$, of rank at most $`n+1`$.
The diagonal code in the product with the complement gives
the claimed lower bound on $`H_q`$. For the matching upper
bound on $`\kappa`$, fix a core of $`p-1`$ points and add
pairwise disjoint sets of $`p`$ further points. This clique
has size $`\lfloor(n-p+1)/p\rfloor`$, so average its translates.
Taking the geometric mean on these vertex-transitive graphs
proves (14). Thus the family is injectively parametrized,
with simplices of arbitrarily large dimension.

## Projective rank

Put $`P(G)=\xi_f(\overline G)`$, the
[projective rank of the complement](../references.md#mycielski-construction).
In a block representation over the complex numbers require
the columns to be isometries and the rows their adjoints. Thus
separated labels have orthogonal column spaces. The infimum
of the same ratios $`R/d`$ is $`P(G)`$. This is a spectral
point by Li and Zuiddam, Theorem 22, so (1) applies. Equivalently
one may work over the reals, by complexification and by viewing
complex subspaces as real subspaces of twice the dimension.

**Corollary.** For every nonempty $`G`$ and $`r\ge1`$,
```math
                       P(J_r(G))=B_r(P(G)).                      \tag{15}
```

Repeat the lower-bound proof of (9), taking both representations
projective. We can make the simultaneous choices of $`g_j`$
unitary. In fact take the nonzero polynomial there and a complex
tuple of invertible matrices at which it is nonzero. In singular
value decompositions of these matrices, keep both unitary factors
fixed and let the diagonal values vary independently. The resulting
polynomial is nonzero, so it cannot vanish on the product of unit
circles, by successive use of the univariate root bound. Unit
phases give the desired unitary choices.

Now the stacked rows are adjoints of the concatenated columns.
Invertibility of the diagonal blocks means full column rank.
Orthonormalize within each block. Orthogonality for separated
pairs and the bound on the total column span persist, proving
(15).

## From a path to weighted bipartite patterns

We now give a general consequence of equality in (1). Let
$`N_f(Y,w)`$ be the value in (4). It is homogeneous, monotone
and subadditive in the weights by its support function formula.
A separation-preserving map from $`Y`$ to another graph that
does not decrease the weight of any vertex cannot decrease
this value, by the refinement inequality (P4) of Vrana's
Theorem 1.1.

For $`\kappa`$, fractional Haemers and $`P`$ this is the usual
weighted parameter. Indeed each is multiplicative on
lexicographic products, so (4) is the
[weighted extension by independent blowups](minimal-spectrum.md#spectral-norms-and-vertex-weights).
For the two matrix parameters, the upper bound on a lexicographic
product follows from the strong product by monotonicity.
Conversely in a block fitting matrix on $`G\circ H`$ with block
size $`d`$, restrict to each fiber. Its rank is at least
$`d H_{\mathbb F}(H)`$. Keep nonsingular minors of a common size
at least this number in the diagonal fibers. The resulting matrix
has zero blocks on separated pairs in $`G`$, and normalizing
the minors gives the reverse bound. For the projective parameter
take the span of each fiber, of dimension at least $`dP(H)`$,
and use orthogonality between fibers at separated pairs.
The fractional clique cover argument is in the
[ordinary comparison](mycielski.md).

For integer weights the matrix definitions with independent
blowups allow a block of size $`dw_i`$ at vertex $`i`$, with
ratio still measured per $`d`$. This follows by grouping the
copies and conversely by splitting that block. Homogeneity and
continuity give the same interpretation with blocks of size at
least $`dw_i`$ for real weights, taking the infimum over positive
integers $`d`$. In fact one can approximate the weights from
above by rationals and repeat representations to clear denominators.

### The pattern

Suppose $`G`$ has a separated pair, so $`T=f(G)\ge2`$.
Take any nonempty finite simple graph of layers, partitioned into
$`S,U,A`$. After deleting the edges within $`S`$, it must be
bipartite. Construct a graph $`Y`$ by prescribing the following
separations.

* The ordinary layers $`S\cup U`$ have one vertex per label of
  $`G`$. Within a layer in $`S`$ retain the separations of $`G`$.
  Within one in $`U`$ there are none.
* Between adjacent ordinary layers, retain exactly the separations
  of the underlying labels.
* Each layer in $`A`$ consists of an apex. Across any edge
  incident with an apex, every pair is separated.
* There are no further separations.

For example $`J_r(G)`$ uses a path with $`S=\{0\}`$,
$`U=\{1,\ldots,r-1\}`$, $`A=\{r\}`$.
Give each vertex in layer $`i`$ weight $`w_i\ge0`$.

**Theorem.** Suppose $`f(J_r(G))=B_r(T)`$ at every $`r\ge1`$.
Then $`N_f(Y,w)\le1`$ if and only if

* $`w_i\le1`$ on all layers and $`w_i+w_j\le1`$ on all edges,
* there are numbers $`0\le p_i\le w_i`$, zero on $`S`$
  and equal to $`w_i`$ on $`A`$, with
  ```math
       T w_i\le 1+(T-1)p_i-\max_{j\sim i}p_j
                                  \quad(i\in S\cup U).           \tag{16}
  ```

The empty maximum is zero. Expanding each maximum gives linear
inequalities, so scaling gives a linear program for the weighted
bound. For example at $`r=2`$ with weights $`b,s,a`$ on base,
shadows and apex, eliminating the one free variable gives
```math
        N_f(J_2(G),w)=
              \max\{T b,\ s+a,\ (T-1)b+s+a/T\}.
```
The theorem applies to every fractional Haemers bound, to $`P`$
and to the fractional clique cover by Tardif's theorem.
The sufficiency direction works for every spectral point
without the equality hypothesis.

### Proof by walks

Necessity of the individual and edge bounds follows from
single vertices and separated pairs. Let $`u=T-1`$. For any
walk $`i_0,\ldots,i_k`$ starting in $`S`$ and continuing in
$`U`$, take an optional apex $`a`$ adjacent to $`i_k`$, putting
$`w_a=0`$ if omitted. Then
```math
            \sum_{j=0}^k u^{k-j}(T w_{i_j}-1)+w_a\le0.          \tag{17}
```
Indeed give $`J_{k+1}(G)`$ these weights in order. Mapping
the levels to the vertices of the walk preserves separation,
even when a layer occurs repeatedly. An omitted apex of weight
zero may be deleted. Thus the weighted value is at most one.
But equality in (1) for this unweighted path gives a feasible
corner vector with the sums (7). Its weighted sum is at most
one by (4), which is exactly (17).

Fix $`p=0`$ on $`S`$ and $`p=w`$ on $`A`$. Starting at zero
on $`U`$, iterate there
```math
       p_i\gets\max\{0,(T w_i-1+\max_{j\sim i}p_j)/u\}.
```
The iterates increase and stay at most $`w_i`$, since the
pair bounds give $`p_j\le 1-w_i`$ for all neighbors.
The limit satisfies (16) on $`U`$. If (16) fails anywhere on
$`S`$, it fails after finitely many steps. Starting at that
vertex, unwind the successive maxima through positive values
on $`U`$ from the preceding step. Stop at a zero, an empty
maximum or an apex. Multiplying the strict inequality by
$`u^k`$ gives a contradiction to (17).

For sufficiency, bipartition the graph after deleting edges
within $`S`$. Take $`s`$ uniform on $`[0,1]`$. Select each layer
of $`U\cup A`$ on the left if $`s<p_i`$, and on the right if
$`s>1-p_i`$. The selected layers form an independent set by
the pair bounds. On these layers give every vertex weight one.
On all unselected ordinary layers with no selected neighbor
give weight $`1/T`$, and give all other vertices weight zero.

Each such vector has value at most one in (4). Indeed the
selected layers give cliques joined completely to each other
and to the remaining positive layers in the confusability graph.
On the remaining layers, forgetting the level preserves
separation into $`G`$. Use monotonicity and the join identity.
At any ordinary layer $`i`$ all neighbors eligible for selection
are on one side of the bipartition. Hence the probability of a
selected neighbor is exactly $`\max_{j\sim i}p_j`$. The expected
weight at $`i`$ is therefore
```math
           p_i+(1-p_i-\max_{j\sim i}p_j)/T\ge w_i.
```
At an apex it is $`w_i`$. Convexity and monotonicity give
$`N_f(Y,w)\le1`$, as required.
