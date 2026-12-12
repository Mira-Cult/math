# Exact asymptotic inertia on strong powers of the seven-cycle

Even allowing
arbitrary Hermitian edge weights and blocks of unbounded size,
the best inertia bound on the strong powers of $`C_7`$ has exponential
base $`7/2`$. This exceeds the [Lovász value](../references.md#schatten-bounds).
We prove the corresponding equality with the fractional clique cover
number for every graph admitting a homomorphism to $`C_5`$, including
on the exponential scale for empirical types. The Shannon capacity
of $`C_7`$ remains open.

For a finite nonempty simple graph $`G`$, assign a complex space of
dimension $`k\ge1`$ to each vertex. A Hermitian matrix $`F`$ on their
direct sum is admissible if its diagonal blocks vanish and
$`F_{vw}=0`$ at distinct nonadjacent $`v,w`$. Write $`n_{\ge0}(F)`$
and $`n_{\le0}(F)`$ for the closed spectral counts with multiplicity.
Define
```math
 I_k(G)=\min_F \frac{n_{\ge0}(F)}k,\qquad
 I_*(G)=\inf_{k\ge1} I_k(G).
```
Negation gives the same minima for nonpositive counts. The space
corresponding to an independent set is totally isotropic, so it
intersects each strictly signed spectral space trivially. Hence
$`\alpha(G)\le I_*(G)\le I_1(G)`$.

If $`G\to C_5`$ by an edge-preserving vertex map, we obtain
```math
 \lim_{n\to\infty}I_*(G^{\boxtimes n})^{1/n}
  =\lim_{n\to\infty}I_1(G^{\boxtimes n})^{1/n}
  =\bar\chi_f(G).                                               \tag{1}
```
Here $`\bar\chi_f`$ is the minimum total weight of a fractional
clique cover. An odd cycle of length $`q\ge5`$ maps to $`C_5`$
by a closed walk around the pentagon followed by $`(q-5)/2`$
backtracks. Its fractional clique cover number is $`q/2`$ by giving
each edge weight $`1/2`$ and using the clique size bound.
[Imposing symmetry under all coordinate permutations](inertia.md)
on scalar matrices gives the larger base $`q/2^{(q-1)/q}`$.

We obtain a finite bound with a constant factor independent of
the exponent. For $`q\ge4`$, $`n\ge1`$, allow unequal dimensions
$`k_w\ge0`$ on words $`w\in(\mathbb Z/q)^n`$, with
$`M=\sum_w k_w>0`$. For every admissible matrix on
$`C_q^{\boxtimes n}`$,
```math
       \min\{n_{\ge0}(F),n_{\le0}(F)\}\ \ge\ \frac{M}{4\cdot2^n}.
                                                                    \tag{2}
```
The proof uses a multiplicative trace inequality and a block version
of [diagonal scaling](../references.md#inertia-bounds).

## A multiplicative parameter

For a finite nonempty simple graph $`G`$, take two families $`A_i,B_i`$
of positive semidefinite matrices of any common finite size, indexed
by $`V(G)`$. Assume
```math
           A_i B_j=0\quad\text{for distinct nonadjacent }i,j .
```
Write $`\|X\|_2^2=\operatorname{Tr}X^*X`$ and define
```math
 L(G)=\sup\frac{\sum_{i,j}\operatorname{Tr}A_i B_j}
       {\big(\sum_i\|A_i\|_2^2\sum_j\|B_j\|_2^2\big)^{1/2}}
```
over families with nonzero denominator. This lies between the clique
number and the number of vertices, by taking the indicators of a
clique and by Cauchy–Schwarz, respectively. We will prove
```math
           L(G\boxtimes J)=L(G)L(J),\qquad
           L(C_q)=2\quad(q\ge4).                              \tag{3}
```
We use this parameter to give lower bounds on the best inertia
certificates. There is no assertion that $`L`$ bounds Shannon
capacity from above.

## A trace inequality on one cycle

First let $`A_i`$, for $`i\in\mathbb Z/q`$, be positive semidefinite
matrices of any common finite size, and $`B_i=S A_i S`$ for a unitary
involution $`S`$. Assume
```math
                  A_i B_j=0\quad (j\notin\{i,i\pm1\}).
```
Put
```math
 t=\sum_i\|A_i\|_2^2,\qquad v=\sum_i\operatorname{Tr} A_i A_{i+1},
 \qquad z_l=\sum_i\operatorname{Tr} A_i B_{i+l}.
```
Conjugating by $`S`$ gives $`z_{-1}=z_1`$, and
```math
 z_1-v=-\tfrac12\sum_i\operatorname{Tr}(A_i-B_i)(A_{i+1}-B_{i+1})
       \le\tfrac12\sum_i\|A_i-B_i\|_2^2=t-z_0.
```
We also have $`v+z_1\le t`$. Indeed let $`P_i`$ project onto the
range of $`A_{i-1}`$, so $`Q_i=I-P_i`$ contains the range of
$`B_{i+1}`$ by the nonedge condition. Then $`R_i=S Q_i S`$ contains
the range of $`A_{i+1}`$. Hence
```math
\begin{aligned}
 v+z_1
 &=\sum_i\Re\operatorname{Tr}\big(
        A_i R_i A_{i+1}P_{i+1}
        +A_i Q_i B_{i+1}P_{i+1}\big)\\
 &\le \tfrac12\sum_i\big(
       \|R_i A_i\|_2^2+\|P_i A_i\|_2^2+
       \|Q_i A_i\|_2^2+\|P_i B_i\|_2^2\big)=t.
\end{aligned}
```
The inequality is Hilbert–Schmidt Cauchy–Schwarz on the two products,
and the last equality uses $`\|R_i A_i\|_2=\|Q_i B_i\|_2`$.
Thus
```math
 \sum_{i,j}\operatorname{Tr} A_i B_j=z_0+2z_1\le 2t.          \tag{4}
```

For two nonzero families on the cycle, scale them separately
so that $`\sum_i\|A_i\|_2^2=\sum_i\|B_i\|_2^2=1`$. Apply (4)
to $`A_i\oplus B_i`$ with the involution swapping the summands.
This gives $`2\sum_{i,j}\operatorname{Tr}A_i B_j\le4`$, so the
edge lower bound is attained for $`q\ge4`$.

## Comparing differently normalized families

For arbitrary $`G`$ and positive semidefinite families $`A_i,B_j`$ under the
same nonedge condition, without any relation by conjugation, put
```math
       X=\left(\sum_i A_i^2\right)^{1/2},\qquad
       Y=\left(\sum_j B_j^2\right)^{1/2}.
```
We claim
```math
             \sum_{i,j}\operatorname{Tr} A_i B_j
                          \le L(G)\operatorname{Tr}XY.            \tag{5}
```
All inverse powers below are taken to be zero on the kernel.
Set $`L_i=X^{-1/2}A_i X^{-1/2}`$, $`K_j=Y^{-1/2}B_j Y^{-1/2}`$.
Since $`X`$ has range equal to the span of the ranges of the
$`A_i`$, we have $`A_i=X^{1/2}L_i X^{1/2}`$ and
```math
              \Phi(X)=X,\qquad \Phi(Z)=\sum_i L_i Z L_i.
```
On the Hermitian matrices supported on the range of $`X`$,
$`\Phi`$ is self-adjoint for the Hilbert–Schmidt inner product
and preserves the positive semidefinite order. Therefore
$`\|\Phi(Z)\|_2\le\|Z\|_2`$. Indeed, any Hermitian eigenvector $`Z`$
lies between $`-aX`$ and $`aX`$ for some $`a>0`$. Its iterates still
do, so its eigenvalue has modulus at most one. The same argument
applies to the $`K_j`$ on the range of $`Y`$.

Take $`V=X^{1/2}Y^{1/2}=U|V|`$, extending the polar factor to a
unitary. Define
```math
 C_i=|V|^{1/2}U^*L_i U|V|^{1/2},\qquad
 D_j=|V|^{1/2}K_j |V|^{1/2}.
```
These are positive semidefinite and
```math
 \operatorname{Tr}C_i D_j=\operatorname{Tr} L_i V K_j V^*
                         =\operatorname{Tr} A_i B_j.
```
In particular $`C_iD_j=0`$ on nonedges, since a zero trace of a
product of positive semidefinite matrices forces their ranges to
be orthogonal. Write $`W=U|V|U^*=|V^*|`$, supported on the range
of $`X`$. By the contraction just proved,
```math
 \sum_i\operatorname{Tr} C_i^2
  =\operatorname{Tr} W\Phi(W)
  \le \operatorname{Tr}W^2
  =\operatorname{Tr}XY .
```
The same bound holds for $`\sum_j\operatorname{Tr}D_j^2`$ by
using $`|V|`$ on the range of $`Y`$. Using the definition
of $`L(G)`$ for $`C_i,D_j`$ now proves (5), also when one family is
zero since the left side then vanishes.

## Iteration over the coordinates

Take families on $`G\boxtimes J`$ satisfying the nonedge condition.
For each pair of vertices $`u,v`$ of $`J`$, apply (5) on $`G`$ to
$`(A_{iu})_i,(B_{jv})_j`$. This gives
```math
 \sum_{i,j}\operatorname{Tr} A_{iu} B_{jv}\le L(G)\operatorname{Tr} X_uY_v,
 \quad X_u=\left(\sum_i A_{iu}^2\right)^{1/2},\quad
 Y_v=\left(\sum_j B_{jv}^2\right)^{1/2}.
```
At distinct nonadjacent $`u,v`$, every range on the first side is
orthogonal to every range on the second, so $`X_uY_v=0`$. Summing over
$`u,v`$ and applying (5) on $`J`$, we obtain
```math
 \sum_{i,u,j,v}\operatorname{Tr} A_{iu} B_{jv}
 \le L(G)L(J)\operatorname{Tr}
       \left(\sum_{i,u} A_{iu}^2\right)^{1/2}
       \left(\sum_{j,v} B_{jv}^2\right)^{1/2}.
```
Cauchy–Schwarz proves the desired upper bound on $`L(G\boxtimes J)`$.
Taking tensor products of families on $`G,J`$ gives the opposite
inequality. The objective factors, and a distinct nonadjacent pair
in the product has such a pair in at least one coordinate. This proves (3).

## Balancing and counting signs

On any graph $`G`$ with vertex dimensions $`k_w\ge0`$ totaling
$`M>0`$, we claim for admissible matrices that
```math
          \min\{n_{\ge0}(F),n_{\le0}(F)\}\ge \frac{M}{4L(G)}. \tag{6}
```
Choose $`\varepsilon>0`$ small enough that $`F+\varepsilon I`$
is invertible and its positive count equals the nonnegative count
$`r`$ of $`F`$. Minimize $`\|T(F+\varepsilon I)T\|_1`$ over positive
definite block diagonal $`T`$ with determinant one, using the trace
norm. The objective is at least the trace
$`\varepsilon\operatorname{Tr}T^2`$, so a minimum exists by compactness
of the sublevel sets. Normalize the minimizing congruence by a
positive scalar to a Hermitian matrix $`H`$ of trace norm one, and
write $`D=|H|`$, $`S=\operatorname{sign}(H)`$.
For any block diagonal Hermitian $`L`$ of trace zero,
```math
  1\le\|e^{tL}H e^{tL}\|_1\le\operatorname{Tr} e^{2tL} D
       \qquad(t\in\mathbb R).
```
The first inequality follows from minimality by using the positive
factor of $`e^{tL}T`$ in its polar decomposition. The second follows
by splitting $`H`$ into its two signed parts and applying the triangle
inequality. Differentiating the right side at zero gives
$`\operatorname{Tr}LD=0`$, so every diagonal block of $`D`$ is
$`I_{k_w}/M`$.

Let $`E_w`$ project onto the block for $`w`$, and put
```math
         A_w=D^{1/2}E_w D^{1/2},\qquad B_w=S A_w S .
```
Each family sums to $`D`$. At nonedges $`E_w H E_v=0`$, so
$`A_w B_v=0`$. Moreover $`A_w^2=A_w/M`$ by the balanced diagonal,
and similarly $`B_w^2=B_w/M`$. Thus (5) gives
```math
                   \operatorname{Tr}D^2\le L(G)\operatorname{Tr}(D/M)=L(G)/M .
```
The positive eigenspace of $`H`$ has dimension $`r`$ by the
congruence law, and carries at least half of the trace of $`D`$
since $`\operatorname{Tr}H>0`$. Hence $`1/4\le r\operatorname{Tr}D^2`$
by Cauchy–Schwarz. This proves (6) for the nonnegative count.
Negating the original matrix proves it for the other sign. Together
with (3) this proves (2), even for products of cycles of different
lengths at least four.

A coefficient of one in place of $`1/4`$ in (2) cannot hold for all finite
powers. For $`n=1`$, $`q=7`$, $`k_w=1`$, the cycle adjacency matrix
has eigenvalues $`2\cos(2\pi j/7)`$, with just three nonnegative,
whereas $`M/2=7/2`$.

## Transfer to graphs mapping to the pentagon

Fix $`G\to C_5`$. Let $`A\subseteq V(G)^n`$ and use an admissible
matrix on the induced subgraph on $`A`$, with common block size $`k`$.
For any nonnegative weights $`y_{j,i}\le1`$, with
$`y_{j,i}+y_{j,i'}\le1`$ whenever $`ii'\in E(G)`$, we claim
```math
 \frac{n_{\ge0}(F)}{k}\ \ge\
 \tfrac14\sum_{x\in A}\prod_{j=1}^n y_{j,x_j}.                  \tag{7}
```

First set all weights equal to $`1/2`$. The coordinatewise map to
$`C_5^{\boxtimes n}`$ preserves adjacency, since some coordinate
of every adjacent pair maps to two distinct adjacent letters.
Group the blocks of $`F`$ by the image of each word. The new diagonal
blocks vanish because the fibers are independent. The zero blocks
required by the cycle power condition also vanish. Thus (2) applies
directly with $`q=5`$ and $`M=k|A|`$, giving the claim for these
weights. The empty case is trivial.

Next suppose the weights belong to $`\{0,1/2,1\}`$. Compress to the
words with all factors positive. This cannot increase the closed
nonnegative count by interlacing. Partition these words by the
positions and values of the letters with weight one. Within the
positive support of a coordinate such letters are isolated. Thus
the compressed matrix is block diagonal across the classes.
In each class omit the specified positions, leaving $`m\le n`$
coordinates of weight $`1/2`$. The preceding argument gives the
factor $`2^{-m}/4`$ times the cardinality of the
class for the normalized count. If $`m=0`$, the class consists of
one word with zero block and the required estimate is immediate.
Summing gives (7). For general weights, independently for each $`j`$
choose a uniform threshold $`t_j\in(0,1/2)`$. Round weights below
$`t_j`$ to zero, above $`1-t_j`$ to one, and the rest to $`1/2`$.
This preserves feasibility and the mean of each weight. Taking
expectations proves (7).

The [matching argument](schatten.md#transfer-to-graphs-mapping-to-the-pentagon)
gives a feasible vector $`y`$ with sum $`\bar\chi_f(G)`$. Use this
vector at every coordinate and take $`A=V(G)^n`$. This gives
```math
 I_*(G^{\boxtimes n})\ge \tfrac14\bar\chi_f(G)^n .
```

For the upper bound let $`J`$ be any nonempty graph on $`N`$ vertices
with a fractional clique cover of total weight $`b`$. Sample
$`\lceil b(1+\log N)\rceil`$ cliques independently with probabilities
proportional to their weights. Each vertex has inclusion probability
at least $`1/b`$ per sample. The expected number left uncovered is
less than one. Assigning vertices to their first covering cliques
therefore gives a partition into at most this many cliques.
The matrix with ones at distinct pairs in a common part and zeros
elsewhere has one nonnegative eigenvalue per part, including each
singleton. Thus $`I_1(J)\le\lceil b(1+\log N)\rceil`$.
Products of fractional covers give $`b=\bar\chi_f(G)^n`$ for the
strong power, proving (1).

## Empirical types

Let $`P`$ be a probability vector with integral counts $`nP_i`$.
Write $`G_n(P)`$ for the subgraph on words with those counts,
$`d=|V(G)|`$, and set
```math
 F(P)=\max_y\sum_{i:P_i>0}P_i\log\frac{y_i}{P_i}
```
over the same feasible one-coordinate weights as in (7), using
$`\log0=-\infty`$. For $`G\to C_5`$ we obtain
```math
 \frac{e^{nF(P)}}{4(n+1)^d}\le I_*(G_n(P))
 \le I_1(G_n(P))\le \left\lceil(1+n\log d)e^{nF(P)}\right\rceil .
```
Indeed, take the maximizing weights at every position in (7).
Their product is constant on the type. Its cardinality is at least
$`(n+1)^{-d}\prod_{i:P_i>0}P_i^{-nP_i}`$, and the type admits a
fractional clique cover of weight at most $`e^{nF(P)}`$. Both facts
and continuity of $`F(P)`$ are proved in the
[type-class argument](schatten.md#restricting-to-an-empirical-type).
The upper bound now follows from the sampling argument. Thus along
types tending to any fixed $`P`$, the limiting bases are $`e^{F(P)}`$.
For the uniform type on $`C_7`$ this is again $`7/2`$.
