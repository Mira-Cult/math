# Schatten bounds on cycles and graphs mapping to the pentagon

This calculation evaluates
one family of upper bounds. The [capacity question](../README.md#scope-and-status) remains open.

Yinan Li, [*Entanglement-assisted Shannon capacity can be smaller than
the Lovász theta function*, arXiv:2612.15316v1](https://arxiv.org/pdf/2612.15316v1),
§III (12), §V (22)–(23), defines, for finite nonempty graphs and
$`1\le p<\infty`$,
```math
 O_p(G)=\inf_{S,(Q_i)}\max_{i\in V(G)}
 \frac{\operatorname{Tr}|S|^p}{\operatorname{Tr}|Q_i S Q_i|^p}.
```
The infimum uses arbitrary finite complex dimension, Hermitian $`S`$ and
orthogonal projections $`Q_i`$ with nonzero compressions and
$`Q_i S Q_j=0`$ for distinct nonadjacent vertices. These parameters upper
bound even entanglement-assisted Shannon capacity and are multiplicative
under strong products by Li, Corollaries 16 and 12 respectively.

We also use this formula for $`0<p<1`$, proving the corresponding
classical capacity bound and multiplicativity. We make no assertion
about entanglement assistance in that range.

**Theorem.** For every finite nonempty simple graph admitting a
homomorphism to the pentagon, $`O_p`$ equals the fractional clique
cover number for every $`0<p<\infty`$. In particular
$`O_p(C_m)=m/2`$ for all $`m\ge4`$. Thus for every $`n\ge1`$,
```math
 O_p(C_7^{\boxtimes n})^{1/n}=7/2>
 \frac{7\cos(\pi/7)}{1+\cos(\pi/7)} .
```
No exponent or block length in this family improves the
[Lovász bound](../references.md#schatten-bounds) for the seven-cycle.
The key step is a three-vertex inequality. We use log determinants
for small exponents and trace estimates for large ones.

## Compression inequality for cycles

In the inequalities we allow zero compressions. On $`C_m`$ for $`m\ge4`$ we show
```math
 \sum_i \operatorname{Tr}|Q_i S Q_i|^p\le 2\operatorname{Tr}|S|^p. \tag{1}
```
Write $`U_i=\operatorname{ran}Q_i`$ and let $`P_A`$ project onto
$`\sum_{i\in A}U_i`$. We abbreviate subsets by their vertex labels.

Both exponent ranges use nonnegative weights $`f_i`$ and an increasing
set function $`h`$ with $`h(\varnothing)=0`$. We will verify two inequalities.
Whenever $`i\notin A`$ has no neighbor in $`A`$,
```math
 h(A\cup\{i\})\ge h(A)+f_i.                                   \tag{2}
```
For three distinct vertices with $`0,2`$ nonadjacent,
```math
 h(01)+h(12)\ge f_0+f_1+f_2.                                 \tag{3}
```
With the usual consecutive labeling of $`C_7`$, (2) yields
```math
 h(V)\ge h(01)+f_3+f_5,\qquad h(V)\ge h(12)+f_4+f_6.
```
Thus $`\sum_i f_i\le2h(V)`$ by (3). On every odd $`C_m`$, $`m\ge5`$,
the same argument adds the odd vertices from $`3`$ through $`m-2`$
on the first line and the even ones from $`4`$ through $`m-1`$
on the second. On even cycles apply (2) separately to each independent
color class starting from the empty set, then use monotonicity of $`h`$.

### Determinant argument for $`0<p<2`$

For $`t>0`$ set
```math
 G_A=I+tS P_A S,\qquad h(A)=\log\det G_A,\qquad
 f_i=\log\det(I+t(Q_i S Q_i)^2).
```
The $`G_A`$ are positive definite and increase with inclusion of $`A`$.

Under the conditions of (2), any $`H\ge G_A,G_i`$ satisfies
```math
 \log\det H\ge h(A)+f_i.                                      \tag{4}
```
In fact $`W=S(\operatorname{ran}P_A)`$ is orthogonal to $`U_i`$.
In the splitting $`W\oplus W^\perp`$, the Schur complement of the
$`W^\perp`$ block of $`H`$ dominates $`G_A|_W`$. To see this, minimize
the quadratic form on each coset of $`W^\perp`$, using $`H\ge G_A`$
and $`G_A=I`$ on $`W^\perp`$. The $`W^\perp`$ block of $`H`$ is at
least the identity and its compression to $`U_i`$ dominates
$`(I+t(Q_i S Q_i)^2)|_{U_i}`$ by $`H\ge G_i`$. Thus its determinant
is at least $`\exp f_i`$ by eigenvalue interlacing. Multiplying the
determinants proves (4), giving (2) upon taking $`H=G_{A\cup\{i\}}`$.

For (3) set $`H=G_{01}+G_{12}-G_1`$. Then $`H\ge G_0,G_2`$, so (4)
and (2) give the second inequality in
```math
 h(01)+h(12)\ge h(1)+\log\det H\ge f_0+f_1+f_2.
```
For the first, the increase of $`\log\det M`$ upon adding the fixed
positive semidefinite $`D=G_{12}-G_1`$ is
$`\log\det(I+D^{1/2}M^{-1}D^{1/2})`$. This is no larger at
$`M=G_{01}`$ than at $`M=G_1`$.

Since $`P_V\le I`$, the cycle argument proves
```math
 \sum_i\log\det(I+t(Q_i S Q_i)^2)\le2\log\det(I+t S^2).
```
Integrate against $`t^{-1-p/2}\,dt`$ on $`(0,\infty)`$.
The integral of $`\log(1+t x^2)`$ is $`c_p|x|^p`$ by substitution,
with $`0<c_p<\infty`$ from the integral at $`x=1`$. This proves (1).

### Trace argument for $`2\le p<\infty`$

Write $`\|M\|_p^p=\operatorname{Tr}|M|^p`$, and use
```math
 h(A)=\operatorname{Tr}(|S|^pP_A),\qquad f_i=\|Q_i S Q_i\|_p^p.
```
For orthogonal projections $`E_j`$ with mutually orthogonal ranges and
any $`M`$,
```math
 \sum_j \|E_j M\|_p^p\le\|M\|_p^p.
```
Indeed, diagonalize each compression of $`MM^*`$ and apply scalar
Jensen to $`x^{p/2}`$ in the spectral measure of each resulting unit
vector. This bounds each term by
$`\operatorname{Tr} E_j(MM^*)^{p/2}`$.

For (2), let $`R=P_{A\cup\{i\}}-P_A`$, an orthogonal projection.
Then $`Q_i S Q_i=Q_i S R Q_i`$, since $`Q_i S P_A=0`$.
Thus
```math
 f_i\le\|S R\|_p^p\le\operatorname{Tr}|S|^p R=h(A\cup\{i\})-h(A),
```
using the preceding Jensen estimate on the adjoint.

For (3), put $`T=P_{01}+P_{12}-P_1`$, so $`T\ge Q_0,Q_2`$.
For $`i=0,2`$, write $`Q_i=T^{1/p}V_i`$ with $`V_i`$ contractions.
Take powers of $`T`$ to be zero on its kernel. We have
$`U_i\subseteq\operatorname{ran} T`$ and
$`T^{-1/2} Q_i T^{-1/2}\le I`$ by $`T\ge Q_i`$, so
$`T^{-1/2}Q_i`$ is contractive. For a unit $`u\in U_i`$ we have
$`\langle u,T^{-2/p}u\rangle\le\langle u,T^{-1}u\rangle^{2/p}\le1`$
by concavity, giving the claim with $`V_i=T^{-1/p}Q_i`$.

Let $`E_0`$ project onto $`S U_0`$, and $`E_2=Q_2`$. Their ranges are
orthogonal by the nonedge condition. Since
$`Q_i S Q_i=Q_i E_i S T^{1/p}V_i`$ for $`i=0,2`$,
```math
 f_0+f_2\le \sum_{i=0,2}\|E_i S T^{1/p}\|_p^p
       \le \|S T^{1/p}\|_p^p
       \le \operatorname{Tr}|S|^p T
       =h(01)+h(12)-h(1).
```
Together with $`h(1)\ge f_1`$, this proves (3). The cycle argument
and $`P_V\le I`$ now yield (1).

Here are details for the last norm inequality. On $`0\le\Re z\le1`$
let $`A(z)=|S|^{pz/2}T^{z/2}`$ with powers zero on kernels.
Its operator norm on the first boundary is at most one and its
Hilbert–Schmidt norm on the second is at most
$`M=(\operatorname{Tr}|S|^p T)^{1/2}`$.
At $`s=2/p`$, let $`W B`$ be the polar decomposition of $`A(s)`$
normalized to unit Schatten $`p`$-norm, omitting the trivial zero case.
Apply the three-lines inequality to the bounded analytic function
```math
 \operatorname{Tr}\big(B^{p(1-z/2)}W^* A(z)\big).
```
Its boundary moduli are at most $`1`$ and $`M`$, by trace/operator
duality and Hilbert–Schmidt Cauchy–Schwarz. At $`s`$ it equals
$`\|A(s)\|_p=\|S T^{1/p}\|_p`$, hence is at most $`M^{2/p}`$.
The strip inequality follows from the maximum principle applied on long
rectangles after multiplication by
$`(M+\delta)^{-z}\exp(\varepsilon z^2)`$, letting
$`\delta,\varepsilon\downarrow0`$.

## Capacity and multiplicativity

For any graph and any independent set $`I`$, successive applications
of (2) give
```math
 \sum_{i\in I}\operatorname{Tr}|Q_i S Q_i|^p\le\operatorname{Tr}|S|^p, \tag{5}
```
using the same integral for small $`p`$.
Thus $`\alpha(G)\le O_p(G)`$. Tensoring feasible families gives
$`O_p(G\boxtimes H)\le O_p(G) O_p(H)`$ since singular values of
tensor products multiply. Conversely, normalize a product representation
so every compression has trace of its $`p`$th absolute power at least one.
For each $`i\in V(G)`$ let $`R_i`$ project onto the span of all ranges
in its fiber. The $`R_i`$ satisfy the nonedge condition for $`G`$
and the original projections in the fiber represent $`H`$ for the form
$`R_i S R_i`$. Thus $`\operatorname{Tr}|R_i S R_i|^p\ge O_p(H)`$ for
each $`i`$, so $`\operatorname{Tr}|S|^p\ge O_p(G)O_p(H)`$.
This proves multiplicativity and hence $`\Theta(G)\le O_p(G)`$.

For cycles (1) gives $`O_p(C_m)\ge m/2`$. Conversely take $`S=I_m`$
on the edge basis and $`Q_i`$ projecting onto the two edges incident
with vertex $`i`$. This attains $`m/2`$.

## Transfer to graphs mapping to the pentagon

Given a homomorphism $`G\to C_5`$, group the ranges $`U_i`$ by the
five independent fibers. Let $`R_j`$ project onto the span of each
group, allowing the zero projection. Apply (5) in the fiber over $`j`$
with the form $`R_j S R_j`$, which preserves its compressions and
nonedge conditions. The sum over that fiber is at most
$`\operatorname{Tr}|R_j S R_j|^p`$. Moreover $`R_j S R_k=0`$ for
nonadjacent distinct $`j,k`$ in the pentagon. Applying (1) there shows
that (1) extends to $`G`$, including all its induced subgraphs.

Every clique has at most two vertices. The fractional clique cover
number is the minimum total nonnegative weight on cliques covering
each vertex to weight at least one.

To see the relevant weights directly, make left and right copies
of the vertex set, joining $`i_L`$ to $`j_R`$ for every ordered adjacent
pair. Fix a maximum matching of size $`r`$. Give each corresponding
edge of $`G`$ weight $`1/2`$ per matched orientation and fill each
vertex's deficit with its singleton. The total is $`|V(G)|-r/2`$.
The bipartite graph has a vertex cover $`T`$ of size $`r`$. Indeed,
mark vertices reachable from unmatched left vertices along unmatched
edges to the right and matched edges to the left. No unmatched right
vertex is marked, by maximality of the matching size. Take all unmarked
left vertices and marked right vertices. Each matched pair contributes
one, and every edge is covered.

Set $`y_i=1-(\mathbf1_{i_L\in T}+\mathbf1_{i_R\in T})/2`$. Then
$`y_i\in\{0,1/2,1\}`$, $`y_i+y_j\le1`$ on edges, and
$`\sum_i y_i=|V(G)|-r/2`$. Thus every fractional clique cover has
weight at least this sum. For a feasible family, the vertices with
$`y_i=1`$ give mutually $`S`$-orthogonal ranges, also
$`S`$-orthogonal to the span of ranges with $`y_i=1/2`$.
Apply the extension of (1) to the form compressed to that span, then
(5) to that span and the individual ranges with $`y_i=1`$. This gives
```math
 \sum_i y_i\operatorname{Tr}|Q_i S Q_i|^p\le\operatorname{Tr}|S|^p,
```
so $`O_p(G)\ge\sum_i y_i`$. Conversely use the cliques of positive
weight $`w_C`$ in the constructed cover as a basis, let $`S`$ have
diagonal entries $`w_C^{1/p}`$, and project at each vertex onto
the coordinates of cliques containing it. This attains equality.

## Restricting to an empirical type

Let $`G`$ admit a homomorphism to $`C_5`$ and have $`d`$ vertices. For
a probability vector $`P`$ with integral $`nP_i`$, let $`G_n(P)`$ be
the induced subgraph of $`G^{\boxtimes n}`$ on words containing each
letter $`i`$ exactly $`nP_i`$ times. Using natural logarithms define
```math
 F(P)=\max_w\sum_{i:P_i>0}P_i\log\frac{w_i}{P_i},
 \qquad 0\le w_i\le1,\qquad w_i+w_j\le1\quad(ij\in E(G)),
```
with $`\log0=-\infty`$. For every $`p>0`$ we have
```math
 (n+1)^{-d}e^{nF(P)}\le O_p(G_n(P))
 \le \bar\chi_f(G_n(P))\le e^{nF(P)},                         \tag{6}
```
where $`\bar\chi_f`$ is the fractional clique cover number.

The weighted trace inequality above holds for every feasible $`w`$.
Indeed, it used only feasibility and weights in $`\{0,1/2,1\}`$.
Choose $`t`$ uniformly in $`(0,1/2)`$. Round $`w_i`$ to zero when
$`w_i<t`$, one when $`w_i>1-t`$, and $`1/2`$ otherwise. The rounded
vector is feasible with mean $`w`$. For any induced subgraph on
$`A\subseteq V(G)^n`$, extend the projections by zero outside $`A`$.
Iterating the weighted inequality gives
```math
 \sum_{x\in A}\left(\prod_{j=1}^n w_{x_j}\right)
 \operatorname{Tr}|Q_x S Q_x|^p\le\operatorname{Tr}|S|^p.
```
Indeed, group by first letter as in the multiplicativity proof and
apply induction inside each group with its compressed form. The weight
is constant on a type. Under independent sampling from $`P`$, this
type has probability at least $`(n+1)^{-d}`$, since among at most
$`(n+1)^d`$ types it is a most likely one. Moving one count from a
letter above its prescribed count to one below it increases the
multinomial probability whenever it was positive. Each word of the
type has probability $`\prod_{i:P_i>0}P_i^{nP_i}`$, proving the lower
bound in (6).

For the upper bound, choose a random clique of $`G`$ with inclusion
probabilities $`r_i`$ maximizing $`\sum_{i:P_i>0}P_i\log r_i`$.
A maximum exists by compactness, and all terms are finite since a
uniform singleton is allowed. Varying the law toward a point mass on
each clique $`C`$ gives
$`\sum_{i\in C:P_i>0}P_i/r_i\le1`$ by the one-sided derivative.
Thus $`w_i=P_i/r_i`$ on the support and zero elsewhere is feasible,
so $`-\sum_{i:P_i>0}P_i\log r_i\le F(P)`$.
A product of $`n`$ independent such cliques covers each word of the
type with probability at least $`e^{-nF(P)}`$. Restrict these product
cliques to the type and scale their probabilities by $`e^{nF(P)}`$
to obtain a fractional cover. The diagonal construction above works
for every fractional clique cover and gives the middle inequality.

The function $`F`$ is continuous on the full probability simplex.
Restricting to $`w_i\ge\varepsilon/2`$ gives a continuous maximum and
loses at most $`-\log(1-\varepsilon)`$ by mixing any optimizer with
the constant $`1/2`$ vector. Thus for types tending to any $`P`$ the
two bounds have common exponential base $`e^{F(P)}`$, even for
varying $`p>0`$. For uniform $`P`$ on $`C_7`$, averaging the seven
edge inequalities and applying Jensen gives $`F(P)=\log(7/2)`$,
attained at $`w_i=1/2`$. Every code in the seven-cycle power has a translate meeting any
fixed type class in at least the type-class density
$`|V(G_n(P))|/7^n`$ times the code size, by
averaging over independent coordinate rotations. In particular the
uniform type at lengths divisible by seven costs at most a polynomial
factor, and (6) shows why this restriction still fails to sharpen the
Lovász upper bound.

## Why triangle-freeness alone does not suffice

Let $`G`$ be the Hoffman–Singleton graph in
[Paul R. Hafner, *The Hoffman-Singleton Graph and its Automorphisms*,
Theorem 2.1, equations (2.2)–(2.4)](https://doi.org/10.1023/A:1025136524481).
Its vertices are points $`(x,y)`$ and lines $`(m,c)`$ over $`\mathbb F_5`$.
Join points of the same first coordinate when their second coordinates
differ by $`\pm1`$, and lines similarly using $`\pm2`$. Cross edges are
incidences $`y=mx+c`$.

The graph has degree seven. Two vertices of one type with distinct first
coordinates have a unique common neighbor of the other type. With equal
first coordinates their common neighbors are determined by the five-cycle
in that fiber. For a point and a line the discrepancy $`y-mx-c`$ gives
no common neighbor at zero, one point at $`\pm1`$ and one line at $`\pm2`$.
Thus $`G`$ is triangle-free, with fractional clique cover number 25
by assigning weight $`1/7`$ to each edge and using the clique size bound.

The adjacency matrix $`M`$ satisfies $`M^2=6I-M+J`$, where $`J`$ is all
ones. Since $`MJ=7J`$, the matrix $`S=I-M/2`$ satisfies
$`S^3=(25/4)S`$. Its support projection $`P=4S^2/25`$ has diagonal
$`11/25`$, hence rank 22. Project at vertex $`i`$ onto $`Pe_i`$.
As $`PSP=S`$, nonedges give zero cross terms and each compression has
single nonzero eigenvalue $`25/11`$. Consequently
```math
 O_p(G)\le 22(11/10)^p<25
 \quad\text{for }0<p<\frac{\log(25/22)}{\log(11/10)}.
```
