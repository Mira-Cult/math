# The five-rung inequality at small four-cycle excess and fixed rank

Let $`H`$ have edges $`a_i b_{i+j}`$, with $`i`$ modulo 5 and
$`j\in\{-1,0,1\}`$, as in $`H_0`$ after a cyclic relabelling.
Each $`a`$-vertex samples independently from a probability space $`X`$
and each $`b`$-vertex independently from $`Y`$. Write $`t(F,W)`$ for
the integral of the product of one copy of $`W`$ along each edge of
the bipartite graph $`F`$.

**Proposition.** Let $`R\ge1`$ be an integer. Suppose $`W\ge0`$ is
a bounded measurable kernel of operator rank at most $`R`$ on
$`X\times Y`$. Assume both degree functions are identically one
almost everywhere. Write

```math
N=\binom{R+2}{3},\qquad x=t(C_4,W)-1.
```

Then $`x\ge0`$, and for $`x\le(2^{19}R^4N^4)^{-10}`$,

```math
t(H,W)\ \ge\ 1+\big(5-2^{19}R^4x^{1/10}\big)x
 \ \ge\ 1+4x .
\qquad\text{(1)}
```

When $`R=1`$, biregularity forces $`W=1`$ and $`x=0`$. For every fixed
$`R\ge2`$, the leading lower coefficient as $`x\downarrow0`$ is 5,
and this is sharp, as seen by
taking $`W=1+\delta f\otimes g`$ with $`f,g`$ independent balanced
signs and $`\delta\downarrow0`$. Indeed $`x=\delta^4`$, and in the
edge expansion the five squares give the only nonconstant terms of
degree at most four that survive integration.

The threshold is independent of the essential supremum of $`W`$.
For a biregular graphon $`G`$ of mean $`p>0`$, apply the result to
$`W=G/p`$, so $`x=t(C_4,G)/p^4-1`$ and the right side in (1)
acquires a factor $`p^{15}`$ for $`t(H,G)`$.
The rank dependence leaves the inequality for $`H_0`$ open.

## Finite kernels and compression

First assume finite probability spaces. Discard atoms of zero mass.
Set $`U=W-1`$. Its row and column means vanish. If $`s_i`$ denote its
nonzero singular values for the probability-weighted integral
operator, the constant singular direction splits off from $`W`$, so
there are at most $`R-1`$ of them. In particular

```math
x=\sum_i s_i^4,\qquad
 \sigma^2:=\mathbb E U^2=\sum_i s_i^2\le R^{1/2}x^{1/2}.
\qquad\text{(2)}
```

If $`x=0`$ the assertion follows, so take $`0<x\le1`$.

Reduce the number of atoms on $`X`$ to at most $`N`$ by the
cubic-moment compression of Peng and Wu, Proposition 2.4 of
[10 December 2026](https://doi.org/10.5281/zenodo.25032663).
Explicitly, factor $`U(a,b)=\sum_{i=1}^{r}f_i(a)g_i(b)`$ with
$`r\le R-1`$. Retain the expectations of every monomial of degree
at most three in the $`f_i`$, including the constant. There are
at most $`N`$ such coordinates. Whenever there are more atoms than
coordinates, a nonzero linear dependence of the corresponding
vectors has coefficients summing to zero. Move the probability
weights along that dependence until one becomes zero and none is
negative, and iterate. This preserves both degree functions on the
remaining supports, nonnegativity, $`x`$, and $`t(H,W)`$, since the
degree at any $`X`$-vertex in either graph is at most three. Rank
cannot increase. Henceforth all moments, including
$`L=\|U\|_3`$, refer to the compressed kernel.

## Proper edge subsets

Expand

```math
t(H,W)=\sum_{F\subseteq E(H)}t(F,U),
```

identifying an edge subset with its graph and omitting isolates.
The empty term is 1 and leaves force zero. Each pair of distinct
$`a`$-vertices has two common neighbours if their indices are
consecutive, one otherwise. Thus there are exactly five squares,
each contributing $`x`$, and no $`K_{2,3}`$ in either orientation.
Every edge belongs to a square.

For a nonempty graph $`F`$ remaining after leaf elimination write
$`m_{ij}`$ for the number of edges with endpoint degrees $`i,j`$
in $`F`$, with $`2\le i\le j\le3`$. Integrate first all vertices of
degree two, then all of degree three. At each integration apply
Hölder with exponent equal to the vertex degree to each incident
factor. After one endpoint has been integrated, its edge factor is
a norm in that endpoint alone, still counted at the other endpoint.
This bounds the absolute density by a product of edge norms.
Edges of type $`22,33`$ cost $`\sigma,L`$ respectively. An edge of
type $`23`$ costs at most $`2^{1/6}\sigma^{1/3}L^{1/2}`$. Indeed,
writing $`\mathbb E_2,\mathbb E_3`$ for integration over the two
endpoints, nonnegativity and biregularity give

```math
(\mathbb E_2 U^2)^2\le
 (\mathbb E_2|U|)(\mathbb E_2|U|^3)\le 2\mathbb E_2|U|^3.
```

Cauchy–Schwarz now gives
$`\mathbb E_3(\mathbb E_2 U^2)^{3/2}\le\sigma(2L^3)^{1/2}`$.
Consequently

```math
|t(F,U)|\le 2^{m_{23}/6} R^{a/4}x^{a/4} L^b,\qquad
 a=m_{22}+m_{23}/3,\qquad b=m_{33}+m_{23}/2 .
\qquad\text{(3)}
```

For $`v`$ vertices, $`v_2`$ of degree two, and $`e`$ edges, define

```math
c=60(a/4+b/15)=15m_{22}+7m_{23}+4m_{33}
   =6v+4v_2+5m_{22}.
```

The last identity follows by counting incidences. Apart from
squares, the full graph, and two squares sharing an edge, $`c\ge66`$.
Here are the details.

* For $`v=10`$ a proper subset has at least two degree-two vertices.
  For $`v=9`$ one has $`e\le12`$, hence $`v_2=3v-2e\ge3`$.
* For $`v=8`$, deleting two vertices leaves at most ten edges.
  If $`e\le9`$ then $`v_2\ge6`$. At $`e=10`$ the omitted vertices
  are adjacent and every surviving edge is present. A square
  through their edge leaves an edge with both endpoints of degree
  two, so $`m_{22}\ge1`$ and $`v_2=4`$.
* For $`v=7`$ the three omitted vertices span at most two edges,
  so $`e\le8`$ and $`v_2\ge5`$. Since
  $`m_{23}\le3(v-v_2)`$, one has $`m_{22}\ge2`$.
* For $`v=6`$ the two sides each have size three by the degree
  constraints. The omitted four vertices span at most four edges,
  so $`e\le7`$. At $`e=6`$ all edges have type $`22`$.
  At $`e=7`$ the unique degree-three vertex on each side is
  universal and the other four vertices induce a matching.
  This gives two squares sharing an edge.
* With at most five vertices the minimum degree forces a square
  or a $`K_{2,3}`$, and the latter is excluded.

If $`c\ge66`$, then $`a/4+b/15\ge 11/10`$, so (3) gives

```math
|t(F,U)|\le 8R^4 x^{1/10}(x+L^{15}).
\qquad\text{(4)}
```

Indeed $`a,b,m_{23}\le15`$, and
$`x^{1-b/15}L^b\le x+L^{15}`$. If $`F`$ consists of two squares
sharing the edge $`(a,b)`$, integrate the two length-three paths
between its endpoints. Since $`U\ge-1`$,

```math
t(F,U)=\mathbb E_{a,b}U(a,b)(UU^*U)(a,b)^2
 \ \ge\ -\sum_i s_i^6\ \ge\ -x^{3/2}.
```

This gives the same lower bound as the negative of (4).
Thus all proper terms combined contribute at least

```math
1+5x-2^{18}R^4 x^{1/10}(x+L^{15}),
\qquad\text{(5)}
```

using at most $`2^{15}`$ error terms.

## The full signed term

Set $`U_+=\max(U,0)`$ and $`U_-=\max(-U,0)`$. Since $`U_-\le1`$,
$`\mathbb E U_-^3\le\sigma^2`$. Replace the 15 edges in $`t(H,U)`$
one at a time by $`U_+`$. Hölder at each cubic vertex bounds the
sum of the absolute differences by

```math
15\|U_-\|_3 L^{14}
 \le 15R^{1/6}x^{1/6} L^{14}
 \le 15R^{1/6}x^{1/10}(x+L^{15}).
\qquad\text{(6)}
```

All factors in $`t(H,U_+)`$ are nonnegative. Restrict the five
$`X`$-vertices to a single common atom $`i`$ of mass $`p_i`$, and
sum over $`i`$. The three edges at each $`Y`$-vertex then agree,
so convexity gives

```math
\begin{aligned}
 t(H,U_+)&\ge \sum_i(p_i\mathbb E_b U_+(i,b)^3)^5\\
 &\ge N^{-4}(\mathbb E U_+^3)^5\\
 &\ge N^{-4}(L^{15}-5\sigma^2 L^{12})\\
 &\ge N^{-4}\big(L^{15}-5 R^{1/2}x^{3/10}(x+L^{15})\big).
 \end{aligned}
\qquad\text{(7)}
```

Here the penultimate line uses
$`L^3-\mathbb E U_+^3=\mathbb E U_-^3\le\sigma^2`$.
Adding (5), (6) with negative sign, and (7) proves

```math
t(H,W)\ge1+5x+N^{-4}L^{15}
   -2^{19}R^4x^{1/10}(x+L^{15}).
```

Under the threshold in (1), the coefficient of $`L^{15}`$ is
nonnegative and $`2^{19}R^4x^{1/10}\le1`$.

## Measurable kernels and scope

Take conditional expectations on finite product partitions
approximating the original bounded kernel in $`L^3`$. Such
partitions exist by density of finite linear combinations of
rectangle indicators. These expectations preserve nonnegativity
and both degree functions and amount to orthogonal projections
on the two sides of the operator, so they cannot increase rank.
The corresponding $`x`$ cannot increase either. Indeed the
singular values of $`U`$ cannot increase under these projections,
as follows by projecting its best rank-$`j`$ approximations in
operator norm. The densities converge by telescoping and Hölder
at each vertex with degree at most three. This proves (1).

For comparison, Peng and Wu, Theorems 4.4 and 4.5 of the same
paper, give arbitrary-rank results under $`W\le13/5`$ or
$`\mathbb E W^4\le17/16`$. Neither condition follows from small
$`x`$ at fixed rank. For example, give six atoms mass
$`\epsilon`$ each and a seventh mass $`1-6\epsilon`$, and use the
same space on both sides. Put $`f_j=1_{\{j\}}-\epsilon`$ on the
first six atoms' indices $`j=1,\ldots,6`$ and set

```math
W=1+\epsilon^{-3/4}\sum_{j=1}^6 f_j\otimes f_j .
```

For sufficiently small $`\epsilon>0`$, the functions $`f_j`$ are
linearly independent and centered, the rank is seven, both degree
functions are one, and $`W\ge1-2\epsilon^{1/4}`$. Since
$`\|W-1\|_2\le6\epsilon^{1/4}`$, we have $`x\to0`$. At the first
diagonal entry $`W\ge \epsilon^{-3/4}(1-\epsilon)^2`$, so both the
maximum and the fourth moment diverge.
