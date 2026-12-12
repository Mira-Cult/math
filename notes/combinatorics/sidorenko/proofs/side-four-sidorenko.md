# Sidorenko for a side of size at most four

For the minimum-order question we prove the following statements for finite simple
bipartite graphs. Throughout, distinct vertices may have identical
neighborhoods.

1. If either side has at most four vertices, the graph is Sidorenko.
2. For a side of any size $`n\ge2`$, it suffices that at least two
   opposite vertices each have degree $`n-1`$. It also suffices that
   one opposite vertex have degree $`n`$.

The first statement is a known assertion attributed to Sidorenko.
We give a direct argument for the biregular case, making no priority
claim. In a graph of order at most eleven, the only side sizes left
after the first statement are $`(5,5)`$ and $`(5,6)`$ up to exchange.
The result does not classify these sizes.

## The neighborhood densities

By [Coregliano and Razborov, Theorem 3.1, arXiv:2108.06599v2](https://arxiv.org/pdf/2108.06599v2#page=9)
it suffices to prove the inequality for every bounded biregular
bigraphon. The cases of no edges or zero mean are immediate. By
scaling assume the kernel $`W:X\times Y\to[0,\infty)`$ on probability
spaces $`(X,\mu),(Y,\nu)`$ has both degree functions one. We can
assume it is bounded away from zero by replacing it by
$`(1-\varepsilon)W+\varepsilon`$ for $`0<\varepsilon<1`$. Both degrees
stay one, and each fixed graph density converges by bounded
convergence as $`\varepsilon\downarrow0`$.

Let $`V`$ be the designated side of $`n`$ points and $`x_i`$ their independent
$`\mu`$-variables. For $`S\subseteq V`$ put

```math
W_S(y)=\prod_{i\in S}W(x_i,y),\qquad
 D_S=\int W_S(y)\,d\nu(y).
```

Thus $`D_\varnothing=D_{\{i\}}=1`$. Integrating the opposite side
gives $`t=\mathbb E\prod_S D_S^{m_S}`$, where $`m_S`$ is the number of
opposite vertices with neighborhood $`S`$. We aim to show $`t\ge1`$.

For $`S\subseteq R`$, $`D_R`$ is a probability density on the variables
of $`R`$ with marginal $`D_S`$, by the column degree condition. Write
$`d_{|S|}=\mathbb E D_S\log D_S`$. Then $`d_0=0`$ and the $`d_j`$ are
nondecreasing by conditional Jensen for $`u\log u`$. In particular,
under the law with density $`D_R`$,

```math
\mathbb E_{D_R}\log D_S=d_{|S|}.
```

If $`m_V\ge1`$, take one factor $`D_V`$ as probability density.
Jensen for the exponential of the sum of the remaining logarithms
immediately gives $`t\ge1`$.

## Averaging two points

Choose distinct $`z,w\in V`$ and put $`U=V\setminus\{z,w\}`$. Write
$`Rz=R\cup\{z\}`$ and similarly for $`Rw,Rzw`$. Define

```math
G=\prod_{R\subseteq U}D_R^{m_R},
 \qquad
 F(z)=\prod_{R\subseteq U}D_{Rz}^{(m_{Rz}+m_{Rw})/2},
```

and let $`F(w)`$ be the same expression with $`D_{Rw}`$. Averaging
the original integrand with its image under swapping $`x_z,x_w`$,
then taking the geometric mean, yields

```math
t\ \ge\ \mathbb E\,G F(z)F(w)
                 \prod_{R\subseteq U} D_{Rzw}^{m_{Rzw}}.
```

Condition on $`x_U`$. For every occurrence of $`Rzw`$, independently
sample a variable $`y`$ with law $`W_R(y)d\nu(y)/D_R`$. In what follows
$`\prod_y`$ ranges over all these samples with their multiplicities.
The conditional expectation over $`x_z,x_w`$ on the right equals

```math
G\left(\prod_R D_R^{m_{Rzw}}\right)
  \mathbb E_{\mathbf y}
   \left[\int F(z)\prod_y W(x_z,y)\,d\mu(x_z)\right]^2 ,
```

where the square is **inside** the expectation. Indeed each
$`D_{Rzw}`$ is $`D_R`$ times the sample average of
$`W(x_z,y)W(x_w,y)`$, and the two integrations are identical.
Jensen for the square and independence of the samples now give

```math
t\ \ge\ \mathbb E_{x_U} G
  \left[
     \int F(z)
         \prod_{R\subseteq U}
           \left(\frac{D_{Rz}}{\sqrt{D_R}}\right)^{m_{Rzw}}
       d\mu(x_z)
  \right]^2.                                                   \tag{1}
```

Here each sample averages $`W(x_z,y)`$ to $`D_{Rz}/D_R`$.

If at least two opposite vertices each miss just one point,
choose $`z,w`$ covering the two missed points. If they coincide,
use that point and any other point. Then $`F(z)`$ contains $`D_{Uz}`$
to exponent at least one. By Cauchy--Schwarz, (1) is at least

```math
\left[
   \mathbb E_{x_U,x_z}
      \sqrt G\, F(z)
      \prod_{R\subseteq U}
         \left(\frac{D_{Rz}}{\sqrt{D_R}}\right)^{m_{Rzw}}
 \right]^2.
```

Take one $`D_{Uz}`$ as the probability density. Each remaining factor
of $`\sqrt G\,F(z)`$ has nonnegative expected logarithm, and each
ratio in the product has expected logarithm
$`d_{|R|+1}-d_{|R|}/2\ge0`$. Jensen proves the second statement.

## Four points with at most one triple

Pad the designated side to size four by isolated points if necessary.
By the preceding results we may assume that no opposite vertex
has four neighbors and at most one has three. Vertices of degree
zero or one on the opposite side contribute one. Denote the points
by $`x,y,z,w`$, writing point names also for their integration variables.
Write $`a_i=m_{V\setminus\{i\}}`$ and $`b_{ij}=m_{\{i,j\}}`$. Thus the
remaining factors are pairs and at most one triple. Set
$`K(x,y)=D_{\{x,y\}}`$.

Choose $`z,w`$ with $`a_z=a_w=0`$. Then (1) reduces to

```math
t\ \ge\ \mathbb E_{x,y}K(x,y)^g
      \left[\int K(x,z)^B K(y,z)^C\,d\mu(z)\right]^2,             \tag{2}
```

where

```math
g=b_{xy},\qquad B=\tfrac12(b_{xz}+b_{xw})+a_y,\qquad
 C=\tfrac12(b_{yz}+b_{yw})+a_x.
```

Indeed a common pair $`zw`$ contributes one after averaging.
A common triple $`xzw`$ contributes $`K(x,z)`$, and likewise for $`yzw`$.

The names can be chosen so $`B,C`$ are each zero or at least one.

* For one triple take $`x`$ the missed point. Then $`C\ge1`$. If $`x`$
  meets at least two distinct points by pair factors, choose two
  of them as $`z,w`$. Otherwise place the only such neighbor at $`y`$
  if present.
* With no triples, repeatedly remove a point appearing in exactly
  one pair factor counted with multiplicity. Integrating out that
  point gives one since $`K`$ has degree one. Keep the removed points
  as isolates. If there is a missing pair, take it as $`xy`$. All
  remaining pair counts incident to $`x`$ or $`y`$ are then counted
  in $`2B`$ or $`2C`$, and each total is zero or at least two. If all
  pairs are present, any choice works.

Put $`h=0`$ for $`g=0`$ and $`h=(g+1)/2`$ otherwise. By Cauchy--Schwarz
the right side of (2) is at least

```math
\left[\mathbb E_{x,y,z}
                  K(x,y)^h K(x,z)^B K(y,z)^C\right]^2.
```

For $`g\ge1`$ this uses the probability density $`K(x,y)`$ on the
two outer variables. Thus $`h`$ also is zero or at least one.

When some exponent is zero the positive-exponent support is a
forest. Integrate each leaf successively, using
$`\int K(x,y)^s\,d\mu(y)\ge1`$ for $`s\ge1`$. When all three are
positive, put $`\alpha=(h+B+C)/3\ge1`$. Averaging the integrand
over the six permutations of the variables and taking the geometric
mean bounds its expectation below by

```math
\mathbb E [K(x,y) K(x,z) K(y,z)]^\alpha
 \ \ge\ \left(\mathbb E K(x,y) K(x,z) K(y,z)\right)^\alpha.
```

Finally the expectation inside the last power is

```math
\mathbb E_{x,u}
        \left[\int K(x,y) W(y,u)\,d\mu(y)\right]^2
 \ \ge\ 1,\qquad u\sim\nu,
```

by expanding $`K(y,z)`$ and applying Jensen, since the expression
being squared has mean one. This proves the first statement.
