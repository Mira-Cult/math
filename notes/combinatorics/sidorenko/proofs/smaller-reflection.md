# Two smaller radial incidence graphs are Sidorenko

This note concerns the 5-point, 5-face square-pyramid (the four-rim
wheel) and the 5-point, 6-face triangular bipyramid. Their radial
incidence graphs have respectively 10 vertices and 16 edges, and
11 vertices and 18 edges. Both have reflection symmetries, but the
proof uses their exact two-half decompositions.

The Sidorenko status of both graphs also follows from the reflective
tree theorem of Coregliano and Razborov, Definition 2.2 and Theorem 3.5.
Use the two reflected halves as the bags: their common 2-core is the
graph `J` below, and their common boundary is a forest. The graph `J`
is Sidorenko by its universal vertex, so it weakly dominates that
forest. The proof below gives a direct verification for these two
examples.

Let $`W:X\times Y\to[0,\infty)`$ be a mean-one **biregular**
kernel: every row and column degree is one. We first work with finite
bounded kernels. Let $`J`$ be $`K_{4,3}`$ with a three-edge matching
deleted, the matching touching three of its four point-side vertices.
Thus $`J`$ has one point vertex adjacent to all three face vertices,
and the other three point vertices and three faces induce a six-cycle.
It has nine edges.

**Lemma.** $`t(J,W)\ge1`$.

*Proof.* Fix the value $`x`$ at the universal point vertex. Its three
incident factors change the law of each face variable from $`\nu`$ to
$`d\nu_x(y)=W(x,y)d\nu(y)`$. This is a probability law because the row
degree is one. The remaining graph is $`C_6`$. Its kernel edge mean
under $`\mu\otimes\nu_x`$ is

```math
\int_Y\int_X W(u,y)\,d\mu(u)\,d\nu_x(y)=1
```

because the column degrees are one. The even-cycle inequality gives
$`t(C_6,W;\mu,\nu_x)\ge1`$. Average in $`x`$. $`\square`$

**Triangular bipyramid.** Label the three equatorial points $`a,b,c`$
and the apices $`u,v`$. Its six faces are $`uab,ubc,uca`$ and
$`vab,vbc,vca`$. The incidence graph is two copies of $`J`$, one for
each apex, glued along their three nonuniversal point vertices
$`a,b,c`$. There are no shared edges. Integrating each half
conditional on $`a,b,c`$ gives the same nonnegative function $`F`$.
Consequently

```math
t(H_{\mathrm{TB}},W)=\mathbb E_{a,b,c}F(a,b,c)^2
 \ge(\mathbb E_{a,b,c}F(a,b,c))^2=t(J,W)^2\ge1.
```

**Square pyramid/four-rim wheel.** Label the hub $`h`$, rim
$`r_0,r_1,r_2,r_3`$ cyclically, outer quadrilateral face $`o`$,
and four triangular faces $`t_i=h r_i r_{i+1}`$ (subscripts modulo
four). Reflect across the axis through $`h,r_0,r_2,o`$.
It swaps $`r_1\leftrightarrow r_3`$, $`t_0\leftrightarrow t_3`$,
and $`t_1\leftrightarrow t_2`$.

The fixed vertices are $`S=(h,r_0,r_2,o)`$. The two halves consist
respectively of $`(r_1,t_0,t_1)`$ and $`(r_3,t_3,t_2)`$. The only
edges wholly inside $`S`$ are $`r_0o,r_2o`$. Each half together with
these boundary edges is exactly $`J`$: $`r_1`$ is the universal
point adjacent to $`o,t_0,t_1`$, while $`h,r_0,r_2`$ each miss a
different one of these three faces. Let $`F(S)`$ be the integral
of one half excluding the two boundary-edge factors, and put
$`w(S)=W(r_0,o)W(r_2,o)`$. Reflection makes the two conditional
half integrals identical, so

```math
t(H_{\mathrm W},W)=\mathbb E_S w(S)F(S)^2.
```

Column biregularity gives

```math
\mathbb E_S w(S)
   =\mathbb E_o\left(\mathbb E_{r}W(r,o)\right)^2=1.
```

Weighted Cauchy--Schwarz therefore yields

```math
t(H_{\mathrm W},W)\ge(\mathbb E_S w(S)F(S))^2
   =t(J,W)^2\ge1.
```

The two boundary edges are counted once in this formula, giving
$`2+7+7=16`$ edges as required.

**Reflection criterion used here.** More generally, suppose a
part-preserving involution of a bipartite graph $`H`$ fixes every vertex of $`S`$,
exchanges two isomorphic open halves with no edges between them,
and the induced boundary graph $`B=H[S]`$ is a forest. Let $`J`$
be one half together with $`S`$, including every edge of $`B`$.
For a mean-one biregular kernel, leaf integration gives
$`t(B,W)=1`$. Writing $`w(S)`$ for the product of its boundary
edge factors and $`F(S)`$ for the conditional open-half density,
weighted Cauchy--Schwarz yields

```math
t(H,W)=\mathbb E_S w(S)F(S)^2
 \ge\frac{(\mathbb E_S w(S)F(S))^2}{\mathbb E_S w(S)}
 =t(J,W)^2.
```

Thus a Sidorenko half $`J`$ suffices. The reflection hypothesis
alone does not provide a lower bound for $`J`$.

This criterion is the two-bag case of the reflective-tree
decomposition in [Coregliano--Razborov, Definition 2.2](https://arxiv.org/pdf/2108.06599v2#page=8)
and [Theorem 3.5](https://arxiv.org/pdf/2108.06599v2#page=9), with the
Sidorenko half as the common core and the forest boundary as the
overlap. Accordingly, the positive conclusions above are applications
of an existing criterion.

For a bounded measurable biregular kernel, take conditional
expectations on refining finite product partitions. Both degree
functions remain one. The kernels converge in $`L^1`$, and each
fixed graph density converges by telescoping the edge product
and using the uniform bound. Thus all preceding inequalities hold
for such kernels.

The biregular reduction of Coregliano--Razborov, Theorem 3.1 in
arXiv:2108.06599v2 (cited as CR21 in the 0295 REFERENCES.md),
states that a bipartite graph is Sidorenko if the inequality holds
for all mean-one biregular bigraphons. Hence both radial graphs are
Sidorenko for arbitrary bounded nonnegative hosts, and in particular
for every finite simple host. The proof above is independent of any
rank-layer limit. It does not classify every smaller bipartite graph
or settle the minimum-order question.
