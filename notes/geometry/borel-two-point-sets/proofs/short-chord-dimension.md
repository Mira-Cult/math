# Full-dimensional families of short chords

Let $`X\subseteq\mathbb R^2`$ be a Borel two-point set and write

```math
d_X(L)=\operatorname{diam}(X\cap L)
```

for the chord length on an affine line $`L`$. Give line space the metric

```math
D(L,L')=\|P_L-P_{L'}\|+|a_L-a_{L'}|,
```

where $`P_L`$ is orthogonal projection onto the direction subspace of $`L`$ and $`a_L`$ is the point of $`L`$ nearest the origin. This metric induces the usual topology and is locally bi-Lipschitz equivalent to slope-intercept coordinates; compare [Orponen, Shmerkin, and Wang, Definition 2.6 in the accessible arXiv v1](https://arxiv.org/abs/2209.00348v1#page=9); the paper appeared in *Geom. Funct. Anal.* 34 (2024), 164–201 ([journal record](https://doi.org/10.1007/s00039-024-00660-3)).

**Theorem.** For every nonempty open line family $`W`$ and every $`\varepsilon>0`$, the set

```math
\{L\in W:d_X(L)<\varepsilon\}
```
contains a compact set supporting a probability measure $`\rho`$ with finite $`s`$-energy for every $`0<s<2`$. Thus this short-chord family has Hausdorff dimension two in line space.

**Proof.** We use the graph obstruction in [Curved traces and chord lengths](trace-and-chord.md) and the compact approximation theorem in [Compact approximations with thin deletions](compact-approximations.md).

First, there is a line $`L_0\in W`$ containing a point $`p\in\overline X\setminus X`$. Otherwise $`X`$ would be relatively closed in the open set $`U=\bigcup_{L\in W}L`$, so $`X\cap U`$ would be sigma-compact. Its compact exhaustion would have meager secant families by the compact approximation theorem, while their union would contain every line of $`W`$. This is impossible in the Baire line space.

Translate $`p`$ to zero and rotate so that one line through $`p`$ in $`W`$ is vertical. For some $`\eta,\delta>0`$, every line $`u=av+b`$ with $`|a|<2\eta`$ and $`|b|<\delta`$ lies in $`W`$. On $`I=[-\eta,\eta]`$, write the two points on the line $`u=tv`$ as

```math
z_i(t)=(t r_i(t),r_i(t)),\qquad r_1(t)<r_2(t),\qquad i=1,2.
```

Neither $`r_i(t)`$ is zero because $`p\notin X`$. The endpoint functions are Borel by the Lusin--Souslin theorem, since the Borel relation specifying the ordered pair projects one-to-one onto $`I`$. Lusin's theorem gives a compact set $`A\subseteq I`$ of positive Lebesgue measure on which both functions are continuous. Replace $`A`$ by the support of Lebesgue measure restricted to $`A`$.

At least one of the compact point sets $`z_i(A)`$ contains a pair at distance less than $`\varepsilon`$ whose joining line lies in $`W`$. Suppose neither does. Let $`M`$ bound both $`|r_i|`$ on $`A`$, and choose $`C`$ so large that $`M/C<\eta`$ and $`M^2/C<\delta`$. For close $`t,t'\in A`$, continuity makes $`|z_i(t)-z_i(t')|<\varepsilon`$. If

```math
|r_i(t)-r_i(t')|>C|t-t'|,
```

their joining line has parameters

```math
a=t+\frac{(t-t')r_i(t')}{r_i(t)-r_i(t')},
\qquad
b=(t-a)r_i(t),
```

with $`|a|<2\eta`$ and $`|b|<\delta`$. It would be a short chord in $`W`$. Thus both $`r_i`$ are Lipschitz on $`A`$, with pairs far apart handled by boundedness.

Take $`p_n=(u_n,v_n)\in X`$ tending to $`p=0`$. The slope from $`p_n`$ to $`z_i(t)`$ is

```math
h_{i,n}(t)=\frac{t r_i(t)-u_n}{r_i(t)-v_n}
=t+\frac{t v_n-u_n}{r_i(t)-v_n}.
```

Since the continuous $`r_i`$ do not vanish on compact $`A`$, the perturbations of the identity tend to zero both uniformly and in Lipschitz seminorm. Therefore $`|h_{i,n}(A)|\geq(1-o(1))|A|`$. Both images lie in a common neighborhood of $`A`$ whose length tends to $`|A|`$, so the images intersect for large $`n`$. At an intersecting slope the points from the two graphs are distinct, and for large $`n`$ they both stay a positive distance from $`p_n`$. Together with $`p_n\in X`$ they give three collinear points, contradicting the two-point property. This proves the assertion.

By continuity, restrict around the short pair to two disjoint compact parameter sets on the indicated graphs. Their images are disjoint compact sets $`E,F\subseteq X`$ at positive distance, and every cross-pair in $`E\times F`$ spans a line in $`W`$ with chord length less than $`\varepsilon`$. Push normalized Lebesgue measure on the two parameter sets to probabilities $`\mu,\nu`$. Both satisfy linear ball bounds

```math
\mu(B(x,r)),\nu(B(x,r))\leq C_0r,
```

because the inverse coordinate $`(u,v)\mapsto u/v`$ is Lipschitz on the compact images, which stay away from $`v=0`$. Neither measure charges a line, by atomlessness and the two-point property. A common dilation puts both supports in the unit ball and changes line-space distances only by a fixed bi-Lipschitz factor.

We now use Orponen, Shmerkin, and Wang, [Definition 2.1 and Corollary 2.18 in the accessible arXiv v1](https://arxiv.org/abs/2209.00348v1#page=13), from their [published paper](https://doi.org/10.1007/s00039-024-00660-3). For each $`k\geq2`$, apply the corollary with Frostman exponent one, $`\sigma_k=1-1/k`$, and error $`2^{-k-1}`$. Its threshold for mass in a tube is independent of tube width. The maximal mass of a tube of width $`r`$ tends to zero as $`r\to0`$ for each measure. Otherwise, a sequence of lines with a uniformly positive tube mass has a convergent subsequence and its limit line has positive mass, contrary to the fact that neither measure charges a line. We may therefore choose a width below the corollary's threshold.

The corollary supplies a Borel set $`G_k\subseteq E\times F`$ of product measure at least $`1-2^{-k-1}`$, and a constant $`C_k`$, so that for each $`x\in\operatorname{supp}\mu`$ and each radius-$`r`$ tube $`T`$ about a line through $`x`$,

```math
\nu\{y:(x,y)\in G_k,\ y\in T\}\leq C_kr^{\sigma_k}.
```

The intersection $`G=\bigcap_{k\geq2}G_k`$ has positive product measure. Normalize the restriction of $`\mu\times\nu`$ to $`G`$ and push it forward by the joining-line map $`J(x,y)`$ to obtain $`\rho`$ on the compact set $`J(E\times F)`$. The map is injective since every line contains exactly two points of $`X`$ and one comes from $`E`$, the other from $`F`$.

Fix $`k`$ and two pairs $`(x,y),(x',y')\in G`$, with joining lines $`L,L'`$. If $`D(L,L')<r`$, then $`\operatorname{dist}(x',L)\leq r`$. Since $`|y-x|\leq2`$, the point $`y`$ lies in a tube of radius at most $`2r/|x-x'|`$ about the line through $`x,x'`$. Also $`y'`$ lies in a tube of radius $`2r`$ about the line through $`x'`$ parallel to $`L`$. Apply the fiberwise tube estimate first at $`x'`$ to $`y'`$ and then at $`x`$ to $`y`$. Fubini gives

```math
(\rho\times\rho)\{(L,L'):D(L,L')<r\}
\leq C'_kr^{2\sigma_k}
\iint |x-x'|^{-\sigma_k}\,d\mu(x)\,d\mu(x').
```

The final integral is finite because $`\mu`$ satisfies a linear ball bound and $`\sigma_k<1`$, as is seen by summing over dyadic annuli around each $`x`$. Thus the line measure has finite $`s`$-energy whenever $`s<2\sigma_k`$. Since the same $`\rho`$ satisfies this for every $`k`$, it has finite $`s`$-energy for all $`s<2`$. Finite $`s`$-energy forces the support to have Hausdorff dimension at least $`s`$. The line space is two-dimensional, so its dimension is exactly two. The initial rotation and translation transfer the result back to $`W`$.

This result yields full dimension in every open line family, not a line with zero chord length. It does not exclude arbitrary Borel line-to-pair maps.

## References

- A. S. Kechris, [*Classical Descriptive Set Theory*](https://doi.org/10.1007/978-1-4612-4190-4), Springer, 1995, Theorems 15.1 (Lusin--Souslin) and 17.12 (Lusin).
- T. Orponen, P. Shmerkin, and H. Wang, [*Kaufman and Falconer estimates for radial projections and a continuum version of Beck’s theorem*](https://doi.org/10.1007/s00039-024-00660-3), *Geom. Funct. Anal.* 34 (2024), 164–201. The accessible [arXiv v1](https://arxiv.org/abs/2209.00348v1) is pinned for Definitions 2.1 and 2.6 and Corollary 2.18.
