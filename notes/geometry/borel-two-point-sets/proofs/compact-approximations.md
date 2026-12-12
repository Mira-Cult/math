# Compact approximations with thin deletions

Throughout this page, $`X\subseteq\mathbb R^2`$ is a two-point set. For compact $`K`$, its secant family is the set of lines containing two distinct points of $`K`$.

## A single exceptional set of dimension below one

**Theorem.** If $`K`$ is compact and $`\dim_H(K\setminus X)<1`$, then the secant family of $`K`$ is meager in the space of affine lines. Consequently, if compact sets $`K_j`$ satisfy $`\dim_H(K_j\setminus X)<1`$ for every $`j`$, a comeager family of lines has at least one of its two $`X`$-points outside $`\bigcup_j K_j`$. In particular, $`X`$ cannot have the form $`Y\setminus N`$ where $`Y`$ is $`F_\sigma`$ and $`\dim_HN<1`$.

The case with no deleted points is the classical no-$`F_\sigma`$ theorem. Larman's original proof had a gap in its claim that an $`F_\sigma`$ two-point set contains an arc; Baston and Bostock corrected the proof, and Bouhjar, Dijkstra, and Mauldin later proved the no-$`F_\sigma`$ theorem for every finite $`n\geq2`$ ([Larman](https://doi.org/10.1112/jlms/s1-43.1.407), [Baston--Bostock](https://doi.org/10.1112/jlms/s2-5.4.715), [Bouhjar--Dijkstra--Mauldin](https://doi.org/10.1090/S0002-9939-00-05869-X)). The thin-deletion statements retain an explicit exceptional-set hypothesis.

**Proof.** We first record the measure version of the graph obstruction. A two-point set cannot contain $`(u,g(u))`$ for almost every $`u`$ in an interval when $`g`$ is Lipschitz. There is no affine subinterval. After reflecting vertically if needed, some point of the graph lies strictly above its endpoint chord. For slopes near the chord slope, all maximizers of $`g(u)-su`$ are interior; for all but countably many such slopes the maximizer $`u_*`$ is unique, since the intervals between extreme maximizers at distinct slopes are disjoint. On the supporting line through $`(u_*,g(u_*))`$ choose the other point $`q=(q_1,q_2)`$ of $`X`$. Near $`u_*`$ the Lipschitz function

```math
h(u)=\frac{g(u)-q_2}{u-q_1}
```

has a strict local extremum. Its ranges on the two sides contain a common interval. The image under $`h`$ of the exceptional null set of parameters is null, so a common value outside that image has two distinct preimages whose graph points are in $`X`$. Together with $`q`$ they are three collinear points, a contradiction.

Put $`N=K\setminus X`$ and choose $`0<t<1`$ with $`\dim_HN<t`$. Take a Borel superset $`N'\supseteq N`$ with $`\mathcal H^t(N')=0`$. For each $`n\geq1`$, the lines containing two points of $`K`$ at distance at least $`1/n`$ form a compact family $`C_n`$, since the joining-line map is continuous on the compact set of such pairs. Suppose $`C_n`$ has nonempty interior $`W`$, and put $`\varepsilon=1/n`$. Any line of $`W`$ whose two $`X`$-points are closer than $`\varepsilon`$ must meet $`N`$, because its separated pair in $`K`$ cannot consist of both $`X`$-points.

Remove from $`K`$ the union of basic open balls $`B`$ for which $`\dim_H(K\cap B)\leq t`$, and call the compact remainder $`K_*`$. Countable stability gives $`\dim_H(K\setminus K_*)\leq t`$. Every nonempty relatively open subset of $`K_*`$ has dimension greater than $`t`$. Indeed, in any such subset a smaller basic ball around one of its points has $`K`$-dimension greater than $`t`$, and removing $`K\setminus K_*`$ cannot reduce that dimension to $`t`$.

There can be no pair of distinct points of $`K_*`$ at distance less than $`\varepsilon`$ whose joining line belongs to $`W`$. If there were one, continuity would give disjoint nonempty relatively open neighborhoods $`U,V\subseteq K_*`$ such that every cross-pair has these properties. The sets $`A=U\setminus N'`$ and $`B=V\setminus N'`$ are Borel subsets of $`X`$, and each has dimension greater than $`t`$. Thus $`A`$ is not contained in a line. For every $`x\in A`$ and $`y\in B`$, their line belongs to $`W`$ and is a short $`X`$-chord, so it meets $`N`$. Consequently

```math
\pi_x(B)\subseteq\pi_x(N)\cup(-\pi_x(N)),
\qquad \pi_x(y)=\frac{y-x}{|y-x|}.
```

For fixed $`x\notin N`$, radial projection is Lipschitz on each set at distance at least $`1/m`$ from $`x`$. Hence the right side has dimension at most $`\dim_HN<t`$. This contradicts the radial projection theorem of Orponen, Shmerkin, and Wang, which gives

```math
\sup_{x\in A}\dim_H\pi_x(B\setminus\{x\})
\geq\min\{\dim_HA,\dim_HB,1\}>t
```

for nonempty Borel $`A,B`$ when $`A`$ is not contained in a line; see [Theorem 1.1 in the published article](https://doi.org/10.1007/s00039-024-00660-3); the [accessible arXiv v1](https://arxiv.org/abs/2209.00348v1#page=2) is the pinned technical text.

Rotate coordinates so $`W`$ contains all vertical lines over a nondegenerate interval $`I`$. The projection of $`K_*`$ onto the horizontal axis contains $`I`$: it is closed and contains every point of $`I`$ except possibly the projection of $`K\setminus K_*`$, a set of dimension at most $`t<1`$.

For every point of $`K_*`$ above $`I`$, choose a small closed ball $`D`$ of diameter below $`\varepsilon`$ and $`\eta>0`$ such that every line $`u=av+b`$ with $`|a|<\eta`$ through a point of $`D`$ belongs to $`W`$. On $`K_*\cap D`$ one must have

```math
|v-v'|\leq\eta^{-1}|u-u'|.
```

A violation would give a short secant in $`W`$, which was just ruled out. Thus each such compact piece is a Lipschitz graph over its horizontal projection. Countably many of the balls cover the points of $`K_*`$ above $`I`$. Their compact projections cover $`I`$, so one contains a nondegenerate interval by the Baire category theorem. On that interval we have a Lipschitz graph in $`K`$ whose points belong to $`X`$ except possibly above the null projection of $`N'`$. This contradicts the measure graph obstruction. Therefore every $`C_n`$ is nowhere dense, proving the first assertion.

For a sequence $`K_j`$, replace it by increasing finite unions. If a line contains both $`X`$-points in the union, it is a secant of one of these compact unions. The exceptional lines are therefore contained in a countable union of meager secant families. Finally, every $`F_\sigma`$ set in the plane is a countable union of compact sets, so a representation $`X=Y\setminus N`$ of the stated kind would put every line in that meager union, which is impossible.

## Countably many exceptional sets, each of dimension below one

The uniform gap in the preceding theorem can be removed when the exceptional set is a countable union.

**Theorem.** Suppose $`K`$ is compact and $`K\setminus X\subseteq N=\bigcup_{j\geq1}N_j`$, where $`\dim_HN_j<1`$ for every $`j`$. No uniform gap from one is assumed. Then the secant family of $`K`$ is meager. Consequently, no two-point set is $`Y\setminus\bigcup_jN_j`$ for an $`F_\sigma`$ set $`Y`$ when every $`N_j`$ has dimension below one. No definability assumption on $`X`$ is needed.

**Proof.** Suppose some compact separated-pair family $`C_n`$ from the first theorem has interior $`W`$. Replace each $`N_j`$ by a Borel superset of dimension less than one. Then $`\mathcal H^1(N)=0`$, so the horizontal projection of $`N`$ has Lebesgue measure zero. As before, every short $`X`$-chord in $`W`$ forces its line to meet $`N`$.

Rotate so that $`W`$ contains all vertical lines over a compact interval $`I`$ of positive length. Define

```math
g(t)=\min\{v:(t,v)\in K\},\qquad t\in I.
```

Compactness makes $`g`$ lower semicontinuous. Lift normalized Lebesgue measure on $`I`$ to its graph to obtain a probability $`\rho`$ on $`K`$. Horizontal projection gives the linear ball bound $`\rho(B(x,r))\leq2r/|I|`$. Also $`\rho(N)=0`$, since the projection of $`N`$ is null. Each line has $`\rho`$-measure zero: off $`N`$ it meets $`K`$ in at most two points, and $`\rho`$ has no atoms. The support $`K_*`$ is compact and its horizontal projection contains $`I`$.

If $`K_*`$ had a short secant in $`W`$, choose disjoint small closed balls around its endpoints so that all cross-pairs remain short secants in $`W`$. Restrict $`\rho`$ to the balls and normalize to probabilities $`\mu,\nu`$. Their supports are separated. They retain linear ball bounds and charge no line. After a common similarity put both supports in the unit ball.

For each $`j`$, choose $`\dim_HN_j<\sigma_j<1`$ and set $`\epsilon_j=2^{-j-2}`$. Apply [Orponen--Shmerkin--Wang, Corollary 2.18](https://doi.org/10.1007/s00039-024-00660-3); the [accessible arXiv v1 locator](https://arxiv.org/abs/2209.00348v1#page=13) gives the technical statement with Frostman exponent one, exponent $`\sigma_j`$, error $`\epsilon_j`$, and a common large constant for the ball bounds and reciprocal separation. Its threshold $`\tau_j>0`$ for tube mass does not depend on tube width. Since neither measure charges a line, for every $`j`$ we can choose a width $`\delta_j`$ so all $`\delta_j`$-tubes have mass below $`\tau_j`$. Otherwise a sequence of tubes of widths tending to zero with uniformly positive mass would have center lines converging to a line of positive mass.

The corollary gives Borel relations $`G_j\subseteq\operatorname{supp}\mu\times\operatorname{supp}\nu`$ with product measure at least $`1-\epsilon_j`$, and constants $`C_j`$, such that for every $`x\in\operatorname{supp}\mu`$ and every radius-$`r`$ tube $`T`$ about a line through $`x`$,

```math
\nu(T\cap(G_j)_x)\leq C_jr^{\sigma_j}.
```

The intersection $`G=\bigcap_jG_j`$ has positive product measure. By Fubini choose $`x\notin N`$ in the support of $`\mu`$ with $`\nu(G_x\setminus N)>0`$. Every line joining $`x`$ to a point of $`G_x\setminus N`$ meets $`N`$ by the short-chord property of the cross-pairs.

For each $`j`$, the direction set $`\pi_x(N_j)\cup(-\pi_x(N_j))`$ has zero $`\mathcal H^{\sigma_j}`$ measure. The tube estimate shows that the radial image of $`\nu|_{G_x}`$ assigns it zero outer measure: the inverse image of a direction ball of radius $`r`$ lies in a $`2r`$-tube about the corresponding line through $`x`$, so its mass is at most $`C_j(2r)^{\sigma_j}`$. Cover the direction set by balls of arbitrarily small total $`\sigma_j`$-content. The countable union over $`j`$ therefore has zero radial-image measure, contradicting $`\nu(G_x\setminus N)>0`$.

Thus $`K_*`$ has no short secant in $`W`$. Cover its points above the interior of $`I`$ by small closed balls whose lines in a narrow cone lie in $`W`$. As in the first proof, the absence of short secants makes each piece a Lipschitz graph. One compact projection contains an interval. Outside the null projection of $`N`$, that graph lies in $`X`$, contradicting the measure graph obstruction. Hence $`C_n`$ is nowhere dense for every $`n`$. The $`F_\sigma`$ consequence follows by the same compact exhaustion argument.

The countable-union theorem does not cover an arbitrary set of Hausdorff dimension one merely because it is $`\mathcal H^1`$-null. Its assumptions are the separate strict inequalities $`\dim_HN_j<1`$.

## Reference

T. Orponen, P. Shmerkin, and H. Wang, [*Kaufman and Falconer estimates for radial projections and a continuum version of Beck’s theorem*](https://doi.org/10.1007/s00039-024-00660-3), *Geom. Funct. Anal.* 34 (2024), 164–201. The accessible [arXiv v1](https://arxiv.org/abs/2209.00348v1) is pinned for Theorem 1.1, Definition 2.1, and Corollary 2.18.
