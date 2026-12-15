# Compact incidence families and countable excess

Let $`X\subseteq\mathbb R^2`$ be a two-point set. For $`Y\subseteq\mathbb R^2`$ write

```math
S(Y)=\{L:L\cap Y\ne\varnothing\}.
```

The topology on line space is the usual one, described locally by slope and intercept.

**Theorem.** If $`Y`$ is sigma-compact and $`Y\setminus X`$ is countable, then $`S(Y)`$ is meager. Thus a comeager family of lines has both of its $`X`$-points outside $`Y`$. Moreover, for all but countably many $`x\in X`$, the radial direction set $`\pi_x(Y\setminus\{x\})`$ is meager in the circle of unoriented directions. In particular, for every compact $`K\subseteq Y`$, the family $`S(K)`$ is closed nowhere dense. This includes every compact subset of a two-point set, with no definability assumption.

The proof uses the continuous-graph obstruction from [Curved traces and chord lengths](trace-and-chord.md). No Borel hypothesis is needed.

## Compact sets have fine clopen partitions

First suppose $`K`$ is compact, $`K\setminus X`$ is countable, and every nonempty relatively open part of $`K`$ is uncountable. We claim that $`K`$ has finite clopen partitions of arbitrarily small mesh.

Choose $`p\in X`$ sufficiently far from $`K`$ that the radial projection $`\pi_p(K)`$ is contained in one coordinate arc of the direction circle. Let $`h:K\to\mathbb R`$ be that angular coordinate. Every fiber is countable, since a line through $`p`$ has at most two points in $`X`$ and only countably many points of $`K\setminus X`$. Outside the countable set $`h(K\setminus X)`$, a fiber has at most one point.

There is no nontrivial compact connected subset $`D\subseteq K`$. If there were, $`h(D)`$ would be a nondegenerate interval. For a value $`u\notin h(K\setminus X)`$ in its interior, the cut fiber $`D\cap h^{-1}(u)`$ is a singleton. The two closed pieces cut off by this fiber are connected: a separation of one side would separate $`D`$ after adjoining the other side to the component containing the cut point. Cutting at two such values shows that every sufficiently small closed strip of levels in $`D`$ is connected. Nested strips shrinking to any level have connected intersection, so every fiber of $`h|_D`$ is a singleton. Thus $`D`$ is homeomorphic to an interval.

Let $`z:[0,1]\to D`$ be an injective continuous parametrization, and choose a signed Cartesian coordinate $`f`$ of $`z`$ with $`f(0)<f(1)`$. On the nonempty open set where $`f`$ lies strictly between its endpoint values, $`f`$ is nondecreasing. Otherwise, if $`f(r)>f(s)`$ for $`r<s`$ there, a level strictly between these values and outside the countable set $`f(K\setminus X)`$ would be attained in each of $`(0,r)`$, $`(r,s)`$, and $`(s,1)`$. The three corresponding points would be in $`X`$ and collinear. On a nontrivial closed interval inside this open set, $`f`$ is strictly increasing, since a constant subinterval would put all but countably many points of an arc in $`X`$ on one line. The arc therefore contains a continuous graph on an interval, with at most countably many parameters omitted from $`X`$. This contradicts the graph obstruction.

For each integer $`m\geq1`$, partition $`K`$ into equivalence classes under the relation that two points can be joined by a finite chain in $`K`$ with successive distances below $`1/m`$. Each class is clopen, and compactness makes the partition finite. These partitions refine as $`m`$ increases. The intersection of the nested classes containing a fixed point is connected: if it split into two disjoint compact pieces, sufficiently late classes would lie in disjoint neighborhoods of those pieces, but a chain with steps below their distance could not join them. The intersection must therefore be a singleton, since $`K`$ has no nontrivial compact connected subset. Compactness now implies that the partition classes have arbitrarily small diameter. This proves the claim.

For an arbitrary compact $`K`$ with countable excess $`K\setminus X`$, remove its noncondensation points. These form a countable relatively open set, as they are covered by the countably many basic neighborhoods whose intersection with $`K`$ is countable. The remaining compact core has every nonempty relatively open part uncountable, so it has arbitrarily fine finite clopen partitions. Adding the removed countable set does not affect the meagerness conclusion for radial images below.

## A countable list of exceptional centers

Fix a compact $`K\subseteq Y`$ whose nonempty relatively open parts are uncountable, and put $`N=K\setminus X`$. For each $`n\in N`$ and each rational open disk $`B`$ whose closure avoids $`n`$, consider the compact direction set $`\pi_n(K\cap\overline B)`$. List the lines through $`n`$ in the endpoint directions of the complementary intervals of this compact set. There are only countably many such lines, since disjoint complementary intervals each contain a point of a fixed countable dense set. Let $`\mathcal L_K`$ be the union of these lists over $`n`$ and $`B`$.

We claim that if $`x\in X\setminus K`$ and $`\pi_x(K)`$ contains a nontrivial interval, then $`x`$ lies on a line in $`\mathcal L_K`$. Choose an open interval $`I`$ inside $`\pi_x(K)`$, short enough to be a direction chart. Take a finite clopen partition of $`K`$ so fine that the image of each piece under $`\pi_x`$ has diameter less than half the length of $`I`$. The closed sets $`F_j=I\cap\pi_x(K_j)`$ cover $`I`$. Their overlap set $`C`$, consisting of directions belonging to at least two $`F_j`$, is closed and countable. Indeed, a line through $`x`$ with two distinct points of $`K`$ must contain a point of $`N`$, since $`x\in X`$ and a two-point set has only two points on that line.

On the dense open set $`I\setminus C`$, assign each direction its unique index $`j`$. The assignment is locally constant. Let $`T`$ be the set of points of $`I`$ every neighborhood of which sees at least two indices on $`I\setminus C`$. This is a nonempty relatively closed subset of $`C`$. It is nonempty because otherwise the locally constant index would extend over the interval and one $`F_j`$ would contain $`I`$, contrary to the diameter bound. Since $`T`$ is a nonempty countable closed subset of an interval, it has an isolated point $`t`$. On a small interval about $`t`$, the index is constant on each side, with different indices $`i,j`$.

The closed images $`F_i,F_j`$ both contain $`t`$. Neither image can have a point on the side where the other color is unique. If it did, a small interval around that point would meet the first image only in $`C`$. Its preimage in the corresponding partition piece would be a nonempty relatively open set with radial image in the countable set $`C`$. Since every fiber is countable, that preimage would be countable, contrary to the hypothesis on relatively open parts of $`K`$. Select points $`a,n`$ of the corresponding partition pieces on the line through $`x`$ in direction $`t`$, with $`n\in N`$ and $`a\ne n`$. Such a choice is possible because a line through $`x\in X`$ has only one further point in $`X`$, while the overlap gives points from two distinct compact pieces. The piece containing $`a`$ lies locally on one side of this line: its directions from $`x`$ occur only on one side of $`t`$ in the chosen interval. Choose a rational disk $`B`$ around $`a`$ so small that $`K\cap\overline B`$ stays in that piece, avoids $`n,x`$, and subtends a small angle at $`n`$. Viewed from $`n`$, the direction $`t`$ is then an endpoint of a complementary interval of $`\pi_n(K\cap\overline B)`$. Thus the line through $`x,n,a`$ is in $`\mathcal L_K`$, proving the claim.

Since each line contains only two points of $`X`$, at most countably many centers $`x\in X\setminus K`$ lie on $`\mathcal L_K`$. For every other center, the compact set $`\pi_x(K)`$ has empty interior and is nowhere dense. If $`K`$ has noncondensation points, removing them leaves the core just treated; those removed points contribute only countably many directions. We conclude that for all but countably many $`x\in X\setminus K`$, the direction set $`\pi_x(K)`$ is meager.

## Sigma-compact sets and line space

Write $`Y=\bigcup_m K_m`$ with compact $`K_m`$. Apply the preceding compact argument to the countably many pieces $`K_m\cap\overline B`$, where $`B`$ ranges over rational disks, and combine their countable exceptional-center sets into one countable $`E\subseteq X`$. For $`x\in X\setminus E`$, the pieces with $`x\notin\overline B`$ cover $`Y\setminus\{x\}`$. Their radial images are meager, so $`\pi_x(Y\setminus\{x\})`$ is meager. This proves the center statement.

For compact $`K\subseteq Y`$, $`S(K)`$ is closed. If $`L_j\to L`$ and $`z_j\in K\cap L_j`$, compactness gives a subsequence $`z_{j_k}\to z\in K`$, and the limiting line equation gives $`z\in L`$.

Suppose a nonempty open family $`W`$ were contained in $`S(K)`$. If $`x\in X`$ lies on a line of $`W`$ but $`x\notin K`$, the directions of lines in $`W`$ through $`x`$ form a nonempty open subset of the direction circle. As each such line meets $`K`$, these directions lie in $`\pi_x(Y\setminus\{x\})`$. The center theorem forces $`x\in E`$. Thus every point of $`X`$ on every line of $`W`$ lies in $`K\cup E`$.

There are uncountably many such $`X`$-points, by varying a line in a small open family of parallel translates inside $`W`$. Choose one $`x\notin E`$. The other $`X`$-point on each line of $`W`$ through $`x`$ then lies in $`K\cup E`$; the corresponding open direction interval is covered by the meager set $`\pi_x(Y\setminus\{x\})`$ and the countable set of directions toward $`E`$. This is impossible. Hence $`S(K)`$ has empty interior, and its closedness makes it nowhere dense. Finally, $`S(Y)=\bigcup_m S(K_m)`$ is meager.

The proof uses the exact two-point property and sigma-compactness, not Borel measurability. It does not assert that incidence sets of arbitrary Borel subsets are meager.

## Relation to prior work

Dijkstra proved that a generic compact partial two-point set is extendable in ZFC ([1999, Theorem 2](https://doi.org/10.4153/CMB-1999-005-1)). Dijkstra and van Mill proved zero-dimensionality and related $`G_\delta`$ results for sets meeting every line in at least one and at most two points ([2002](https://doi.org/10.1112/S0024609301008979)). These are adjacent structural results: neither states that the family of lines meeting a compact subset of a two-point set is nowhere dense, and the second has a nonzero-hit hypothesis. The category conclusion here concerns line incidences and requires the exact two-point set as an ambient object.
