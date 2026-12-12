# Curved traces and chord-length obstructions

This page records two local restrictions on a hypothetical Borel two-point set. A third, quantitative strengthening for short chords is in [Full-dimensional families of short chords](short-chord-dimension.md).

## Curved-arc traces

**Theorem.** Let $`X\subseteq\mathbb R^2`$ be Borel and meet every affine line in exactly two points. If $`\Gamma`$ is a regular $`C^2`$ embedded arc, and $`\Gamma^*`$ is its nonzero-curvature locus, then

```math
\mathcal H^1(X\cap\Gamma^*)=0.
```

In particular, a regular nonlinear real-analytic arc has zero $`\mathcal H^1`$ trace in $`X`$.

**Proof.** Work in a local graph chart on $`\Gamma^*`$. If the trace has positive length, its parameter set is Borel and has positive Lebesgue measure, since arc length in a regular chart is locally equivalent to parameter length. Choose a density point of the trace and rotate and translate so it is the origin. The arc is locally $`(t,f(t))`$, where $`f\in C^2`$, $`f(0)=f'(0)=0`$, and $`f''(0)\ne0`$. Thus zero is a density point of

```math
E=\{t:(t,f(t))\in X\}.
```

The tangent line at the origin meets $`X`$ at one further point $`v=(a,0)`$, with $`a\ne0`$. After restricting the graph domain, $`|t|<|a|/2`$. The slope of the line from $`v`$ to $`(t,f(t))`$ is

```math
h(t)=\frac{f(t)}{t-a}.
```

Here $`h(0)=h'(0)=0`$ and $`h''(0)=-f''(0)/a\ne0`$. On a sufficiently small interval, $`h`$ is strictly monotone on each side of zero, with the two one-sided ranges overlapping. There is therefore a unique map $`\tau:(-\delta,0)\to(0,\delta')`$ with $`h(\tau(t))=h(t)`$. The inverse function theorem away from zero gives

```math
\tau'(t)=\frac{h'(t)}{h'(\tau(t))}.
```

Taylor expansion shows $`\tau(t)/t\to-1`$ and $`\tau'(t)\to-1`$ as $`t\uparrow0`$. Thus $`\tau`$ and its inverse are Lipschitz on sufficiently small one-sided intervals. Density of $`E`$ at zero gives

```math
\lambda(( -\varepsilon,0)\setminus E)=o(\varepsilon),
\qquad
\lambda((0,\tau(-\varepsilon))\setminus E)=o(\varepsilon).
```

The Lipschitz bound for $`\tau^{-1}`$ then implies that all but $`o(\varepsilon)`$ of $`t\in(-\varepsilon,0)`$ satisfy $`\tau(t)\in E`$. Some such $`t`$ also belongs to $`E`$. The distinct points $`v,(t,f(t)),(\tau(t),f(\tau(t)))`$ are collinear, a contradiction. Countably many local charts cover $`\Gamma^*`$.

For a regular nonlinear real-analytic arc, curvature is a nonzero real-analytic function except at isolated parameter values. Its zero set is countable and has zero arc length, so the first result applies to the rest of the arc. The Borel hypothesis is used to obtain a density point. This argument does not control $`C^1`$ arcs without defined curvature, or $`C^2`$ arcs with curvature zero on a positive-length set.

Dijkstra, Kunen, and van Mill prove the circle case by a related tangent-line and density argument in [Proposition 2.10 of their paper](https://staff.fnwi.uva.nl/j.vanmill/papers/papers1998/kunen.pdf). The local graph proof above needs no assumption that the arc lies on a conic.

## A graph obstruction

We use the following elementary fact in the chord arguments.

**Lemma.** A two-point set cannot contain the points $`(t,g(t))`$ for a comeager set of $`t`$ in a nondegenerate compact interval, where $`g`$ is continuous.

**Proof.** The graph of $`g`$ has no affine subinterval, since a comeager set of parameters on one would give three collinear points in the two-point set. After replacing $`g`$ by $`-g`$ if needed, the graph rises strictly above its endpoint chord somewhere. For every slope $`s`$ in a small interval about that chord slope, all maximizers of $`g(t)-st`$ are interior. At all but countably many of these slopes the maximizer is unique. Indeed, for two different slopes the maximizing sets are ordered in opposite directions, so the open intervals between their extreme maximizers are disjoint.

Choose a slope with unique maximizer $`t_*`$. Let $`q=(q_1,q_2)`$ be the other point of the two-point set on the supporting line through $`(t_*,g(t_*))`$ of slope $`s`$. Then $`q_1\ne t_*`$, and near $`t_*`$ the continuous function

```math
h(t)=\frac{g(t)-q_2}{t-q_1}
```
has a strict local extremum with value $`s`$. It is constant on no interval, since a comeager trace on such an interval would again give three collinear points. The ranges on two small intervals on opposite sides of $`t_*`$ therefore contain a common nonempty open interval.

Let $`G_n`$ be dense open sets whose intersection is contained in the comeager parameter set. Inductively choose nested closed intervals on the two sides, with each stage inside $`G_n`$, and nested image intervals of $`h`$ with diameters tending to zero. At each stage, continuity and the fact that $`h`$ is nowhere locally constant let us shrink the two parameter intervals so their images still contain a common open interval. The limiting parameters are distinct, both belong to every $`G_n`$, and have the same $`h`$-value. Their graph points and $`q`$ are three distinct collinear points, a contradiction. Davies proves directly that a two-point set cannot contain a dense $`G_\delta`$ subset of an arc ([thesis, §2.1, Proposition 2.5](https://ora.ox.ac.uk/objects/uuid%3A6aaa0726-062a-428c-8dbe-03754c4d5448/files/rrj430538h)). Every comeager subset of an interval contains a dense $`G_\delta`$ subset, so the graph lemma is an immediate corollary of Davies's result.

## Chord lengths on line space

For each affine line $`L`$, let $`P(L)=X\cap L`$, viewed as an unordered pair with the Hausdorff metric, and set

```math
d_X(L)=\operatorname{diam}P(L)>0.
```

**Theorem.** For any two-point set, $`P`$ is nowhere continuous. If $`X`$ is Borel, every nonempty open family $`W`$ of lines contains lines of arbitrarily small chord length. Consequently, $`d_X`$ is nowhere continuous and is not lower semicontinuous at any line. In every nonempty open $`W`$, at least one set $`\{L\in W:d_X(L)>1/n\}`$ is not relatively $`F_\sigma`$, so $`d_X`$ is not Baire class one on $`W`$.

**Proof.** Suppose $`d_X(L)\ge\varepsilon>0`$ throughout a nonempty open family $`W`$. Rotate coordinates so a central line of $`W`$ is vertical and use the local line chart $`u=av+b`$. For every point of the strip over a small interval of vertical lines, choose an open ball $`B`$ of diameter less than $`\varepsilon`$ and $`\eta>0`$ so all lines $`u=av+b`$ through points of $`B`$ with $`|a|<\eta`$ lie in $`W`$. If $`(u,v),(u',v')\in X\cap B`$ and $`|v-v'|>\eta^{-1}|u-u'|`$, their joining line has $`|a|<\eta`$. It would be a line in $`W`$ whose two $`X`$-points are closer than $`\varepsilon`$, impossible. Hence $`X\cap B`$ lies on a Lipschitz graph over the $`u`$ coordinate. Extend that graph to a continuous function on the real line.

If $`P`$ were continuous at any line, its chord length would be bounded below in a neighborhood of that line. Apply the preceding local graph construction around one endpoint. Continuity implies that every nearby parallel line has an endpoint in this ball. Thus $`X`$ contains a full continuous graph on an interval, contradicting the graph lemma. This proves that $`P`$ is nowhere continuous, without a definability assumption. It is another direct consequence of Davies's dense-$`G_\delta`$-arc theorem: continuity at one line would give a full continuous graph arc contained in $`X`$ in a neighborhood of that line. The Borel hypothesis is used for the separate short-chord conclusion.

Now assume $`X`$ is Borel. Cover the strip of vertical lines over the chosen interval by countably many of the balls $`B`$ above. For each ball let

```math
A_B=\{t:(t,g_B(t))\in X\cap B\},
```
where $`g_B`$ is its Lipschitz graph. These are Borel sets and cover the interval, because each vertical line meets $`X`$. One is nonmeager and is therefore comeager on a smaller open interval. This contradicts the graph lemma. Thus every open family has arbitrarily short chords. Since each $`d_X(L)>0`$, such short chords show both failure of continuity and failure of lower semicontinuity at every line.

Each strict superlevel set has empty interior. If all sets $`\{d_X>1/n\}`$ were relatively $`F_\sigma`$ in $`W`$, they would all be meager in the Baire space $`W`$, even though their union is $`W`$. Hence one is not $`F_\sigma`$. Strict superlevel sets of a Baire class one function are $`F_\sigma`$, which gives the last assertion. These conclusions restrict line-space regularity; they do not classify Borel maps or exclude all $`G_\delta`$ point sets.
