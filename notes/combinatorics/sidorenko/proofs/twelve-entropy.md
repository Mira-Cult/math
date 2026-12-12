# An entropy certificate for singular configurations on twelve vertices

We prove the singular estimate needed for the
[twelve-vertex activation argument](twelve-activation.md) for
[the minimum-order question](../README.md#exact-minimum). It holds simultaneously
for every choice of active incidences, with no need to count the
common centers of four given points.

Let $`H`$ be the graph on $`V=\{0,\ldots,11\}`$ whose last six vertices
have neighborhoods, in order,

```math
021,\quad 0542,\quad 015,\quad 123,\quad 1345,\quad 243 .
```

A *neighbor pair* is a pair of distinct vertices with a common
neighbor in $`H`$. We include pairs on **both** sides, even if no
incident edges are active. Write $`N(v)`$ for the full neighborhood.

Let $`q`$ tend to infinity through odd primes, and fix a sufficiently
large even $`D=2r`$. In a symplectic space of dimension $`2D`$ over
$`\mathbb F_q`$, sample independent uniform Lagrangians $`(L_v)_{v\in V}`$
and set

```math
\pi=\Pr(\dim(L_0\cap L_1)=r),\qquad
 J(L,L')=\pi^{-1}{\bf1}_{\dim(L\cap L')=r}.
```

For $`A\subseteq E(H)`$ use the **unnormalized** measure obtained
by weighting these independent samples by
$`\prod_{ij\in A}J(L_i,L_j)`$.

**Theorem.** This measure has total mass $`O_D(1)`$. The mass where
some neighbor pair intersects in positive dimension is
$`O_D(q^{-1/400})`$. Both conclusions hold uniformly in $`A`$.
For the normalized matrix rank and determinant-sign kernels of
the activation argument the same estimates hold with singular
differences in place of positive intersections.

**Further consequence.** Restrict the marginal on any three distinct
vertices to triples with all three intersections zero. It has
density $`O_D(1)`$ relative to three independent uniform Lagrangians.
There is an analogous assertion for the signed rank layers on the
symmetric matrix chart, restricted to nonsingular differences.
These assertions apply to the unnormalized measures and make no
assertion about the density at singular triples.

We use the local geometry from [OAI26](../REFERENCES.md), §§5–7.
All equation numbers beginning with a section number below are from
that source. The new global step uses conditional mutual information
for nonadjacent vertices. Combining these inequalities makes it
possible to use the local bounds on stars with two or three leaves,
even at a vertex of degree four.

## A linear identity

For a set function $`F`$ with $`F(\varnothing)=F(\{v\})=0`$ use the sum

```math
B(F)=\sum_{v\in V}\ \sum_{p\in\binom{N(v)}2} F(p).
```

Here and below a pair is an unordered two-element set, and the sum
counts it once for **each** common neighbor. Abbreviate unions with
singletons by juxtaposition. The three types of expressions used are

```math
\begin{aligned}
 C(S;i,j)&=F(Sij)+F(S)-F(Si)-F(Sj),\\
 P(v;U)&=3F(Uv)-2F(U),\\
 T(v;U)&=6F(Uv)-3F(U)-\sum_{p\in\binom U2}F(p).
\end{aligned}
```

In $`C`$, $`i,j`$ are distinct nonadjacent vertices outside $`S`$.
In $`P,T`$, $`U\subseteq N(v)`$ has size two, three respectively.

**Certificate.** There is a nonnegative linear combination of
$`C,P,T`$ equal to

```math
10710 F(V)-35 B(F),                         \tag{1}
```

with total weight $`10360`$ on $`T`$.

The [integer certificate](../code/verify_twelve_entropy.py) supplies
the combination. Each row gives the expression type and a positive
integer multiplier. The remaining entries are $`S,i,j`$ for $`C`$,
with $`S`$ a hexadecimal bit mask (bit $`i`$ names vertex $`i`$), or
$`v`$ followed by the elements of $`U`$ for the two star types.
Average each indicated expression over the identity, the reversal,
the duality and their composition, as explicitly permuted in the
certificate. All four preserve the graph. No invariance of $`F`$ is
required. For example the five $`T`$ expressions before averaging are

| $`v`$ | $`U`$ | weight |
|---|---|---:|
| 0 | 6,7,8 | 1610 |
| 1 | 6,8,10 | 1610 |
| 1 | 6,9,10 | 350 |
| 1 | 8,9,10 | 1610 |
| 4 | 7,10,11 | 5180 |

To check (1), start a zero array on subsets. For each permuted row
add the multiplier times the coefficients above at the indicated
subsets. Ignoring the empty set and singletons leaves $`4\cdot10710`$
at $`V`$, $`-4\cdot35`$ times the number of common neighbors at each
pair, and zero elsewhere. The checker implements these additions,
including the hypotheses on each row. There are 308 rows of type
$`C`$, two of type $`P`$ and the five above. This certificate was found
by searching numerically for a lower bound on $`F(V)`$ with
$`B(F)=1`$ in the cone where all three expression types are nonnegative.
Only the integer identity is used below.

## A uniform local estimate

Put $`b(h)=h(h+1)/2`$. For two or three fixed leaves $`U`$ let
$`h_p`$ denote the intersection dimension for the pair $`p`$.
For a triple also record the common intersection dimension $`c`$, and
put

```math
K=(D+1)c+\sum_{p\in\binom U2} b(h_p-c).
```

The cost of this triple profile under the independent law is at
least $`K`$ in the sense that its probability is $`O_D(q^{-K})`$,
by [OAI26, Proposition 5.3](../REFERENCES.md). For a pair the
probability is $`\asymp_D q^{-b(h_p)}`$ by Lemma 5.1 there.

For any choice of active spokes, let $`g`$ be a pointwise upper
exponent for the integral of their $`J`$ factors over one independent
uniform center, with an implicit constant depending on $`D`$. On
the profiles used below the required extension is possible. For
two leaves we may take

```math
g\le b(\lfloor h/2\rfloor)\le b(h)/3          \tag{2}
```

by [OAI26, Lemma 6.4](../REFERENCES.md), where $`h`$ is their pair
dimension. The last inequality follows by considering even and odd
$`h`$ separately.

For three leaves we claim that, for all sufficiently large even
$`D`$, one may take

```math
S_{\mathrm{loc}}=\frac K2-\frac16\sum_{p\in\binom U2} b(h_p)-g
             \ \ge\ -\frac{1}{10000}\sum_{p\in\binom U2} b(h_p).
                                                               \tag{3}
```

This is a local consequence of the same source. We give the
argument because the slack $`S_{\mathrm{loc}}`$ need not be nonnegative.

When at most two spokes are active, [OAI26, Lemma 7.2](../REFERENCES.md)
gives $`S_{\mathrm{loc}}\ge0`$. Otherwise use the exponent from Proposition 6.3
there, equation (6.17). For $`M=\max_p h_p`$ the local estimate
(7.13) and Lemma 7.3 give $`S_{\mathrm{loc}}\ge-3M/2`$. The use of $`M`$ here can
be local, since the proof of (7.13) only bounds the parameters
of the current triple. If $`M\ge30000`$ this implies (3) by
$`b(M)\ge M^2/2`$.

If $`M<30000`$, use (7.16) on the single maximizing tuple. In that
notation,

```math
S_{\mathrm{loc}}=\tfrac12(c-u+v)(D-c)+R .
```

Here $`0\le u\le c`$, $`v\ge0`$ and all parameters are integers.
The remainder $`R`$ in (7.16) is a fixed polynomial in
$`c,\delta,p_\ell,t_\ell,v`$, with the sums understood as in that
equation. All these arguments have absolute value at most $`M`$ by
(6.18) and the bounds before (7.13). Consequently if $`c-u+v>0`$,
the slack is positive for all sufficiently large $`D`$, uniformly
over these tuples. Otherwise $`u=c`$, $`v=0`$, $`\delta=c`$. With
$`n_\ell=2p_\ell-t_\ell`$, equation (7.17) becomes

```math
S_{\mathrm{loc}}=\frac{3c(c-1)}4+
        \frac16\sum_{\ell=1}^3
               \big(n_\ell^2+(c-1)n_\ell+3cp_\ell\big).
```

For $`c\ge1`$ completing the squares gives the lower bound
$`(c-1)(5c+1)/8`$. For $`c=0`$ use $`n_\ell(n_\ell-1)\ge0`$.
This proves (3). No global decomposition of the graph into
triangles is invoked.

## Entropy of an intersection profile

Fix $`A`$. Partition the assignments satisfying
$`\dim(L_i\cap L_j)=r`$ on every active edge by the dimensions $`h_p`$
of all neighbor pairs, and the common dimensions $`c`$ of every
triple of leaves with a common neighbor. There are boundedly many
profiles at fixed $`D`$. On any nonempty cell use the uniform law
of its assignments and write $`H_q`$ for entropy to base $`q`$ in this
law. Let $`\mathcal L`$ be the set of Lagrangians, $`a=-\log_q\pi`$
and define

```math
F(S)= |S|\log_q|\mathcal L|-H_q(L_S)
                 -a\,|A\cap E(H[S])| .                       \tag{4}
```

The empty set gives zero. Every one-vertex marginal is uniform,
since the cell is invariant under the simultaneous symplectic
group action, transitive on Lagrangians. Thus all hypotheses of
the identity hold. Also $`q^{-F(V)}`$ is exactly the mass of the
cell in the weighted measure.

All subsequent $`O_D(1/\log q)`$ errors are uniform over nonempty
cells. For any neighbor pair $`p`$, the ordered pair marginal is
uniform among pairs with the specified intersection dimension,
by pair transitivity in [OAI26, Lemma 5.1](../REFERENCES.md).
The vertices of $`p`$ lie on the same side. Therefore

```math
F(p)=b(h_p)+O_D(1/\log q).
```

For any triple of leaves $`U`$ as in (3),
$`F(U)\ge K-O_D(1/\log q)`$ by the triple probability bound and
the entropy upper bound by the logarithm of the support size.

For $`C(S;i,j)`$ the cardinality terms cancel. The edge terms
cancel too, since $`ij`$ is absent. This leaves the conditional
mutual information of $`L_i,L_j`$ given $`L_S`$, hence $`C\ge0`$.
Equivalently this is the expected relative entropy of the joint
conditional law with respect to the product of its marginals.

For a star with center $`v`$ and leaves $`U`$ write $`l`$ for its
number of active spokes. Conditional on any realized tuple of
leaves, the number of possible centers in the cell is at most

```math
O_D\big(|\mathcal L|\,\pi^l q^g\big).
```

Indeed, the integral defining $`g`$ counts all centers satisfying
the active spokes, with the normalizing factor
$`|\mathcal L|^{-1}\pi^{-l}`$. Extra constraints can only shrink
the support. The entropy chain rule now gives

```math
F(Uv)-F(U)=\log_q|\mathcal L|-H_q(L_v\mid L_U)-al
                   \ge -g-O_D(1/\log q).                     \tag{5}
```

For two leaves, $`P=F(U)+3(F(Uv)-F(U))`$ is bounded below by
$`-O_D(1/\log q)`$ by (2). For three, (3) and (5) give

```math
\begin{aligned}
 T&\ge 3K-6g-\sum_{p\in\binom U2} b(h_p)-O_D(1/\log q)\\
  &\ge -\frac{6}{10000}\sum_{p\in\binom U2} b(h_p)-O_D(1/\log q).
\end{aligned}
```

Put $`B_0=\sum_{v\in V}\sum_{p\in\binom{N(v)}2} b(h_p)`$.
Each individual triple sum is at most $`B_0`$, and
$`B(F)=B_0+O_D(1/\log q)`$. Thus (1) yields

```math
F(V)\ge\frac{35-6\cdot10360/10000}{10710}\,B_0-O_D(1/\log q)
             \ge \frac{B_0}{400}-O_D(1/\log q).
```

On a cell with any nonzero $`h_p`$ we have $`B_0\ge1`$.
Summing $`q^{-F(V)}`$ over the finitely many cells proves both
mass assertions for the Lagrangian model.

## Marginals and passage to the chart

The weighted measure is symplectically invariant. A marginal on
three ordered vertices is therefore constant in density on every
ordered orbit. For a triple with all pairwise intersections zero,
$`K=0`$. Every such orbit has probability bounded below by a positive
constant depending only on $`D`$ under the independent law, by
[OAI26, Proposition 5.3](../REFERENCES.md). The total mass bound
therefore gives the claimed density bound on this locus.

For the matrix assertions use the chart of graphs of symmetric
matrices. The intersection dimension is the nullity of the
difference. As in [OAI26, Lemma 5.2](../REFERENCES.md), restricting
to this chart costs a factor $`\beta_D^{-12}`$ with
$`\beta_D=1+O_D(q^{-1})`$ by (5.12).
Dropping each sign condition costs the ratio of the rank-layer
normalizations, bounded by (5.14).
For a marginal test on three
matrices, extend any nonnegative test by zero off their chart
before dropping the chart indicators at the other vertices. The
independent Lagrangian integral of the extended test is $`\beta_D^3`$
times the independent matrix integral. This transfers the marginal
bound and completes the proof. $`\square`$

The finite calculation certifies (1). The local estimates and the
entropy argument are mathematical inputs separate from that
calculation. The determinant-sign limit on the transverse locus is
established in the separate [transverse proof](twelve-transverse.md).
