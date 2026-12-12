# A small-order limitation of centered square-sign expansions

This note concerns the construction method of the twelve-vertex
activation argument. It gives no lower bound on the unrestricted minimum-order problem. The ambient
source graph $`H`$ is finite, simple, bipartite, and has codegrees
at most two on both sides.

**Method hypothesis.** The construction kernel $`W\ge0`$ has mean
one and base term $`1`$. Source vertices draw independent types,
with a common law on each bipartition class; conditional on their
endpoint types, source incidences draw independent marks from the
same law $`P_{ab}`$ for a given type pair $`(a,b)`$. At each
incidence its activation law supplies functions
$`\varphi_\alpha=1_{\{\alpha\subseteq S\}}\prod_{\gamma\in\alpha}\xi_\gamma`$
for coordinate subsets $`\alpha`$, with the **full centering**
condition, for every endpoint-type pair,

```math
\mathbb E(\varphi_\alpha\mid T_u,T_v)=0
                    \quad(\alpha\ne\varnothing).       \tag{0}
```

The square factor for each independent coordinate is
$`1+\prod_{e\in\square}\xi_e`$, so every coordinate-subset
label of a geometric square has coefficient $`+1`$. If only one
of the distinct squares
through a source incidence has a nonempty label, its moment is
exactly (0) and vanishes. Consequently a selected square family
survives only if each edge in its union belongs to at least two
**distinct geometric** selected squares. This is stronger than
centering each individual coordinate sign; singleton coordinate
centering alone would allow a square to be repeated in two
correlated coordinates. The actual activation law in the
twelve-vertex argument satisfies (0).

**Theorem.** Any nonempty surviving used-edge graph $`K`$ on
at most eleven vertices is one of:

* the cube $`Q_3`$, on $`4+4`$ vertices with 12 edges;
* the radial graph of the four-rim wheel/square pyramid, on
  $`5+5`$ vertices with 16 edges;
* the radial graph of the triangular bipyramid, on $`5+6`$
  vertices with 18 edges.

There is no surviving $`K`$ on twelve vertices with at most
nineteen edges. The aggregate full-support correction on each
listed graph is nonnegative for every actual nonnegative
mean-one construction kernel. This is a limitation of the
specified method, not a lower bound on the minimum-order question.

## Parity and degree

Each edge $`uv`$ of $`K`$ belongs to at least two squares. Fix
another neighbor $`v'`$ of $`u`$. At most one fourth vertex
completes the length-two path $`v,u,v'`$ to a square, since otherwise $`v,v'`$
would have at least three common neighbors. Thus the number
$`s(uv)`$ of squares through the edge obeys

```math
2\le s(uv)\le\min\{d_K(u)-1,d_K(v)-1\}.             \tag{1}
```

Hence $`\delta(K)\ge3`$. Write the side sizes as
$`n_L\le n_R`$. Counting left pairs through right vertices,

```math
3n_R\le\sum_{y\in R}\binom{d_K(y)}2
       \le2\binom{n_L}2=n_L(n_L-1),                \tag{2}
```

and symmetrically with $`L,R`$ exchanged. This forces
$`n_L\ge4`$. For $`n_L=4`$, it forces $`n_R=4`$.
At total size at most eleven the other possibilities are
$`5+5`$ and $`5+6`$. At size twelve, only $`6+6`$
remains because $`3\cdot7>5\cdot4`$.

## The three small graphs

**Four by four.** Every degree is at least three. A degree-four
vertex would have three common neighbors with every other
vertex on its side. Thus all degrees are three, the complement
in $`K_{4,4}`$ is a perfect matching, and $`K=Q_3`$.

**Five by five.** The right side of (2) is twenty. Five
degree-three right vertices contribute fifteen; changing one
to degree four adds three and changing one to degree five adds
seven. Thus each side has either all degrees three or exactly
one degree-four vertex; equality of edge counts makes the two
sides choose the same case.

In the cubic case the complement in $`K_{5,5}`$ is a 2-regular
bipartite graph, either $`C_{10}`$ or $`C_4\sqcup C_6`$.
The latter makes two left vertices miss the same two right
vertices, hence have codegree three in $`K`$. For the
$`C_{10}`$ complement, five left pairs have codegree two and
the other five have codegree one. Consequently $`K`$ has only
five squares, giving twenty edge-square incidences. Its fifteen
edges cannot each lie in two squares.

In the degree-four case, the complement has one degree-one
and four degree-two vertices on each side. The two degree-one
vertices are adjacent in the complement: otherwise the
degree-one left vertex and an ordinary left vertex miss a
union of only two right vertices, giving codegree three in
$`K`$. On the remaining $`4+4`$ vertices the complement is
2-regular. A $`C_4`$ component again creates codegree three,
so this remainder is $`C_8`$. Thus

```math
K=K_{5,5}\setminus(K_2\sqcup C_8),
```

the four-rim wheel radial graph.

**Five by six.** Six degree-three right vertices already
contribute eighteen to the middle sum of (2). Any degree-four
right vertex would bring this to at least twenty-one. Hence
all right degrees are three and $`e(K)=18`$. The left degrees
sum to eighteen and are at least three. A degree-six left
vertex violates the codegree bound with every other left
vertex. A degree-five left vertex forces a degree-four one,
and they share at least three of the six right neighbors.
Thus the left multiset is $`4,4,4,3,3`$.

Each degree-four left vertex has eight pair co-occurrences:
its four right neighbors each contain two further left
vertices. This is the maximum $`2\cdot4`$, so it shares
exactly two right neighbors with each other left vertex.
A degree-three left vertex has six co-occurrences, exhausted
by its three degree-four partners. The two degree-three
vertices therefore have codegree zero. Every right vertex
contains exactly one of them and two degree-four vertices.
Each pair of high vertices occurs twice, once with each low
vertex; it cannot occur twice with the same low vertex,
because two right vertices would then have codegree three.
These are exactly the six triangular faces of a triangular
bipyramid.

The finite square counts are as follows:

| Graph | Vertices | Edges | Four-cycles | Squares per edge |
|---|---:|---:|---:|---:|
| Cube | 8 | 12 | 6 | 2 |
| Four-rim wheel radial | 10 | 16 | 8 | 2 |
| Triangular-bipyramid radial | 11 | 18 | 9 | 2 |

Direct inspection of the explicit adjacency descriptions above
gives these counts. Their edge-square adjacency graphs are connected:
two graph edges are adjacent when they lie in one square.
Equivalently, their squares are the primal edges of the
tetrahedron, square pyramid, and triangular bipyramid, and
consecutive incidence edges around each point or face share
a square. Thus any nonempty selected square family that
survives singleton cancellation must contain all squares
and all edges of its $`K`$.

## Twelve vertices with fewer than twenty edges

By (2) the sides must be $`6+6`$. Minimum degree three
requires at least eighteen edges.

With nineteen edges, each side has one degree-four vertex
and five degree-three vertices. Formula (1) makes every edge
lie in exactly two squares, except possibly the edge joining
the two degree-four vertices, if present; that edge has two
or three. Hence
$`\sum_{uv\in E(K)}s(uv)`$ is 38 or 39. It must be a
multiple of four, since each square contributes four
edge incidences. Contradiction.

With eighteen edges, $`K`$ is cubic and every edge lies in
exactly two squares. Fix a left vertex $`u`$, with right
neighbors $`v_1,v_2,v_3`$. For each pair $`v_i,v_j`$, the
two-square condition produces a unique second common left
neighbor $`u_{ij}`$. The three $`u_{ij}`$ are distinct;
otherwise $`u`$ would share all three neighbors with one
of them. Let $`w_{ij}`$ be the third right neighbor of
$`u_{ij}`$, outside $`\{v_1,v_2,v_3\}`$. The second square
through $`u_{12}v_1`$, beyond the one using $`u,v_2`$,
must use $`u_{13}`$ and $`w_{12}`$, so $`w_{12}=w_{13}`$.
Using $`u_{12}v_2`$ likewise gives $`w_{12}=w_{23}`$.
These four left and four right vertices now form
$`K_{4,4}`$ minus a matching. Their degrees are already
three, so this is an entire cube component. A $`6+6`$
graph cannot be partitioned into $`4+4`$ components.

## Positivity of each full-support correction

There is a direct Gram proof for the standard sign-model interface.
Vertex types are independent, with a common law on each bipartition
class; conditional on the endpoint types, incidence marks are
independent. The functions $`\varphi_\alpha`$ are real. This proof
uses the entire square-label sum, so it makes no sign claim about
individual terms and needs no Sidorenko inequality for $`K`$.

Each of the three graphs has a bipartition-preserving reflection
with fixed vertex set $`S`$, no edges between the exchanged open
halves, and no square wholly inside $`S`$:

* In the cube on binary triples, interchange the first two bits.
  Fixed triples have equal first two bits, while the open halves
  have first-two-bit patterns $`10`$ and $`01`$.
* In the wheel radial graph, reflect across the hub, opposite rim
  vertices $`r_0,r_2`$, and outer face. Thus
  $`S=\{h,r_0,r_2,o\}`$.
* In the triangular-bipyramid radial graph, exchange the apices
  and their incident faces, fixing the three equatorial points.

Every square meeting both open halves consists of two opposite
fixed vertices and two exchanged open vertices; it is fixed
setwise by the reflection. Every other square lies in one half
together with $`S`$ and has a distinct reflected mate. These
claims follow directly from the explicit adjacency descriptions
above. The numbers of crossing squares are respectively $`2,2,3`$,
and the numbers of mate pairs are $`2,3,3`$.

Fix a nonempty subset label $`\alpha_c`$ on each crossing square
$`c`$. Sum independently over nonempty labels on all squares in
each open half. Condition on the types of the fixed vertices and
on the marks of edges wholly inside $`S`$. An internal boundary
edge mark occurs in both reflected half factors, so conditioning
on it is essential. Every edge with an open endpoint lies in one
half; its two square-label functions are local to that half once
the crossing labels are fixed. Conditional independence and
reflection make the two half integrals the same real number
$`F_{\boldsymbol\alpha}(S,\text{boundary marks})`$. Thus

```math
C_K=\mathbb E_{S,\text{boundary marks}}
       \sum_{\boldsymbol\alpha\text{ on crossing squares},\
                         \alpha_c\ne\varnothing}
              F_{\boldsymbol\alpha}(S,\text{boundary marks})^2
       \ge0.                                                 \tag{3}
```

All labels are nonempty here: edge-square connectivity showed
that any surviving nonempty family contains every square. This
argument applies to finite sign-model distributions, and to
limits when the displayed expectations are finite.

As an independent check for an actual nonnegative mean-one
kernel, the cube is Sidorenko as a hypercube. The wheel and
triangular-bipyramid radial graphs are Sidorenko by the
biregular gluing argument in
[smaller-reflection.md](smaller-reflection.md), followed by
the Coregliano--Razborov reduction.

Fix one of these graphs $`K`$ and evaluate the **same actual**
nonnegative mean-one construction kernel $`W`$ on it. In the
centered square-sign expansion its empty term is $`1`$, and
its edge-square adjacency property makes every nonempty
surviving square family use all of $`E(K)`$. If the expansion
is exact, therefore,

```math
t(K,W)=1+C_K,\qquad C_K\ge0.       \tag{4}
```

For an asymptotic rank-layer expansion, the equality has an
$`o(1)`$ error; Sidorenko then gives
$`\liminf_{q\to\infty}C_{K,q}\ge0`$. This still excludes a
fixed negative limiting correction.
Here $`C_K`$ aggregates all coordinate selections, activation
patterns, signs, and type maps with full edge support; the
claim does not make its individual summands nonnegative.
In the ambient $`H`$ expansion, fixing a support equal to a
particular copy of $`K`$ gives the same aggregate $`C_K`$,
because unused edges supply their constant term $`1`$ and
unused vertices integrate out. Thus no such support gives a
negative aggregate.

This says nothing about noncentered kernels, other moment
expansions, graphs with larger codegrees, or a global
minimum counterexample order. In particular, $`K_{2,3}`$ has
three squares and every edge lies in two of them, so the
classification above fails immediately without the codegree
premise; this observation alone says nothing about the sign
of its total correction.
