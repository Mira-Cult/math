# Centered square-sign supports at twelve vertices and twenty edges

This extends [centered-method-limit.md](centered-method-limit.md) with the
same hypotheses: a bipartite source graph with codegrees at most two on
both sides; independent vertex types with a common law per part;
independent incidence marks with common conditional law for each type
pair; conditional centering of every nonempty activation character;
and coefficient +1 on every square coordinate-subset label. This
concerns this construction method and gives no lower bound on the unrestricted minimum-order problem.

**Theorem.** A nonempty surviving used-edge support on twelve vertices
and twenty edges has a $`6+6`$ bipartition and is one of exactly three
bipartite graphs:

1. The radial graph of the pentagonal pyramid, with degrees
   $`(5,3,3,3,3,3)`$ on each side.
2. The graph $`G_{\rm paired}`$ in (1) below, with degrees
   $`(4,4,3,3,3,3)`$ on each side.
3. The radial graph of the six-point, six-face complex with face cycles
   $`021,0542,015,123,1345,243`$ in the twelve-activation proof,
   also with degrees $`(4,4,3,3,3,3)`$ on each side.

For the first two graphs, every surviving selected-square family's
aggregate contribution is nonnegative by a reflection Gram identity.
Thus, among twelve-vertex twenty-edge supports under these hypotheses,
only the third type can furnish a negative correction. The known
activation does so conditional on its rank-layer premise. This note
does not reprove that premise or assert a general minimum-order result.

## Degree-five case

The side sizes must be $`6+6`$: the pair count
$`3n_R\le n_L(n_L-1)`$, with $`n_L\le n_R`$ and total twelve,
excludes $`5+7`$ and smaller left sides. Minimum degree is three.
Twenty edges leave excess degree two on each side, so each side has
either one degree-five vertex or two degree-four vertices.

Suppose a left vertex $`A`$ has degree five. Every other left vertex
has degree three and intersects $`N(A)`$ in exactly two vertices:
the intersection has size at least $`5+3-6=2`$, and codegrees are at
most two. All five other left vertices therefore meet the one right
vertex $`z\notin N(A)`$, which has degree five. The graph induced by
the five remaining left and right vertices is 2-regular. A four-cycle
component there would give two left vertices three common right
neighbors after adding $`z`$. The only 2-regular bipartite graph on
$`5+5`$ vertices without a four-cycle component is $`C_{10}`$.
Hence this is uniquely the pentagonal-pyramid radial graph: $`A`$
is the hub, $`z`$ the outer face, and the $`C_{10}`$ alternates rim
points and triangular faces. Every incidence belongs to exactly two
squares and the square-neighbor graph is connected, so all ten
squares must be selected.

Reflect the pentagon through rim point $`r_0`$, hub $`A`$, outer
face $`z`$, and opposite triangular face $`t_2`$. The fixed set has
only the edges $`r_0z,At_2`$ and no square. The squares for spoke
$`Ar_0`$ and opposite rim edge $`r_2r_3`$ are crossing and fixed
setwise; the other eight squares form four reflected pairs. Fixing
the crossing labels, fixed-vertex types, and fixed-edge marks makes
the two half sums identical. The all-square correction is an
expectation of squares.

## Two degree-four vertices per side

Let the high-degree left vertices be $`A,B`$. Since each has four
neighbors among six right vertices, their common neighborhood $`I`$
has at least two elements; the codegree bound makes it exactly two.
Write $`U=N(A)\setminus I`$ and $`V=N(B)\setminus I`$, also
two-element sets. These partition the right side. A low-degree
left row has three neighbors and intersects $`A,B`$ in at most two
each. Its neighbor set is precisely one of:

* $`T(i,u,v)=\{i,u,v\}`$, with $`i\in I,u\in U,v\in V`$;
* $`X(v)=U\cup\{v\}`$, with $`v\in V`$;
* $`Y(u)=\{u\}\cup V`$, with $`u\in U`$.

Let $`h`$ be the number of degree-four right vertices in $`I`$.
Each vertex of $`I`$ is already adjacent to $`A,B`$, so exactly
$`2+h`$ of the four low rows are of type $`T`$.

**Case $`h=2`$.** All four low rows are $`T`$-rows and
$`I=\{i_0,i_1\}`$ contains both high right vertices. Every right
vertex needs exactly two low-row neighbors. The right codegree bound
on pairs $`(i,u)`$ and $`(i,v)`$ forces the two $`T`$-rows containing
each $`i`$ to use both $`U`$-values and both $`V`$-values. They form
a matching between $`U`$ and $`V`$ for each $`i`$. If those two
matchings differed, a low-row edge to its $`U`$-value would belong
to only its square with $`A`$: the other low row at that $`U`$-value
would share neither its $`I`$- nor its $`V`$-value. Thus the
matchings agree. Up to labels the rows are

```math
\begin{array}{c|c}
A&I\cup U\\
B&I\cup V\\
C&\{i_0,u_0,v_0\}\\
D&\{i_1,u_0,v_0\}\\
E&\{i_0,u_1,v_1\}\\
F&\{i_1,u_1,v_1\}.
\end{array}                                                   \tag{1}
```

Call this graph $`G_{\rm paired}`$. Its eleven squares consist of
central square $`c=(A,B;i_0,i_1)`$ and two five-square lobes:
the $`C,D,u_0,v_0`$ lobe and the $`E,F,u_1,v_1`$ lobe.
Every noncentral edge belongs to two squares within one lobe,
so selecting any square there forces the whole lobe. The four
central-square edges belong once to each of $`c,L_0,L_1`$.
Consequently the only nonempty surviving square families select
at least two of these three components. They are two cube supports
$`(c+L_0,c+L_1)`$, the ten outer squares $`L_0+L_1`$, and all
eleven squares $`c+L_0+L_1`$.

Reflect $`G_{\rm paired}`$ by swapping $`i_0\leftrightarrow i_1`$,
$`C\leftrightarrow D`$, and $`E\leftrightarrow F`$, fixing
$`A,B,u_0,u_1,v_0,v_1`$. There are no edges between the open
halves. The fixed subgraph is a forest with edges
$`Au_0,Au_1,Bv_0,Bv_1`$ and contains no square. Each lobe is
reflection-invariant: its low-row square is crossing, and its
other four squares form two reflected pairs. The central square
is crossing. For **each** of the four surviving families, fix
the crossing labels (empty on an unselected crossing square),
the fixed types, and the fixed-edge marks. The remaining two
half sums agree, so each selected-family aggregate is an
expectation of a real square. All four are nonnegative.

**Case $`h=1`$.** By exchanging $`A,B`$, assume the other high right
vertex lies in $`U`$. There are three $`T`$-rows and one non-$`T`$
row. Column sums force that row to be $`X(v)`$, rather than
$`Y(u)`$. The chosen $`v\in V`$ has only one other low-row
neighbor besides $`X`$; call it $`T`$. The edge $`Xv`$ has no
square with $`A`$, only one common neighbor with $`B`$, and
at most one square through $`T`$, since $`T`$ uses only one
element of $`U`$. It belongs to at most one square, a
contradiction.

**Case $`h=0`$.** Both high right vertices lie in $`U\cup V`$.
If both lie in $`U`$, column sums force both non-$`T`$ rows
to be $`X`$-rows; then the two columns of $`U`$ co-occur in
$`A`$ and both $`X`$-rows, violating the right codegree bound.
The symmetric case with both high vertices in $`V`$ is excluded.
Hence one high right vertex is $`u_0\in U`$, the other
$`v_0\in V`$. There are two $`T`$-rows, one $`X(v_x)`$, and
one $`Y(u_y)`$. If $`v_x=v_1`$, the edge $`Xv_1`$ belongs to
at most one square, through $`Y`$; similarly $`u_y=u_1`$
would leave $`Yu_1`$ in at most one square. Thus
$`X=U\cup\{v_0\}`$, $`Y=\{u_0\}\cup V`$.
Column degrees force the $`T`$-rows to use different
$`I`$-, $`U`$-, and $`V`$-values. Since $`u_0,v_0`$ already
co-occur in $`X,Y`$, the right codegree bound forbids pairing
them in a $`T`$-row. Up to swapping $`I`$, the unique rows are

```math
\begin{array}{c|c}
A&I\cup U\\
B&I\cup V\\
X&U\cup\{v_0\}\\
Y&\{u_0\}\cup V\\
T_0&\{i_0,u_0,v_1\}\\
T_1&\{i_1,u_1,v_0\}.
\end{array}                                                   \tag{2}
```

These are the twelve-activation source graph under
$`A=x_2,B=x_1,X=x_4,Y=x_5,T_0=x_0,T_1=x_3`$ and
$`i_0=021,i_1=123,u_0=0542,u_1=243,v_0=1345,v_1=015`$.
Each incidence belongs to exactly two of its ten squares.
The square-neighbor graph is connected, so every nonempty
survivor selects all ten squares.
