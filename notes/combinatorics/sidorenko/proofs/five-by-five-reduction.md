# Two candidates on ten vertices

This reduction for [the minimum-order question](../README.md#exact-minimum)
uses the [side-four theorem](side-four-sidorenko.md) and
[block-tree criterion](block-tree-sidorenko.md) as mathematical inputs.

**Proposition.** Every finite simple bipartite graph on at most ten
vertices is Sidorenko, with two possible exceptions up to isomorphism.
They are $`H_0=K_{5,5}\setminus C_{10}`$ and $`H_0`$ with one rung deleted.
A rung is an edge lying in two squares. In particular the
lexicographic minimum is at least $`(10,14)`$. Neither exception
is decided here.

## Reductions and finite check

By [CR21, Theorem 3.1](../REFERENCES.md) it suffices to work
with bounded nonnegative biregular kernels $`W`$ on a product of two
probability spaces, scaled to degree one on both sides. Zero mean is
immediate. We may take $`W`$ bounded away from zero by replacing it
with $`(1-\eta)W+\eta`$ and taking $`\eta\downarrow0`$.

The side-four theorem covers orders at most nine and all ten-vertex
bipartitions except $`5+5`$. Disconnected graphs reduce to their
components by multiplication. Integrating an isolated vertex or a
leaf deletes it without cost. A vertex of degree five in the $`5+5`$
case is covered by the universal-vertex assertion in the side-four
note. Thus consider only connected graphs on $`5+5`$ vertices with
all degrees between two and four.

Number the left vertices $`0,1,2,3,4`$. List the neighborhoods of the
right vertices $`5,6,7,8,9`$ in that order, so $`024`$ denotes
$`\{0,2,4\}`$. The [checker](../code/verify_five_by_five.py)
uses the following procedure.

1. Represent subsets by bit masks, with bit $`i`$ for point $`i`$.
   Generate nondecreasing lists of five masks of weights two through
   four, permitting repetitions. Check the other side by transposing.
   Mark every sorted image under all permutations of the five bits,
   both before and after transposition, to skip equivalent lists.
   These operations account for independent permutations on both
   sides and exchange of sides. To check connectivity start from
   point zero and repeatedly adjoin each mask meeting the points
   reached. Five passes suffice since there are five points and every
   right vertex has a neighbor.
2. Try the block-tree criterion on either side with every nonempty
   choice of $`Z`$. Check its incidence inequality (1). Grow a tree on
   $`Z`$ from one point by adding an edge to a new point, preferring
   largest weight, where weight counts neighborhoods containing both
   ends. Accept only if the total weight is
   $`\sum_j\max(0,|N(j)\cap Z|-1)`$. Each neighborhood contributes
   the number of edges induced in a tree on its intersection with $`Z`$,
   at most the corresponding summand, with equality for a nonempty
   intersection exactly when that intersection is connected. No
   optimality claim for the search is needed.
3. Try the eight products of disjoint transpositions in the checker.
   Test that the permutation preserves the edge set. Split the moved
   vertices into the smaller members of all pairs and the larger
   members. Check that no edge runs between these halves and that
   the fixed vertices induce a forest by repeated removal of vertices
   of degree at most one. These tests certify a
   [reflection with forest boundary](smaller-reflection.md).
   Each half with its boundary has at most four points on one side.
   The side-four theorem and the weighted Cauchy–Schwarz inequality
   in the reflection argument give the desired lower bound.

Run `python3 -B code/verify_five_by_five.py` from this problem's
directory. On Python 3.13.5 the counts after degree filtering and
symmetry, connectivity, block trees, and reflections were respectively
316, 311, 15, 5. The remaining lists were

~~~text
01 02 013 124 234
01 02 13 124 034
01 023 123 024 134
01 23 024 124 034
012 013 024 134 234
~~~

This computation checks the patterns. Their analytic justification
and the next three cases require the arguments here and in the cited notes.

## Two chains of trees

For the first and fourth lists respectively use these sequences of
vertex sets, called bags, with each digit denoting one vertex.

| List | First bag | Middle bag | Last bag |
|---|---|---|---|
| First | `23479` | `124578` | `02567` |
| Fourth | `01579` | `134789` | `23678` |

The first and fourth neighborhood lists give strongly
tree-decomposable graphs: each bag is a tree, and the overlap
subtrees match with their shared labels fixed. Their Sidorenko
inequalities are already covered by
[Coregliano--Razborov, Definition 2.2](https://arxiv.org/pdf/2108.06599v2#page=8)
and [Theorem 3.5](https://arxiv.org/pdf/2108.06599v2#page=9),
which includes strong tree decompositions as the empty-core case.
The explicit bags below certify how these two cases occur in the
finite census.

Each bag induces a tree. They cover all edges and vertices, and any
vertex in both end bags is in the middle bag. For either overlap of
adjacent bags the two minimal subtrees joining the overlap are
isomorphic fixing the shared labels. In the first row the overlaps
are `247` and `257`, in the second `179` and `378`.
In each case the joining tree has a center joined directly to two
overlap vertices and by a two-edge path to the third. The latter
vertex is respectively $`7,2,1,3`$.

On each bag the product of the edge factors is a probability density
by leaf integration. Its marginal on an overlap is the same from
either bag by pruning to the joining subtrees. Divide the product of
the three densities by the two common marginal densities. This gives
a probability density $`P`$ with the specified bag marginals, as one
checks by integrating from the ends towards any chosen bag.
No overlap contains an edge. Thus the quotient of the full edge
product by $`P`$ is the product of the two marginal densities.
Jensen gives $`\log t(H,W)\ge\sum_p\int p\log p\ge0`$, with $`p`$
ranging over these two densities relative to their product base measures.

## A six-cycle with two paths

In the second list start with the cycle `0-5-1-8-4-9-0`. The remaining
edges form paths `0-6-2-8` and `1-7-3-9` joining opposite pairs.
Let $`P(x,y)`$ be the density of a three-edge path with its endpoints
fixed. It has integral one. Then $`c=t(C_6,W)=\int P^2\ge1`$.
Under the probability law with density given by the cycle product
divided by $`c`$, each opposite pair has marginal density $`P^2/c`$.
Each added path contributes a factor $`P`$ at its pair. Its expected
logarithm under this law is

```math
\int (P^2/c)\log P
   =\tfrac12\log c+\tfrac12\int (P^2/c)\log(P^2/c)
   \ge\tfrac12\log c.
```

Jensen therefore gives $`t(H,W)\ge c^2\ge1`$.

## The two remaining lists

The fifth list has bipartite complement a single ten-cycle. Adding
the edge $`4`$–$`5`$ to the third list also gives a graph whose bipartite
complement is a ten-cycle. The added edge lies in exactly two squares,
using respectively the other right vertices $`8`$ and $`9`$. In the model
of [the problem](../README.md#the-two-questions), the neighbors of each left
point are three consecutive right points modulo five. Precisely the
middle edge of each such triple belongs to two squares, and cyclic
shifts act transitively on those edges. This identifies the two
possible exceptions and proves the reduction.
