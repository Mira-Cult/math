# Simultaneous lifts of paths on a finite forest

This is a graph lemma for the [separation proof](simultaneous.md)
in [positive-fragment membership](../README.md#positive-fragment-membership). Its bound depends on the number
of interacting paths. The [alternating chain argument](simultaneous-flat.md)
will keep that number bounded.

For a finite alphabet and a positive integer $`l`$, call a nonempty set
of length-$`l`$ words **strongly connected** if the directed graph with
these words as vertices, joining a word to another when its length-$`(l-1)`$
suffix equals the other's length-$`(l-1)`$ prefix, is strongly connected
and every vertex has a successor. The successor clause includes the
one-vertex case. For walks this definition uses the edge words.

## Projected factors of walks

Let $`H`$ be a directed graph with at most $`n\ge 1`$ vertices. Edges carry
letters of a product alphabet and $`I`$ is a nonempty set of coordinates.
In this section lengths count edges. A two-sided walk is indexed by
$`\mathbb Z`$. Put

```math
t=n^2+1,\qquad s=2(n+1)t,\qquad d(n)=2(n+2)s .
```


**Lemma.** Let $`L>2d(n)`$. Suppose a nonempty family $`\mathcal U`$ of
length-$`L`$ walks in $`H`$ has the following property in each coordinate
$`i\in I`$. The length-$`L`$ words obtained by projection to $`i`$ form a
strongly connected set. There is a subgraph $`G\subseteq H`$ satisfying
both of the following.

1. After dropping $`d(n)`$ edges at either end, each member of $`\mathcal U`$
   is a factor of a two-sided walk in $`G`$.
2. In every coordinate $`i\in I`$ and at every length $`l\ge1`$, the
   projections of the length-$`l`$ factors of the two-sided walks in
   $`G`$ form a strongly connected set.

The same subgraph works at all lengths $`l`$. In particular its choice
precedes any later pumping of the walks.

**Proof.** Call a strong component cyclic if it contains a nonempty
closed walk. On the cyclic components form a directed graph $`D_i`$ for
each $`i`$. Include edges for directed reachability in $`H`$. Also join
two components both ways if they contain nonempty closed walks of the
same length with identical $`i`$-projections. The second condition is
a cycle test on pairs of vertices with the $`i`$-labels synchronized.

Fix $`i`$. Mark a projected word of length $`t`$ if it can be read in one
cyclic component $`C`$. Assign it as its label the strong component of
$`D_i`$ containing $`C`$. This is well defined. In two walks witnessing the
same mark the sequence of vertex pairs repeats a pair, so the walks
contain nonempty closed subwalks with the same projection. More
generally **every** realization of the mark in $`H`$ visits a cyclic
component with that label. Compare the realization to a witness
inside $`C`$ and use the same vertex-pair argument. Every walk of
length $`s`$ contains a mark in projection. It changes components at most
$`n-1`$ times, so some $`t`$ consecutive edges stay in one component,
necessarily cyclic.

All marks in the projected data have the same label when $`L\ge4s`$.
To prove this, take a periodic sequence by following a closed walk
covering the projected length-$`L`$ words in their overlap graph.
Every length-$`L`$ factor of the sequence has a realization in $`H`$,
possibly a different realization for different factors. Two marks
whose starts are at distance between $`t`$ and $`L-t`$, in this order,
therefore have labels in the reachability order of $`D_i`$. Indeed
they are disjoint and fit in one realized factor.

From any mark one can reach any sufficiently distant later mark by
such steps. While the target is more than $`3s`$ ahead, choose a mark
with start at distance in $`[t,t+s]`$. After each such step the remaining
distance exceeds $`t`$. Once it is at most $`3s`$ go directly to the
target. By periodicity this gives reachability in both directions
between any two observed labels.

If some $`D_i`$ is not strongly connected, keep the cyclic components of
the common observed label and the vertices on paths between them.
No discarded cyclic component can lie on such a path, by reachability
in $`D_i`$. Thus the restriction removes vertices. Every given walk
survives after trimming $`s`$ edges at both ends, since its first and
last $`s`$ edges each visit one of the retained components.

Iterate with these shortened walks, recomputing the graphs $`D_i`$.
Their projected input sets are still strongly connected. In fact,
trimming the words on a closed traversal of an overlap graph preserves
overlap and still visits every trimmed word. At most $`n`$ restrictions
occur. The original bound on $`L`$ leaves more than $`4s`$ edges at
every step. In the final graph all $`D_i`$ are strongly connected.
The allowance $`d(n)`$ leaves room for one further trimming by $`s`$
on either side. This ensures the retained middle lies between visits
to cyclic components in the final graph, and hence extends to a
two-sided walk.

Within a cyclic component the collection of projected length-$`l`$
factors is strongly connected. Reachability from one cyclic component
to another gives a directed path between their collections by following
a two-sided walk through both. A common projected closed walk gives a
shared length-$`l`$ factor for every $`l`$, by repetition. Thus all these
collections are mutually reachable in the overlap graph, by strong
connectivity of $`D_i`$. Every remaining length-$`l`$ factor lies on a
two-sided walk staying eventually, in each direction, in a cyclic
component. It belongs to the same strongly connected collection.
Every factor has a successor. This proves the lemma. $`\square`$

## Several simultaneous comparisons

Let $`F`$ be a finite directed graph without loops or repeated arrows,
whose underlying simple graph is a forest. Opposite arrows are
allowed. Give each vertex $`i`$ a finite
directed graph $`G_i`$ and each arrow $`i\to j`$ a relation on the two
edge alphabets. On opposite arrows the relations are converses.
For walks of equal length the relation is imposed coordinatewise.

A family of sets $`T_i`$ of walks of one common length **covers along
the arrows** if every walk in $`T_i`$ has a related walk in $`T_j`$ on
each arrow $`i\to j`$. A tuple on a set of vertices is compatible if
it respects every arrow within that set.

**Proposition.** There is a computable $`D`$, depending only on $`F`$
and the graphs $`G_i`$, with the following property. Suppose the $`T_i`$
are strongly connected sets of walks of the same length $`L>2D`$,
covering along the arrows. For every $`l\ge1`$ there are strongly
connected collections $`\Lambda_i`$ of length-$`l`$ walks in the same
graphs covering along the same arrows.

More precisely, for each mutual-arrow component $`C`$ there is one
subgraph of the product on all vertices reachable from $`C`$, satisfying
the following conditions.

* Each compatible tuple of original walks on this product extends,
  after trimming $`D`$ edges at either end, to a two-sided walk of the
  subgraph.
* The sets $`\Lambda_i`$ for $`i\in C`$ are obtained by taking all
  length-$`l`$ factors of the projections of its two-sided walks.

In a tree with both directions on every edge there is just one product.
One can take $`D=d(n)`$ for any upper bound $`n`$ on its vertex count.
**Any** specified compatible pair on a tree edge can be included
in the original tuple in this case.

**Proof.** In each product graph use tuples of edges satisfying the
specified relations, labeled by the tuples themselves. Starting at
$`i\in C`$ with any walk in $`T_i`$, extend to a compatible tuple on
the reachable vertices by traversing the tree outwards and choosing
related walks. Every traversed edge points away from the start or has
both directions, and no choice creates a second constraint from an
earlier vertex. One can first prescribe any compatible connected
portion containing $`i`$. This proves the assertion about pairs.
For a tree with both directions, apply the lemma with $`I`$ the entire
tree to these original tuples.

In general contract the mutual-arrow components and work in reverse
topological order. For a component $`C`$ restrict its product by requiring
the projections to the previously treated reachable products to lie
in their chosen subgraphs. Trim the original tuples at either end
by a common allowance for the preceding steps. They survive in the
restricted product by induction. Their projections on $`i\in C`$ are
exactly the trimmed $`T_i`$, still strongly connected. Apply the lemma
with $`I=C`$ to obtain the new subgraph. Add $`d(n_C)`$ to the trimming
allowance, using the unrestricted product size $`n_C`$ as an upper bound.
The sum of these amounts over the components suffices for $`D`$, since
the length at each step is then strictly greater than twice the new
amount.

For each $`i\in C`$ use the projected factors specified in the statement.
On an arrow within $`C`$ take the other coordinate of the same two-sided
walk. On an arrow to an earlier component the projection belongs to
its subgraph by construction, so again supplies the required walk.
This proves the proposition. $`\square`$

**Use with repetitions.** A surviving portion of a tuple can be
lengthened by repeating a piece between equal product vertices. It
still lies on a two-sided walk of the same product subgraph. All new
length-$`l`$ factors within it therefore have the required projections.
To repeat the same piece of several walks simultaneously, record all
their vertices at each available cut. More cuts than possible records
suffice. There is no dependence on $`l`$ in the number of records.
