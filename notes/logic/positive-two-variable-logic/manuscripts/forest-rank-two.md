# The least rank obstructing common binary representatives

For [positive-fragment membership](../README.md#positive-fragment-membership) we determine the first
ordinary quantifier rank at which the
[common-representative property](forest-classification.md)
can fail on a finite graph over one unary predicate. At rank two
a finite coloring test decides the question. The diamond already
fails at this rank, while the four-cycle oriented from its two lower
to its two upper vertices requires rank three.

Let $`G`$ be a directed graph on $`n\ge1`$ vertices. Ignore loops.
We work on finite words over $`\{0,1\}`$, including the empty word,
with two variables, order alone and a predicate $`P`$ for $`1`$. Write
$`u\preceq v`$ for coordinatewise comparison at equal length,
$`u\equiv_q v`$ for ordinary rank-$`q`$ equivalence and
$`u\sqsubseteq_k v`$ for preservation of predicate-positive sentences
of rank at most $`k`$ from $`u`$ to $`v`$.

At rank $`q\ge1`$ we ask whether some $`k\ge1`$ works for all families
of words $`(u_v)`$ indexed by the vertices. Whenever $`u_v\sqsubseteq_k u_w`$
on each edge $`v\to w`$, there should be words $`a_v`$ satisfying

```math
a_v\equiv_q u_v \quad\text{at each vertex},
           \qquad a_v\preceq a_w \quad\text{on every edge}.
```


## The test and trichotomy

Consider each coloring $`c:V(G)\to\{00,01,10,11\}`$ nondecreasing
on edges in both coordinates. These coordinates will specify the
bits used before and after an interval in the middle of each word.
Construct a graph $`H_c`$.

1. Contract each weakly connected component of the subgraph induced
   by color $`00`$ to a vertex. Do the same separately for $`11`$.
   Drop the internal edges of the contracted components.
2. Delete all edges from $`00`$ to $`11`$.
3. Keep the direction of each remaining edge incident to $`10`$ and
   reverse each remaining edge incident to $`01`$.

Each edge at the last step belongs to exactly one case since the
two colors $`10,01`$ are incomparable. Say the graph passes the test
if $`G`$ and every $`H_c`$ are acyclic. This requires at most $`4^n`$
colorings.

**Theorem.** Every graph has the property at rank one with $`k=1`$.
At rank two the property holds exactly for graphs passing the test,
and then $`k=4n+6`$ works, with representatives of length at most
$`8n`$. Consequently there are three cases.

* If the test fails, the least rank of failure is two.
* If the test passes and the reachability order has a cycle in its
  undirected Hasse diagram, the least rank of failure is three.
* If the test passes and the undirected Hasse diagram is a forest,
  the property holds at every rank.

Here the conclusions for higher ranks follow from the
[general classification](forest-classification.md). Failure at one
rank persists at every larger rank. We prove the rank-one and
rank-two assertions below.

At rank one, structural tests distinguish the empty word from every
nonempty word in both directions. Keep empty words unchanged.
On nonempty words, the classes with only zeros, with both bits,
and with only ones must occur in nondecreasing order along edges
by the tests $`\exists x\,P(x)`$
and $`\forall x\,P(x)`$. The respective representatives $`00,01,11`$
work because ordinary rank one sees just the set of letters present.

## Why a cycle obstructs rank two

If distinct vertices reach each other, use the
[two-way example](forest-classification.md#mutually-reachable-vertices).
For $`N=2k+2`$ we have

```math
1^N0^N \preceq 1^N\,01\,0^{N-2} \preceq
       1^{N+2}0^{N-2} \equiv_k 1^N0^N.
```

The first two words compare both ways at positive rank $`k`$,
so we can assign them to the two vertices and use the first word
elsewhere. Common representatives would have to agree there, yet
only the second word has a scattered $`01`$, tested at rank two.

Suppose $`G`$ is acyclic and some $`H_c`$ has a directed cycle. Given
$`k\ge1`$, choose $`N=2k+1`$ and the following words at vertices of
the indicated colors.

| Color | Word | Property retained at ordinary rank two |
| --- | --- | --- |
| $`00`$ | $`0^N1\,0^N`$ | a unique one |
| $`11`$ | $`1^N0\,1^N`$ | a unique zero |
| $`01`$ | $`0^N1^{N+1}`$ | both letters and no scattered $`10`$ |
| $`10`$ | $`1^N0^{N+1}`$ | both letters and no scattered $`01`$ |

On each edge separately one can compare the words pointwise after
changing long constant runs while preserving ordinary rank $`k`$, by
the [middle-factor and concatenation lemmas](separation.md#approximating-ordinary-rank-equivalence).
For equal colors the words already agree. On $`00\to11`$ move the
unique zero one place to the right. On an edge between a color
with equal bits and one with unequal bits, the word with a single
change can switch just before or just after the central position.
Choose the central bit to be $`1`$ if the edge starts in $`00`$, or
$`0`$ if it ends in $`11`$. All changed runs retain length at least
$`2k`$. This proves the positive comparisons on the given words.

In a simultaneous assignment let $`\tau_v`$ be the position of the
exceptional bit for $`00`$ or $`11`$. For $`01`$ or $`10`$ take the
half-integer cut at the unique switch. The listed properties
follow from tests of one or two positions. Along edges within
$`00`$ or within $`11`$, inclusion forces the exceptional positions
to agree. Thus $`\tau`$ descends to $`H_c`$.

Each directed edge of $`H_c`$ requires nondecreasing $`\tau`$, strictly
increasing when the colors differ. Along $`00\to01`$ in $`G`$ the
switch to one must precede the exceptional one, and along $`01\to11`$
the exceptional zero must precede that switch. These edges are
reversed. For $`10`$, the exceptional one must precede the switch
to zero and the exceptional zero must follow it. Between two $`01`$
words the upper word switches no later, and between two $`10`$ words
the upper word switches no earlier. A directed cycle in $`H_c`$
cannot have constant color since $`G`$ is acyclic. It therefore
contains a strict increase, a contradiction.

## Cutting out the middle

Suppose the graph passes the test. Set $`B=2n+3`$ and $`k=2B`$,
and assume all the given edge comparisons at rank $`k`$. Work
separately on weakly connected components of $`G`$. For
$`1\le h\le2B`$ the tests for length at least $`h`$ and their
complements are positive of rank at most $`h`$ by alternating variable
names along a chain and using the structural complements. Thus in
a component either all words have the same length less than $`2B`$,
or all have length at least $`2B`$.

Testing a one at a specified position $`h`$ from either end takes
rank at most $`h+1`$. Ask for a one with exactly $`h-1`$ positions on
the indicated side by testing for at least $`h-1`$ and fewer than
$`h`$ on that side. In the short case this gives pointwise inclusion,
so keep all the given words.

In a long component the first $`B`$ columns, and also the last $`B`$,
are nondecreasing on each edge. Among the first $`B`$ choose a
column at which every word has its displayed bit both earlier and
later within those $`B`$ positions. Indeed each row forbids the first
and last occurrences of each bit present. These include the two
common endpoints, leaving at most two further forbidden columns
per row. The union has size at most $`2+2n<B`$. Choose a column
among the last $`B`$ in the same way.

Write $`u_v=L_v C_v R_v`$ with $`L_v`$ ending at the first chosen
column and $`R_v`$ beginning at the second. The lengths $`i=|L_v|`$
and $`j=|R_v|`$ are common to this component. Color $`v`$ by $`p_vs_v`$,
where $`p_v`$ and $`s_v`$ are its bits in the two chosen columns.
The coloring is nondecreasing on edges and can be extended
constantly on other components. Hence its graph $`H_c`$ on this
component is acyclic.

Two facts allow us to change the middles.

* We still have $`C_v\sqsubseteq_3 C_w`$ on each edge $`v\to w`$.
  Relativize each quantifier to positions with at least $`i`$ earlier
  and $`j`$ later positions. This guard and its complement use only
  structural atoms and have rank at most $`B`$. They can bind the
  other variable locally, and the rank after relativization is at
  most $`B+3\le k`$.
* We may replace $`C_v`$ by $`p_v^r C_v s_v^t`$ for any $`r,t\ge0`$
  without changing ordinary rank two of the whole word. For
  [agreement at rank two](order.md#a-cover-at-fixed-quantifier-rank)
  it suffices that the same position types occur, recording the
  letter and the sets of earlier and later letters. Duplicating
  a position whose letter occurs on both sides copies its type
  and leaves all old types unchanged. This applies at both cuts.

## Equal boundary bits

Consider a component contracted at color $`pp`$. Its vertices will
use a common interval in which to place occurrences of $`1-p`$.
All other positions of each new middle will have bit $`p`$.

In a word $`p^r C p^t`$ with $`r,t\ge2`$, the following data about
$`C`$ determine ordinary rank two.

* The number of occurrences of $`1-p`$, capped at three.
* Whether a $`p`$ occurs between two occurrences of $`1-p`$.

Indeed the types at occurrences of $`1-p`$ depend just on whether
another occurs earlier or later. The types at positions with $`p`$
before the first or after the last exceptional bit are fixed by
the padding. A $`p`$ between exceptional bits has both letters on
both sides. When there is no exceptional bit the whole word is
constant with length at least four.

For $`p=0`$ keep the orientation of edges inside the component.
For $`p=1`$ reverse them and complement the bits in the middles
for the following argument. Complementation reverses positive
comparisons at unchanged rank. For a positive formula $`\varphi(P)`$,
the dual $`\neg\varphi(\neg P)`$ is positive after pushing negations
to atoms. Thus we can treat ones as the exceptional bits and use
positive rank-three tests in the indicated direction.

The capped counts are nondecreasing by testing for chains of one,
two or three ones. When both counts are exactly two, the second
datum must agree. Separation of the two ones is tested positively
by asking for a position with a one on each side. Adjacency in
the case of exactly two ones is tested by

```math
\forall x\bigl(P(x)\lor
        \text{two ones strictly before }x\lor
        \text{two ones strictly after }x\bigr).
```

The two alternatives about ones are existential chains of depth
two, giving rank three. A zero between the two ones is precisely
a counterexample to this test.

Choose sets of positions for the exceptional bits, numbering
within the interval from one. For count zero or one use
$`\varnothing`$ or $`\{1\}`$. For count two use $`\{1,2\}`$ if adjacent,
$`\{1,3\}`$ if separated. Give the vertices of capped count three
successive numbers $`M=3,5,7,\ldots`$ in a topological order of
the indicated orientation. Use $`\{1,\ldots,M\}`$, adding $`M+2`$
exactly when there is a $`p`$ between exceptional bits. An interval
long enough for all these sets, of length at least one, suffices.
The sets are nested along the indicated edges since an added
$`M+2`$ lies in all later initial segments. Each has the required
data. After restoring the original bit convention, the resulting
blocks compare pointwise along the original edges.

## Placing the intervals

Use one interval for each vertex of $`H_c`$. For a contracted component
use the interval just constructed. For a vertex of color $`01`$ or $`10`$
use a private interval containing its original $`C_v`$. Concatenate
all intervals in a topological order of $`H_c`$, with two extra
positions before and after the entire list. Each row uses its own
block on its assigned interval, with $`p_v`$ everywhere before it
and $`s_v`$ everywhere after it. This replaces all $`C_v`$ by words
of one length.

The resulting words agree with the original ones at ordinary rank
two. For a private interval this follows by duplication at the cuts.
For equal boundary bits first pad the old middle by two copies on
each side. The new middle has matching capped count and separation
data and also has that padding, so [concatenation](separation.md#approximating-ordinary-rank-equivalence)
with the original $`L_v,R_v`$ gives the assertion.

Within a contracted component the blocks compare by construction.
On $`00\to11`$ the two intervals are disjoint, so at each position
the lower bit is zero or the upper bit is one. For every other edge
$`v\to w`$ between intervals there are two cases. If the edge is
incident to $`10`$, the lower interval comes first, with $`p_w=1`$
and $`s_v=0`$. If it is incident to $`01`$, the upper interval comes
first, with $`p_v=0`$ and $`s_w=1`$. Thus during either interval the
opposite row has a bit allowing both choices, and between them
the rows compare too. Before and after both intervals use
monotonicity of the colors. The unchanged prefixes and suffixes
already compare.

Finally, any common assignment at ordinary rank two can be shortened
to length at most $`8n`$ per word. In each row mark the first and
last occurrences of each bit. In each gap, including the outer
ones, mark one position of each bit present. There are at most
four initial marks. In the gap after $`j`$ of them each bit present
needs an initial mark on each side. Thus the total number of extra
marks in a row is at most
$`\sum_{j=0}^4\min(j,4-j)=4`$. Retain in each weak component the
union of all its marked columns, deleting all other columns from
every row there. Earlier and later letter sets at each retained
position are preserved by the initial marks. Each deleted position
has a retained witness of its type since those sets were constant
throughout each initial gap. This preserves ordinary rank two and
all pointwise comparisons, proving the theorem. $`\square`$

## Examples and scope

In the diamond $`a\to b\to d`$, $`a\to b'\to d`$, give $`a,d`$ the
colors $`00,11`$ and $`b,b'`$ the colors $`01,10`$. Then $`H_c`$ has a
directed cycle. Equivalently the two middle words would have to
share a one because of $`a`$ and a zero because of $`d`$. One word
is nondecreasing and the other nonincreasing, making this
impossible.

In a poset with no chain of three distinct vertices the test always
passes. A directed cycle in $`H_c`$ would require a vertex of color
$`01`$ or $`10`$ with both an incoming and an outgoing edge. Both
edges were reversed or both were kept, giving a chain of three in
the poset. Thus the alternating four-cycle passes the rank-two
test and fails first at rank three.

In the obstruction from $`H_c`$, the properties in the table give
fixed bounded regular guards for the original words. For every
$`k`$ they admit a family satisfying the positive rank-$`k`$
comparisons, while no family from these guards admits common
representatives at ordinary rank two. When $`G`$ has a directed
cycle use the [two-way guards](forest-classification.md#regular-guards).
The words witnessing these failures have length at most $`4k+4`$.

In the other direction the bound $`4n+6`$ is for choosing
representatives at ordinary rank two. Passing this test alone
does not justify choosing representatives at every rank. The
classification concerns the existence of these witnesses and
implies no hardness result for deciding all-ranks comparisons of
regular languages.
