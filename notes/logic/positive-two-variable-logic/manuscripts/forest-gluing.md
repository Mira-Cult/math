# One formal word per vertex of a forest

For [positive-fragment membership](../README.md#positive-fragment-membership) consider the simultaneous
comparisons used in [guarded Horn systems](horn.md).
A separate comparison on each edge allows a word to have different
formal representatives at its different incident edges. On an
oriented forest we can choose one representative at each vertex
for all edges at once.

## The statement and rank bound

Fix a finite alphabet $`\Gamma`$ represented by sets of unary predicates,
ordered by inclusion. Write $`a\preceq b`$ for pointwise inclusion at equal
length, $`a\equiv_q b`$ for ordinary two-variable rank-$`q`$ equivalence
with order alone, and $`a\sqsubseteq_q b`$ if every positive such
sentence of rank at most $`q`$ true on $`a`$ holds on $`b`$.
Let $`G`$ be a finite forest with one orientation on each edge.
All words are finite, possibly empty.

**Theorem.** For every $`q\ge1`$ there is a computable $`k`$ such that
if words $`u_v\in\Gamma^*`$ satisfy $`u_i\sqsubseteq_k u_j`$ for every
edge $`i\to j`$, there are words $`a_v\in\Gamma^*`$ satisfying

```math
a_v\equiv_q u_v\quad\text{at every vertex},
       \qquad a_i\preceq a_j\quad\text{on every edge }i\to j.
```

Conversely these conclusions imply $`u_i\sqsubseteq_q u_j`$ on every
edge by positivity.

Here is one choice of $`k`$. With $`s=|\Gamma|`$ put

```math
L(t)=\sum_{h=0}^{\min(t,s)}2^h\binom th\binom sh-1,
       \qquad F(M)=M+L(1+M^2).
```

For a component with $`n\ge2`$ vertices, take

```math
j=\left\lceil\log_{3/2}(n-1)\right\rceil,\qquad
      k=1+\left(F^{\circ j}(nL(q))\right)^2 .
```

Use the maximum over components, allowing $`k=1`$ for isolated vertices.
In particular the bound is polynomial in $`q`$ for each fixed forest and
alphabet.

## Products and a splitting argument

Call a finite union of products

```math
A_0^*a_1 A_1^*\cdots a_m A_m^*
```

a product language. A bound on its marks means a bound on $`m`$ in
every product of the union. We use the following facts.

* An intersection of two product languages admits the sum of their
  mark bounds. Merge the two ordered lists of marked positions in
  every possible order, allowing ties between the lists. Check the
  letter requirements at each mark and intersect the gap alphabets
  between successive marks, including the outer gaps.
* The set of words below some word of a product language, or above
  some word of it, admits the same mark bound. Replace gap alphabets
  by their respective closures and take a finite disjunction over the
  new choices at marked positions.
* Every ordinary rank-$`t`$ class, and every language defined at that
  rank, has a product representation with at most $`L(t)`$ marks by
  the [fixed-rank cover](order.md#a-cover-at-fixed-quantifier-rank).
* Two product languages with at most $`M`$ marks each and no ordered
  pair admit a positive separator of rank at most $`1+M^2`$ by the
  [product separator](order.md#separating-two-products).
  For two disjoint product languages the same bound gives an
  **ordinary** separator. Represent the letters temporarily by
  distinct singleton sets so inclusion is equality. Then replace
  the new letter tests by Boolean tests for the original exact
  letters.

Assign each vertex $`v`$ of a tree a product language $`U_v`$ with
mark bound $`m_v`$. Write $`M=\sum_v m_v`$. For any chosen root, the
language of possible root words in simultaneous assignments
$`a_v\in U_v`$ satisfying $`a_i\preceq a_j`$ on all edges is a product
language with at most $`M`$ marks. Indeed, work up the rooted tree.
Intersect the language at the current vertex with the downward
or upward closure of each child's possible language, choosing
the direction prescribed by the edge. Given a word in this
intersection one can fill the child subtrees independently.

Suppose no simultaneous assignment exists. We show that for any
choices $`u_v\in U_v`$ some edge fails its positive comparison at
the displayed bound with $`M`$ in place of $`nL(q)`$. For a single
edge use the positive separator immediately.

Otherwise write $`e=n-1\ge2`$. Split the tree into two subtrees that
share just one vertex $`v`$, partition its edges and each have at most
$`2e/3`$ edges. To see such a split, choose $`v`$ minimizing the sum
of distances to all vertices. Each component left on removing $`v`$
has at most $`(e+1)/2`$ vertices, or moving into that component would
decrease the sum. Restoring the connecting edge gives a branch with
that many edges, at most $`2e/3`$ by integrality for $`e\ge2`$. Take
one branch with at least $`e/3`$ edges if possible. Otherwise group
branches until their total first reaches $`e/3`$. The chosen branches
and the others give the split.

Root the two subtrees at $`v`$. Their possible root languages are
disjoint, since a common word would glue the assignments, and each
has mark bound at most $`M`$. Take an ordinary separator $`D`$ of
rank at most $`1+M^2`$ containing the first possible language and
disjoint from the second. If $`u_v\in D`$, retain the second subtree
and restrict $`U_v`$ there to $`U_v\cap D`$. Otherwise retain the first
and restrict to $`U_v\setminus D`$. The retained subtree still has
no simultaneous assignment and the given words still belong to
their respective languages. The new total mark bound is at most
$`F(M)`$. After at most $`\lceil\log_{3/2}e\rceil`$ such steps a single
edge remains, proving the assertion.

Now give $`v`$ the ordinary rank-$`q`$ class of $`u_v`$. The total mark
bound is at most $`nL(q)`$, so the assertion proves the theorem by
contraposition. Each isolated vertex can keep its given word.

## All ranks at a fixed radius

Fix $`r\ge0`$ and regular word languages $`L_v`$ on $`2^P`$. Take
$`\Gamma`$ to be the alphabet of individual [padded radius-$`r`$
windows](successor-membership.md#window-encoding), with $`D_0`$
the identity. A **physical** word of windows has the form $`D_r(w)`$.
A **formal** word over $`\Gamma`$ need not be consistent at overlaps
or at its ends.

The following conditions are equivalent on an oriented forest.

1. For every $`k\ge1`$ there are $`w_v\in L_v`$ such that
   $`D_r(w_i)\sqsubseteq_k D_r(w_j)`$ on every edge $`i\to j`$.
2. For every $`q\ge1`$ there are $`w_v\in L_v`$ and formal words $`a_v`$
   with $`D_r(w_v)\equiv_q a_v`$ at every vertex and
   $`a_i\preceq a_j`$ on every edge $`i\to j`$.

This follows in the two directions of the theorem. All formal
words within a component in condition 2 have one common length.
Neither their lengths nor the physical words need be fixed across
ranks.

This gives a second algorithm for the
[fixed-radius test](horn.md#checking-all-ranks). Use just one
[rank-approximation transducer](separation.md#approximating-ordinary-rank-equivalence)
per vertex for the relation $`H_{q,\Gamma}`$ on the physical word
and its formal companion. Replacing $`\equiv_q`$ by that relation in
condition 2 preserves the all-ranks statement by the two rank bounds
there. Check the physical tapes by automata for $`D_r(L_v)`$. Within
each component synchronize all formal outputs position by position,
allowing exactly the tuples of letters satisfying the edge comparisons.
Allow independent silent moves on those outputs. This works because
any finite list of runs with the required formal outputs can be
interleaved up to each successive tuple of formal letters. Take
disjoint counters at different vertices. The
[simultaneous pumping lemma](separation.md#pumping-all-checks-at-once)
decides the resulting condition by a single finite threshold.
Components can be tested independently.

## An obstruction on a four-cycle

Take the four-cycle oriented from its two lower to its two upper
vertices. Give each vertex $`v`$ its own three symbols $`v_-,v_0,v_+`$.
Require the marker $`v_0`$ at each vertex to occur strictly earlier
than the next vertex's marker in cyclic order, traversing the
undirected cycle once. For two successive vertices in this traversal,
the allowed pairs of subscripts in **traversal order** are

```math
(-,-),\quad(0,-),\quad(+,-),\quad(+,0),\quad(+,+).
```

Implement these comparisons by inclusion in the original edge
orientations. Give each lower symbol its own singleton bit, and
each upper symbol all its allowed lower neighbors' bits and a private
bit. The lists thereby impose exactly the required comparisons
between the indicated vertex alphabets.

For any prescribed positive rank $`k`$, use
$`u_v=v_-^N v_0 v_+^N`$ with $`N\ge2k+2`$. On any one edge we can move
the later marker one position to the right by changing its two
exponents to $`N+1,N-1`$. This preserves ordinary rank $`k`$ by the
[middle-factor and concatenation lemmas](separation.md#approximating-ordinary-rank-equivalence).
The two representatives now compare pointwise in the required
orientation. Thus all positive rank-$`k`$ comparisons hold for the
given $`u_v`$.

Yet the ordinary rank-two class of each $`u_v`$ is contained in
$`v_-^*v_0v_+^*`$. Rank two checks the alphabet, the unique marker
and the order of the three subscripts. Any common assignment of
formal representatives would therefore give strictly increasing
marker positions all the way around a cycle, an impossibility.
This obstruction already occurs at radius zero.
