# Generators of size at most five with at most four occurrences

[Back to the collection overview](../README.md)


Let $`A_1,\ldots,A_N`$ be a nonempty finite list of nonempty finite sets.
Take all their distinct unions, including the empty union. On this family
let the probability of a row be nondecreasing under inclusion.

**Theorem.** If every generator has size at most five and every point
occurs in at most four generators, then some point has probability at
least $`1/2`$. If all generator sizes are at least three after identifying
points with identical generator lists, then the conclusion strengthens
to $`1/2+1/1840`$.

This case of Frankl's union-closed sets conjecture has no restrictions on
generator intersections or on the number of generators. The proof uses
an exhaustive integer check on the incident edges of a single vertex.
We extend the [linear count](linear-generators.md#a-local-count)
by retaining the full pattern of intersections and transferring weight between
vertices according to the order on their active edge lists.

## The three scores

Delete repeated generators and identify points with identical incidence
lists. These changes preserve inclusion of rows and point probabilities.
If a generator has size one or two use the
[upward injections](three-generators.md#a-proof-for-arbitrary-generator-sizes-and-intersections).
Otherwise form the [incidence hypergraph](three-generators.md#counting-on-the-generator-set)
with vertices the generator indices and one edge per remaining point.
We have distinct edges of size at most four, with each vertex $`i`$ of
degree $`k_i\in\{3,4,5\}`$. A parent of $`i`$ is another vertex in all its
incident edges, so $`A_i`$ is a strict subset of its parent's generator.
The number $`g_i`$ of parents is at most two, since otherwise the
incident edges could not be distinct.

An admissible state is a union of edges. An edge $`e`$ is active at a
state $`S`$ if $`e\subseteq S`$. We use the order-reversing bijection from
unions of generators to states, with active edges corresponding to
absent points. It suffices to bound the same weighted average of point
frequencies for uniform counting on every nonempty downset $`\mathcal D`$
of admissible states, as in the incidence argument. All sums over states
below use $`\mathcal D`$.

Denote the active edges at vertex $`i`$ by $`I_i`$, and put $`n_i=|I_i|`$.
We use the scores
```math
A_i^*=k_i-2n_i,\qquad
 B_i=\sum_{e\in I_i}\left(\frac{|e|}{c_i}1_{D_i\subseteq e}-1\right).
```
Here at present vertices $`i\in S`$ use the preorder $`j\preceq i`$ if
$`I_j\subseteq I_i`$ on $`S`$. Then $`D_i`$ is the set of all $`j\preceq i`$,
and $`c_i`$ is the number of vertices equivalent to $`i`$. At absent
vertices $`I_i`$ is empty and $`B_i=0`$.

We have
```math
\sum_{S,i} B_i\ \le\ \sum_{S,i} A_i^*.                         \tag{1}
```
Indeed fix an edge $`e`$. For $`S`$ where $`e`$ is active let $`N_e(S)`$ be
the number of admissible states between $`S\setminus e`$ and $`S`$,
inclusively. These are preimages under $`T\mapsto T\cup e`$ and belong
to $`\mathcal D`$. Their total over these $`S`$ is at most $`|\mathcal D|`$.
Besides $`S`$ itself, count $`S\setminus D_i`$ whenever $`i\in e`$ and
$`D_i\subseteq e`$. This state is the union of all active edges avoiding
$`i`$. These deletions agree exactly for equivalent vertices, since equality
of their lower sets is equivalence. Every vertex equivalent to $`i\in e`$
lies in $`e`$ when $`e`$ is active. Hence
```math
N_e(S)-2\ \ge\ \sum_{i\in e}\frac{1_{D_i\subseteq e}}{c_i}-1.
```
Multiplying by $`|e|`$ and summing first over states activating $`e`$,
then over edges, proves (1).

For the third score let each member $`j`$ of a minimal equivalence class
send an amount to each vertex $`i`$ strictly above it. Write
$`n=|I_j|`$, $`w=|\bigcap_{e\in I_j}e|`$ and use $`Q(n,w)/c_j`$ unless
$`n=1`$ and $`i`$ is a parent of $`j`$, in which case use $`P(w)/c_j`$.
The constants are
```math
\begin{array}{c|rrr}
 w&2&3&4\\\hline
 Q(1,w)&252&210&169\\
 P(w)&42&42&0\\
 Q(2,w)&216&133&0\\
 Q(3,w)&103&131&0\\
 Q(4,w)&124&145&0\\
 Q(5,w)&0&0&0
\end{array}
```
All unlisted entries are zero. The score $`C_i`$ is the amount received
less the amount sent at $`i`$, so $`\sum_i C_i=0`$ on each state.

Take $`b=42`$ and $`x_i=X(k_i,g_i)`$ from
```math
\begin{array}{c|rrr}
 k_i\backslash g_i&0&1&2\\\hline
 3&100&58&38\\
 4&67&39&19\\
 5&50&29&13
\end{array}
```
We will prove at each vertex
```math
\sum_S (x_i A_i^*+b B_i+C_i)\ \ge\ \tfrac12|\mathcal D|.         \tag{2}
```
Summing and applying (1) gives the same bound summed over $`i`$ for
$`(x_i+b)A_i^*`$. Consequently weighting each point $`e`$ by
$`\sum_{i\in e}(x_i+b)`$ gives weighted average frequency at least
```math
\frac12+\frac{N}{4\sum_i k_i(x_i+b)}\ \ge\
 \frac12+\frac1{1840},
```
as $`k_i(x_i+b)\le460`$. Here $`N`$ counts the remaining vertices. This
average works for every downset and hence for every increasing law.

## Grouping states at one vertex

Fix $`i`$, write $`k=k_i`$, and number its incident edges by $`[k]`$.
Group states by the union $`T`$ of all active edges avoiding $`i`$. Each
group has one absent state $`T`$, since $`T`$ is admissible and belongs
to the downset. For every vertex $`j\ne i`$ on an incident edge write
$`M_j\subseteq[k]`$ for the nonempty set of positions containing $`j`$.
Use the two multisets $`L,R`$ of these masks according as $`j\in T`$ or
$`j\notin T`$. For nonempty $`J\subseteq[k]`$ put
```math
w(J)=1+\#\{M\in L\sqcup R:J\subseteq M\}.
```
Thus $`g_i=w([k])-1`$, and $`w(\{e\})`$ is the size of edge $`e`$.

Each present state of the group has a nonempty mask $`A`$ of active
incident edges. In addition to $`T`$ and $`i`$, the state contains precisely
the vertices in $`R`$ whose masks meet $`A`$, since they can only be covered
by edges through $`i`$. Thus $`A`$ determines the state and satisfies
```math
A=[k]\setminus\bigcup_{M\in R:\ M\cap A=\varnothing} M.         \tag{3}
```
The present states form a downset in the inclusion order on nonempty
masks satisfying (3). Indeed for a smaller such mask, take the union
of $`T`$ with the edges in that mask. This is an admissible subset of
the initial state, so belongs to $`\mathcal D`$. The avoiding edges still
have union $`T`$, and (3) gives exactly the prescribed active mask.
The present part of a group may also be empty.

At a present mask $`A`$ use $`n_i=|A|`$. Each $`M\in R`$ meeting $`A`$ gives
a vertex with active list $`M\cap A`$, whereas each vertex of $`T`$ has
an active edge avoiding $`i`$. Hence $`D_i`$ consists of $`i`$ and those
vertices of $`R`$ whose masks meet $`A`$, giving
```math
c_i=1+\#\{M\in R:A\subseteq M\},\qquad
 \{e\in A:D_i\subseteq e\}
   = A\cap\bigcap_{M\in R:\ M\cap A\ne\varnothing} M.
```

Let $`\mathcal J`$ consist of all nonempty proper subsets of $`A`$ of the
form $`M\cap A`$ with $`M\in R`$. If $`\mathcal J`$ is empty then $`i`$ lies in
a minimal class and pays $`w(A)-c_i`$ vertices. Its parents among them
are precisely the copies of $`[k]`$ in $`L`$, so the score is exact.
Otherwise the minimal classes below $`i`$ correspond to the distinct
inclusion-minimal members $`J`$ of $`\mathcal J`$, each class consisting
of all copies with $`M\cap A=J`$. To bound its contribution, average over
these copies the value $`Q(|J|,w(J))`$, using $`P(w(J))`$ instead if
```math
|J|=1,\qquad 3\le |M|\lt k.
```
This gives a lower bound on the receipt. Indeed if $`i`$ is a parent of
the corresponding vertex $`j`$ then $`M`$ has size $`|A_j|`$ between three
and $`k-1`$, and $`P(w)\le Q(1,w)`$. Write $`C_i^-`$ for this lower bound
or the exact debit above. It is zero on the absent state.

## Integer verification

The [checker](../code/verify-local.cpp) minimizes
```math
12\sum_{S\text{ in group}}(x_i A_i^*+bB_i+C_i^-)
```
over all such links and downsets of masks. The factor twelve clears
all denominators since equivalence classes have size at most four.
The absent state contributes $`12 k_i x_i`$. The output is
```math
\begin{array}{c|r|r}
 k&\text{links tested}&\text{minimum}\\\hline
 3&1\,853&228\\
 4&51\,163&228\\
 5&2\,202\,951&192
\end{array}
```
Every group has at most $`2^k\le32`$ states, giving (2) since
$`192/(12\cdot32)=1/2`$.

For coverage, an edge at a new position can use up to three further
vertices. Sort the positions in nonincreasing lexicographic order of
the counts from $`L,R`$. In each side choose any number of existing
vertices up to the required count, then introduce fresh vertices for
the rest. Existing vertices with identical masks so far are interchangeable,
so among them take the required number in their current index order.
Their future occurrences can be permuted accordingly. Reject a position
with exactly the same vertices as an earlier one, since the edges are
distinct. This enumerates all possibilities up to relabelling, allowing
repeated tests.

The downset recursion processes masks in increasing integer order, which
respects strict inclusion. It either includes the least remaining mask
or excludes it and all its supersets. The running value plus all negative
remaining summands is a lower bound, so a branch can be skipped when it
cannot improve the current minimum. All bit indices are below 32, and
all signed quantities in the sum fit in 64 bits. For instance each
scaled summand has absolute value below $`10^5`$, using at most fifteen
other vertices and at most five edges at the tested vertex.


---

[References](../references.md) · [Reproducible certificates](../code/README.md)
