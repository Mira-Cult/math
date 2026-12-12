# Generators of size at most six with at most four occurrences

[Back to the collection overview](../README.md)


Let $`A_1,\ldots,A_N`$ be a nonempty finite list of nonempty finite sets.
Take all their distinct unions, including the empty union. On this family
let the probability of a row be nondecreasing under inclusion.

**Theorem.** If every generator has size at most six and every point
occurs in at most four generators, then some point has probability at
least $`1/2`$. If all generator sizes are at least three after identifying
points with identical generator lists, then the conclusion strengthens
to $`1/2+7/2385408`$.

This case of Frankl's union-closed sets conjecture has no restrictions on
generator intersections or on the number of generators. The proof uses
an exhaustive integer check on the incident edges of a single vertex.
We adapt the [linear count](linear-generators.md#a-local-count) by
keeping track of overlapping edges and transferring weight between
vertices according to the order on their active edge lists.

One may also delete any point whose incidence set of generators is
a union of strictly smaller such incidence sets, before testing the
size hypotheses. Its presence bit is the disjunction of the bits for
those smaller sets, since a selected generator contains the deleted
point exactly when it contains at least one of the others. Thus deletion
preserves the inclusion order on rows and the remaining frequencies.
This argument iterates while retaining nonempty generators.

## The three scores

Delete repeated generators and identify points with identical incidence
lists. These changes preserve inclusion of rows and point probabilities.
If a generator has size one or two use the
[upward injections](three-generators.md#a-proof-for-arbitrary-generator-sizes-and-intersections).
Otherwise form the [incidence hypergraph](three-generators.md#counting-on-the-generator-set)
with vertices the generator indices and one edge per remaining point.
We have distinct edges of size at most four, with each vertex $`i`$ of
degree $`k_i\in\{3,4,5,6\}`$. A parent of $`i`$ is another vertex in all its
incident edges, so $`A_i`$ is a strict subset of its parent's generator.
The number $`g_i`$ of parents is at most two, since otherwise the
incident edges could not be distinct. A degree-six vertex has no parent.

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

For the third score use two transfers at each state. First let each
member $`j`$ of a minimal equivalence class send an amount to each vertex
$`i`$ strictly above it. Write $`n=|I_j|`$, $`w=|\bigcap_{e\in I_j}e|`$ and
$`c=c_j`$. Send $`Q(n,w,c)/c`$ unless $`n=1`$ and $`i`$ is a parent of $`j`$,
in which case send $`P(w,c)/c`$. The constants for $`n=1`$ are
```math
\begin{array}{c|rrr}
 w&2&3&4\\\hline
 Q(1,w,c)&15738&13314&10890\\
 P(w,1)&5930&3506&1082
\end{array}
```
For $`n\ge2`$ we have $`w\le3`$ since edges are distinct. Use
```math
\begin{array}{c|rrr}
 n&Q(n,2,1)&Q(n,3,1)&Q(n,3,2)\\\hline
 2&10568&7501&7376\\
 3&7254&7254&5675\\
 4&12699&12699&13303\\
 5&7291&7291&8907
\end{array}
```
All unlisted entries are zero, in particular $`P(w,c)=0`$ for $`c\ge2`$.

For the second transfer take each minimal class having $`n=4`$, $`c=2`$,
$`w=3`$. If one member is the parent of the other, it sends $`421`$ to
the other. The score $`C_i`$ is the amount received less the amount
sent at $`i`$ from both rules. Thus $`\sum_i C_i=0`$ on each state.

Take $`b=2424`$ and $`x_i=X(k_i,g_i)`$ from
```math
\begin{array}{c|rrr}
 k_i\backslash g_i&0&1&2\\\hline
 3&10000&3902&1450\\
 4&4236&2601&967\\
 5&3177&1951&725\\
 6&2542&-&-
\end{array}
```
We will prove at each vertex
```math
\sum_S (x_i A_i^*+b B_i+C_i)\ \ge\ \frac7{32}|\mathcal D|.       \tag{2}
```
Summing and applying (1) gives the same bound summed over $`i`$ for
$`(x_i+b)A_i^*`$. Consequently weighting each point $`e`$ by
$`\sum_{i\in e}(x_i+b)`$ gives weighted average frequency at least
```math
\frac12+\frac{7N}{64\sum_i k_i(x_i+b)}\ \ge\
 \frac12+\frac{7}{2385408},
```
as $`k_i(x_i+b)\le37272`$. Here $`N`$ counts the remaining vertices. This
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

## Only the masks outside the fixed union are needed

The checker keeps $`R`$ and just one number from $`L`$, the multiplicity
$`p`$ of the full mask $`[k]`$. Write $`d(J)=1+\#\{M\in R:J\subseteq M\}`$.
Thus $`g_i=d([k])+p-1`$, $`c_i=d(A)`$, and every nonempty $`J`$ satisfies
```math
d(J)+p\le w(J)\le
 \begin{cases}
 4&|J|=1,\\
 3&|J|\ge2 .
 \end{cases}                                                     \tag{4}
```
Use the following lower bound on the present score $`x_i A_i^*+bB_i+C_i`$.
Start with
```math
x_i(k-2|A|)-b|A|.
```
The minimal classes weakly below $`i`$ correspond precisely to the
distinct inclusion-minimal members $`J`$ of
```math
\{A\}\cup\{M\cap A:M\in R,\ M\cap A\ne\varnothing\}.
```
Indeed every vertex below $`i`$ has exactly the indicated list, and any
vertex below one of these is itself below $`i`$. For each such class
add the following contribution, minimized **separately** over all
integer values $`w=w(J)`$ allowed by (4).

* When $`J=A`$, vertex $`i`$ is itself in a minimal class. It pays
  $`w-c_i`$ strict upper vertices by the first rule. Its parents among
  them are precisely the $`p`$ copies of $`[k]`$ in $`L`$, so subtract the
  exact payments using $`|A|,w,c_i`$. For the second rule when
  $`|A|=4,c_i=2,w=3`$, add $`421`$ if $`d([k])>1`$ and subtract $`421`$
  otherwise. In the former case the other class member is a parent
  of $`i`$. In the latter case this subtraction bounds any payment by
  $`i`$ to the other member.
* When $`J\subsetneq A`$ the class consists of all copies of masks
  $`M\in R`$ with $`M\cap A=J`$. Let $`c`$ be its size. The class sends to
  $`i`$ the average over these copies of $`Q(|J|,w,c)`$ with the prescribed
  replacements by $`P(w,c)`$. For a lower bound use the replacement
  whenever $`|J|=1`$ and $`3\le |M|<k`$. Indeed if $`i`$ is a parent of
  the corresponding vertex $`j`$ then $`M`$ has size $`|A_j|`$ between
  three and $`k-1`$, and $`P(w,c)\le Q(1,w,c)`$.

For the first minimal class processed only, include also the term
```math
\frac b{c_i}\big(hw+\max(0,h-1)\big)
```
in the contribution **before** minimizing it. Here $`h`$ is the number
of edges in $`H=\{e\in A:D_i\subseteq e\}`$. Every position in $`H`$
belongs to every $`J`$ considered, since each vertex in the corresponding
class lies in $`D_i`$. Thus all edges in $`H`$ contain the same $`w`$ vertices
common to the edges of this first $`J`$. As the edges are distinct, at
most one has size exactly $`w`$. This term therefore bounds from below
the remaining part of $`bB_i`$, namely $`(b/c_i)\sum_{e\in H}|e|`$.

## Integer verification

The [checker](../code/verify-local6.cpp) minimizes the resulting lower
bound, scaled by twelve and summed over the group. The factor twelve
clears all denominators since equivalence classes have size at most
four. The absent state contributes $`12 k_i x_i`$. The output is
```math
\begin{array}{c|r|r}
 k&\text{pairs }(R,p)\text{ tested}&\text{minimum}\\\hline
 3&168&216\\
 4&1\,516&192\\
 5&20\,934&216\\
 6&384\,116&168
\end{array}
```
Every group has at most $`2^k\le64`$ states, giving (2) since
$`168/(12\cdot64)=7/32`$.

For coverage, each position contains at most three vertices from
$`R`$. Order the positions greedily. First maximize the count from
$`R`$. Among ties, for each of its vertices in $`R`$ form the integer mask
of its occurrences in earlier positions. Sort these integers in decreasing
order, padding with zeros to length three. Maximize this triple in
lexicographic order. A complete instance always has such a numbering,
so the checker discards any new position which would have ranked ahead
of an earlier one at the time of that earlier choice.

At each position choose any number of existing vertices up to the
required count, then introduce fresh vertices for the rest. Existing
vertices with identical masks so far are interchangeable, so among
them take the required number in their current index order. Their
future occurrences can be permuted accordingly. Test every nonnegative
integer $`p`$ allowed by (4) with $`g_i\le2`$ and $`g_i=0`$ when $`k=6`$.
This covers every possibility up to relabelling, allowing repeated
tests. For each numbering the bound using the first minimal class in
integer mask order applies to that numbering.

The downset recursion processes the nonempty masks satisfying (3) in
increasing integer order, which respects strict inclusion. It either
includes the least remaining mask or excludes it and all its supersets.
The running value plus all negative remaining summands is a lower
bound, so a branch can be skipped when it cannot improve the current
minimum. All bit indices are below 64 and all signed quantities in
the sum fit in 64 bits. For instance each scaled summand has absolute
value below $`10^7`$, using at most eighteen other vertices and at most
six edges at the tested vertex.


---

[References](../references.md) · [Reproducible certificates](../code/README.md)
