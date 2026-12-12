# Rank six by a finite support calculation

**Theorem.** For any two bases $`A,B`$ of a finite matroid with
$`|A-B|\le6`$, [Gabow's orderings](../README.md#the-open-problem)
exist. This includes every matroid of rank or corank at most six.

This proof uses a [finite enumeration](../code/rank_six.py). We first
reduce a counterexample to a six-by-six array recording only the two
individual replacement tests. Prescribing *complementary* triples will
force a restricted pattern on three columns of each row triple.
The enumeration leaves one array up to relabeling and duality. It admits
an explicit full exchange.

## Reductions

Contract the common elements. A solution lifts by keeping these
elements in both bases, swapping the two labeled copies of each in
a separate step. This leaves rank $`|A-B|`$, which is at most both
the rank and the corank of the original matroid. We can therefore
assume disjoint bases and restrict the matroid $`M`$ to their union
$`E=A\sqcup B`$. Call the members of $`A`$ rows and
those of $`B`$ columns. For equally sized $`I\subseteq A`$, $`J\subseteq B`$
call $`(I,J)`$ feasible if $`A-I+J`$ is a basis of both $`M`$ and $`M^*`$.
This tests both evolving bases because they are complementary. Thus
$`(I,J)`$ is feasible exactly when $`(A-I,B-J)`$ is. Call $`(I,J)`$ serial
if one can reach it from the empty pair by adding one row and one column
at each step through feasible pairs. A serial pair and its serial
complement give the full exchange by following one path and then the
complements of the other path in reverse.

Suppose there is a counterexample. Ranks below six are covered by
the [rank-five result](rank-five.md) and the
[prescribed triple theorem](prescribed-three.md), since in rank four the
remaining pair after three steps exchanges automatically. The same
argument for lower ranks uses a prescribed pair
[Kotlar and Ziv, Theorem 3.3](../references.md#prescribed-and-composite-exchanges)
or single-step symmetric exchange. Hence $`M`$ has rank six.

We claim that
```math
2r_M(S)-|S|\ge2\qquad (2\le |S|\le10).
```
Defect zero reduces to smaller ranks by restriction and contraction.
For defect one, replacing $`M,S`$ by $`M^*,E-S`$ if necessary, the odd size
of $`S`$ is three or five. Use the
[defect-one reduction](regular-last.md#the-reduction). Its outer minor
needs an unrestricted full exchange since no last element is prescribed
here. Its inner minor, of rank $`r_M(S)\le3`$, needs one specified element
last. In rank three prescribe the other two elements of its basis first
using Kotlar and Ziv's theorem. In rank two use one-step symmetric
exchange. This proves the claim.

## Constraints on the array

For a row $`i`$ let $`P_i`$ be the columns $`j`$ such that $`A-i+j`$ is a basis
of $`M`$. Define $`Q_i`$ in the same way for $`M^*`$. Encode each entry as
$`[j\in P_i]+2[j\in Q_i]`$. The array satisfies the following conditions.

1. Each row has an entry $`3`$, by symmetric exchange.
2. For any $`t=1,2,3`$ rows the union of their $`P_i`$ has size at least
   $`t+2`$, and likewise for $`Q_i`$. Indeed if $`I`$ is the row set and $`N`$
   the union, every column outside $`N`$ lies in the closure of $`A-I`$
   by its fundamental circuit. The set $`(A-I)\cup(B-N)`$ has rank
   $`6-t`$ and defect $`|N|-t`$. Its complement has size at least two by
   condition 1, so the claim applies.
3. For distinct rows $`i,k`$ one has $`|P_i\cap Q_k|\ne1`$. The sets
   $`P_i+i`$ and $`Q_k+k`$ are a cocircuit and a circuit of $`M`$.
4. For every row triple $`X`$ there is a column triple $`Y`$ such that
   $`(X,Y)`$ is feasible but not serial. Indeed the prescribed triple
   theorem gives a serial exchange of $`A-X`$ for some $`B-Y`$. Feasibility
   follows by complementation, and seriality on $`X,Y`$ would complete
   the path.

The same conditions apply after transposing the array. To see the precise
orientation, interchanging $`A,B`$ transposes the array with the two bits
interchanged, since the complementary one-element replacement tests are
dual. Also interchanging $`M,M^*`$ interchanges the two bits.

## The local test on three rows

Given $`X,Y`$ as in condition 4, contract $`A-X`$ in $`M`$ and separately
in $`M^*`$, then restrict both matroids to $`X\cup Y`$. In the two
rank-three matroids $`P,Q`$ so obtained, $`X`$ and $`Y`$ are common bases,
and the three-by-three subarray is exactly the replacement array on
$`X`$ in these matroids.

For a rank-three matroid on $`X\cup Y`$ with these bases, record two
graphs on $`X\times Y`$. The forward graph records replacements
$`X-i+j`$ that are bases. The reverse graph records $`Y-j+i`$ that are
bases. Intersect the two forward graphs of $`P,Q`$ and likewise the two
reverse graphs. If there are disjoint edges, one in each intersection,
then the forward edge gives the first swap and the reverse edge the last.
Use the remaining row and column in the middle. Conversely any serial
exchange of the triple gives two such edges.

Consequently every three rows must contain on some three columns an
array from the following finite list. Enumerate all rank-three matroids
on two given three-element bases, then take all ordered pairs for which
the two graph intersections have no disjoint edges. Retain their forward
replacement arrays. No compatibility with the rest of a putative rank-six
matroid is required to generate this list.

## Enumeration and the remaining cycle

Here is the precise calculation implemented in
[rank_six.py](../code/rank_six.py).

* There are eighteen optional triples besides the two given bases,
  nine forward and nine reverse replacements. Check all $`2^{18}`$
  families by the basis exchange axiom. There are 487 matroids. Testing
  their ordered pairs as above gives 1854 distinct forward arrays.
* List the 1744 length-six rows meeting conditions 1 and 2 for $`t=1`$.
  Sort both rows and columns of the sought matrix lexicographically.
  This loses no case, since the lexicographically least row-major
  matrix under row and column permutations has both orders.
* Append rows in nondecreasing order, allowing repetitions. For adjacent
  columns whose prefixes are still equal, require their next entries
  in nondecreasing order. Check conditions 2 and 3 as soon as the rows
  involved have been chosen. For each pair of rows keep the possible
  third rows giving a listed forward array on at least one column
  triple. Intersect these tests as each row is added. The program uses
  bit sets of row indices for these operations.
* At lengths zero through six the numbers of surviving ordered prefixes
  are $`1,29,4998,85696,109727,39351,7344`$. Check the same conditions
  on the transpose at length six. Three arrays remain. By labeling
  each column by the row of its unique $`3`$, and permuting the rows
  together with these labels, the program checks that all three have
  the following form up to interchanging $`P,Q`$. With indices modulo
  six, $`j\in P_i`$ for differences $`j-i\in\{0,1,5\}`$ and $`j\in Q_i`$
  for $`j-i\in\{0,2,3,4\}`$.

Use row order $`012354`$ and column order $`051234`$. On each of the first
and last one, two and three positions, each of the two support graphs
has a unique perfect matching, directly by the difference lists.
This suffices for feasibility. Indeed in the corresponding projection
of one matroid, a column with just one neighbor is parallel to that
basis element. Such a column always exists in a bipartite graph with
a unique perfect matching, since otherwise following nonmatching edges
from columns and matching edges back would give an alternating cycle.
Contract that pair's basis element and use the corresponding column
in its place. The remaining replacement supports lose just its row,
and the smaller graph still has a unique perfect matching. Induction
therefore gives a basis in each projection. By complementation these
checks cover all prefixes of the two orders. This contradicts the assumed
failure and finishes the proof.
