# When scattered pattern counts preserve two positive variables

For [positive-fragment membership](../README.md#positive-fragment-membership) consider a pattern
$`S_1\cdots S_\ell`$ of subsets of the alphabet of
[padded windows](successor-membership.md#window-encoding).
Its count in $`D_r(w)`$ is the number of strictly increasing tuples
of $`\ell`$ positions with the $`i`$-th label in $`S_i`$. Two tuples
may share positions. Say the pattern satisfies the interval condition
if for every window letter $`a`$ the indices $`i`$ for which $`a\notin S_i`$
form an interval, possibly empty. Equivalently,

```math
S_j\subseteq S_i\cup S_k\quad (i\lt j\lt k).
```


**Theorem.** Suppose $`L`$ is a monotone language of finite words
over $`2^P`$ with $`P`$ finite. Fix $`r,h,d\ge1`$. If membership is
determined by the counts, truncated at $`h`$, of a collection of
patterns of lengths $`1`$ through $`d`$ satisfying the interval
condition on radius-$`r`$ windows, then $`L`$ has a predicate-positive
two-variable definition with order, successor and their structural
complements.

In particular this applies to arbitrary patterns $`S^i T^j`$ with at
most two constant runs, including overlapping $`S,T`$, and to all
scattered pairs. It extends [local threshold testability](ltt-preservation.md).
For every prescribed shape with at least three runs,
[one extra presence test can suffice for failure](pt-shapes.md).
For either shape of a three-run triple even exact window letters
suffice. These are statements about the whole class of languages
allowed by the tests. A specific language may still have a positive
two-variable definition when a pattern fails the interval condition.

## Ordinary rank

For $`1\le t\le h`$, the existence of at least $`t`$ distinct tuples
for a pattern is witnessed by the union of their positions. In
order these give a scattered word of length at most $`td`$ which
itself contains $`t`$ distinct matching tuples. Conversely the
presence of any such scattered word gives the $`t`$ tuples, even
if they share positions. Take a finite disjunction over these
words, using a strict chain with successive rebinding of the two
variables for each. Thus the ordinary order-only rank on windows
can be taken to be $`k=hd`$.

## A counting observation

Compare two words of labels with identical prefix and suffix
surrounding possibly different interiors. Suppose the prefix and
suffix each contain $`k`$ successive disjoint intervals each containing
all letters of a fixed nonempty alphabet $`A`$. Suppose the interiors
are partitioned into corresponding groups in order. In each group
the set of labels outside $`A`$ agrees on both sides. Each of those
labels occurs in each of $`k`$ successive disjoint intervals of the
group, with the same intervals serving for all these labels. Groups
entirely over $`A`$ require no such intervals. If both interiors use
only $`A`$, allow either to be empty.

We claim that every indicated count agrees up to threshold $`h`$.
Tuples using only exterior positions contribute identically. Given
a matching tuple on either side that uses an interior position, we
will construct at least $`h`$ matching tuples on **each** side.

The indices $`i`$ with $`S_i\cap A=\varnothing`$ form an interval,
as they are an intersection of intervals over $`a\in A`$. If it is
empty, put the entire tuple in the common prefix, using one successive
pass for each position. Otherwise split the pattern into the indices
before this interval, the interval itself, and the indices after it.

* If the first part meets the interior, put that whole part in the
  prefix using successive passes over $`A`$. Every set in it meets $`A`$
  and every later part was entirely after the prefix. If the last
  part meets the interior, put it in the suffix by the dual rule.
  Leave either part that does not meet the interior unchanged.
* For the middle part retain all exterior positions. Each interior
  position uses a label outside $`A`$. Copy those labels in their
  original groups and order, using one successive interval per
  copied label within each group.

These choices respect the order of all three parts. Use $`h`$ disjoint
batches of $`d`$ passes or intervals in every region where new positions
are chosen. This is possible since $`k=hd`$, and at least one position
is chosen anew, giving $`h`$ distinct tuples. This proves the claim.

## Repeating the transitions

We verify the first [bounded test](successor-membership.md#a-bounded-test).
Complementing the bits and the membership decision transports a
violation of the second to one of the first, since this just
renames window labels and reverses inclusion.

Suppose $`U`$ is accepted and $`Z`$ rejected in the first test.
Use the [sequence of loops](ltt-preservation.md#a-sequence-of-loops)
with its unchanged exteriors, actual loops $`L_i`$, lifted loops
$`B_i,C_i`$ and connectors $`E_i,F_i`$. As there use center letters,
writing $`b_i=B_i^N`$, $`c_i=C_i^N`$, $`l_i=L_i^N`$ with $`N\ge2r+1`$.
Choose walks $`W_i`$ from the base of $`B_i`$ to the base of $`C_i`$
and $`W'_i`$ in the reverse direction, both over $`A`$. Keep the same
exterior parts and intervening $`F_i`$ in both constructions.
For group $`i`$ use the following two expressions, suppressing the indices.

```math
\begin{array}{ll}
 x: & (b\,l\,c\,l)^k\, b\,l\,c,\\
 y: & (b\,l\,b\,W\,c\,l\,c\,W')^k\, b\,W\,c .
\end{array}
```


As in the [local threshold proof](ltt-preservation.md#saturating-both-kinds-of-transition),
$`x`$ lies above an accepted word obtained by repeating each actual
loop $`N(4k+3)`$ times in $`U`$, using the recorded state loops.
In $`y`$ raise $`l`$ between two $`b`$'s to $`b`$, and $`l`$ between two
$`c`$'s to $`c`$. The result is a valid walk, since each $`W'`$ goes
back to the base of $`B_i`$. Groups start and end with $`b_i,c_i`$,
so the joins through $`F_i`$ and to the exterior work as before.
The window word of this raised word and $`Z`$ have the same exterior
with the required guards and interiors entirely over $`A`$. Indeed
the joins in the raised walk preserve their vertices, so every
window at an interior join is still an edge of $`A`$. The unchanged
guards still supply the required complete passes on both sides. By the
counting observation the raised word is rejected. Thus $`x`$ is
accepted and $`y`$ rejected by monotonicity.

Finally compare $`D_r(x)`$ and $`D_r(y)`$ before the raise.
As in the [window check](ltt-preservation.md#checking-the-window-counts),
the exterior labels are unchanged and every interior label outside
$`A`$ must come from a window meeting a distinguished $`l_i`$.
Its center lies within the group. Such a window is either wholly
in $`l_i`$ or crosses exactly one of

```math
b_i\,l_i,\qquad l_i\,b_i,\qquad c_i\,l_i,\qquad l_i\,c_i .
```

Every one of these possibilities occurs within each repeated unit
in both words, using the following cuts for the intervals of centers.
Cut after $`r`$ letters of the initial $`b`$ in each repeated unit
and after $`r`$ letters of the $`b`$ starting the final tail. The
lengths of $`b,l,c`$ are at least $`2r+1`$, so the centers between
successive cuts see all four interfaces at every displacement
meeting $`l`$. In particular the last $`l\,b`$ in a unit of $`x`$ can
use the first $`r`$ centers of the next $`b`$. The tail introduces
no new interface with $`l`$. Connectors between groups contribute
only labels from $`A`$ and can be attached to a neighboring group.
The counting observation now applies to the $`k`$ intervals in
each group, contradicting the opposite decisions. This proves
the theorem. $`\square`$

In fact the proof only needs that the indices with $`S_i\cap A`$
empty form an interval for every nonempty alphabet $`A`$ of unpadded
edges with strongly connected incident graph. This is the only use
of the interval condition. Complementing the bits preserves the
class of these graphs.
