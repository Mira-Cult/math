# A prescribed pair in a full rank-six exchange

**Theorem.** If $`A,B`$ are bases of a finite matroid with $`|A-B|\le6`$,
any two specified members of $`A`$ can be exchanged first, in some
order, in a [full exchange](../README.md#the-open-problem).
Equivalently the pair can be exchanged last. The prescription is a set.

**Consequence.** Rank seven is the smallest rank allowing failure of
a serial exchange of four prescribed members of a basis. Indeed in rank six
put the complementary pair last. Smaller ranks follow from the
[full cut theorem](full-cut.md), and the
[rank-seven example](prescribed-four.md#a-rank-seven-example-over-the-four-element-field)
gives failure. More generally four prescribed elements admit a serial
exchange when $`|A-B|\le6`$. Contract the common elements and insert
exchanges of their labeled copies separately. If this leaves fewer
than four prescribed elements, use [prescribed triples](prescribed-three.md),
[Kotlar and Ziv, Theorem 3.3](../references.md#prescribed-and-composite-exchanges)
or symmetric exchange.

## Two projections

For the theorem, after contracting common elements use the
[prescribed-last result](rank-six-last.md) if fewer than two prescribed
elements remain, and the full cut theorem for differences at most five.
Thus work with $`E=A\sqcup B`$, disjoint bases of rank six. Write $`Y`$
for the prescribed pair, $`X=A-Y`$, and use the notions of
[feasibility and seriality](rank-six.md#reductions). Reversal follows
from complementation. Suppose that no full order starts with $`Y`$.

We have $`2r(S)>|S|`$ for every nonempty proper $`S\subset E`$.
Equality would permit the [tight-set reduction](full-cut.md) with
induced cuts of smaller ranks. Use the [support array](rank-six.md#constraints-on-the-array)
of one-element replacements, with bit supports $`P_i,Q_i`$ on row $`i`$
from $`M,M^*`$ respectively. Every row has an entry $`3`$ and
$`|P_i\cap Q_j|\ne1`$ for distinct rows $`i,j`$. The union of supports
in either bit on $`t`$ rows has size at least $`t+1`$ for $`1\le t\le4`$
by the same defect calculation, now using strict positivity. These
conditions also hold on the transpose.

Consider $`P=M/X`$ and $`Q=M^*/X`$ on $`Y\sqcup B`$, both of rank two.
Their complements of rank-one flats are respectively cocircuits and
circuits of $`M`$, so no two such complements, one of each kind, meet
in one point. Each rank-one flat has at most five elements since its
union with $`X`$ has rank five in the corresponding original matroid.
For a row $`x\in X`$, the complement of a $`P`$-flat of rank one cannot
meet $`Q_x`$ in one element, since $`Q_x+x`$ is a circuit of $`M`$.
The statement with $`P,Q`$ interchanged also holds.

A column pair $`J`$ is feasible on $`Y`$ exactly when it is a common
basis of $`P,Q`$. It is then serial on $`Y`$ exactly when $`Y\times J`$
contains a $`3`$. Such serial pairs exist by Kotlar and Ziv's theorem.

## Constraints on triples

For $`x\in X`$ and a column triple $`H`$, put $`T=X-x`$ and $`D=B-H`$.
Call $`D`$ restricted if $`H`$ contains a serial pair on $`Y`$.

* Each $`T`$ has a serial exchange with some $`D`$ by the prescribed
  triple theorem. The complementary $`(Y+x,H)`$ is feasible, so $`H`$
  spans both $`P,Q`$. Moreover $`D`$ is unrestricted. Otherwise start
  with a serial pair on $`Y`$ inside $`H`$, exchange $`x`$ next, and finish
  using the reversed complements of the given triple.
* If $`D`$ is restricted and $`(Y+x,H)`$ feasible, the same reasoning
  shows that the array on $`T\times D`$ belongs to the
  [list of 1854 patterns](rank-six.md#the-local-test-on-three-rows)
  admitting a feasible nonserial triple. Call these patterns bad.
* If $`D`$ is restricted and $`H`$ contains only one feasible pair $`J`$
  on $`Y`$, this bad pattern is required for **some** $`x`$.
  After reaching $`J`$, the remaining member of $`H`$ has a symmetric
  mate. A mate in $`J`$ would give another feasible pair in $`H`$, so
  some $`x\in X`$ works.

We sharpen the first condition for a column $`j`$ with just one $`3`$
on $`T`$. There must be a serial triple on $`T`$ using $`j`$. Start with
that entry and apply the [two-row avoidance lemma](rank-six-last.md#avoiding-a-column-in-a-two-row-exchange)
to the remaining two rows, avoiding the row label just moved to the
second basis. Its symmetric mates on those rows are precisely the
original mates there of $`j`$, so there are none.

A similar test applies when $`j`$ has a $`3`$ on $`X`$ and its support
in at least one bit on $`X`$ has size one. Start at this $`3`$ and
prescribe the three remaining rows of $`X`$. The label just moved to
the second basis has zero support in that bit on the three rows,
so it is a loop in the corresponding projection and cannot be used.
This gives a serial exchange on $`X`$ using $`j`$. Hence some feasible
nonserial pair on $`Y`$ must avoid $`j`$.

## Tests of feasibility

For a spanning $`H`$ in $`P`$, let $`C_P(H)`$ be the set of $`b\in H`$ with
$`H-b`$ a basis of $`P`$. This is its unique circuit. For a nonspanning
$`H`$ take $`C_P(H)=\varnothing`$. In $`M/(X-x)`$ the set $`H`$ is dependent
if $`a=|C_P(H)\cap P_x|`$ is zero and independent if $`a=1`$.
Indeed for nonspanning $`H`$ even adjoining $`x`$ cannot give rank three.
Otherwise consider the rank-two flat spanned by $`Y`$, which avoids $`x`$.
On this flat contraction of $`x`$ preserves rank. When $`a=0`$ the circuit
lies in the flat and stays dependent. When $`a=1`$ this circuit is
independent before contraction, since all but one of its members
form an independent set in the flat and one lies outside.
The circuit has rank one higher before contraction when $`a=1`$, so
it spans $`x`$ there. Hence $`H`$ also spans $`x`$, and its rank is one
higher than its rank two after contraction. This proves the assertion.
The same tests apply with $`Q,Q_x,M^*`$.

Independence of $`H`$ in $`M/(X-x)`$ is equivalent by complementation
to independence of $`D`$ in $`M^*/(Y+x)`$. The latter is impossible if
the $`Q`$ support graph on $`T\times D`$ has no perfect matching, by
Hall's theorem and the fundamental supports. It is forced by a
[unique perfect matching](rank-six.md#enumeration-and-the-remaining-cycle).
Apply also the dual version. Reject inconsistent answers in either
bit. Use the remaining possible and forced answers to test the
conditions on triples. For example if both bits are forced and $`D`$
is restricted, its array must be bad.

A second test uses the rank-three matroid $`L=(M/(X-x))|B`$.
It has rank three because $`B`$ spans $`M`$. Every flat of $`P|B`$ is a
flat of $`L`$, since adjoining $`x`$ before taking closure can only enlarge
the closure. Likewise $`L'=(M^*/(X-x))|B`$ has all flats of $`Q|B`$.
Their common bases $`H`$ are exactly the triples for which $`(Y+x,H)`$
is feasible. Thus for each $`x`$ there must be some pair $`L,L'`$ with
the indicated flats for which

1. some common basis $`H`$ gives an unrestricted $`D`$,
2. every common basis $`H`$ giving a restricted $`D`$ has a bad array on
   $`T\times D`$.

Finally fix a serial pair $`J`$ on $`Y`$. For every $`3`$ at $`(x,j)`$ in
$`X\times(B-J)`$, perform this single exchange **from the initial
bases**. The new array on $`(X-x)\times(B-J-j)`$ must be bad.
Indeed the endpoint $`(X,B-J)`$ is feasible, and a serial order of
the remaining triple would complete the desired cut by reversal.
At row $`i`$, column $`k`$ of the new array, each bit is determined
by independence for the two-by-two subarray on rows $`x,i`$ and
columns $`j,k`$ in that bit of the original array. Zero perfect
matchings force zero, one forces one, and the test leaves the bit
free for two matchings. Some bad array must fit all the forced bits.

## Finite enumeration

The [generator](../code/rank_six_pair.py) first supplies the 1854
patterns. It lists the two fixed rows by multisets of column types
up to interchanging the rows and duality. In each bit, zero-support
columns are loops and singleton supports are parallel to the indicated
row. Partition the columns with both rows in their support into all
possible remaining parallel classes. This gives the rank-one flats
of each projection including the loops. Test their sizes and
orthogonality, existence of a serial pair and existence of an
unrestricted $`D`$ with $`H`$ spanning both projections.

The [search](../code/rank_six_pair.cpp) tests all nonempty families
of triples on $`B`$ for rank-three basis exchange. For each listed basis
$`h`$ and $`e\in h`$, the set of labels unable to complete $`h-e`$ must
contain no listed basis. This is exactly the basis axiom. These
sets are the rank-two flats, whose pairwise intersections together
with the loop set supply the remaining proper flats. This gives
2053 matroids for the test of $`L,L'`$.

For each projection profile, assign the four remaining entries of
each column together. Maintain sets of the 256 possibilities, using
the single-column tests first. At each assignment enforce all column
union and pair tests and the required bad patterns as the involved
columns become available. Choose the column with the fewest remaining
possibilities, breaking ties by index. Sort the four rows
lexicographically in this assignment order, allowing equality.
This loses no case since the domain sizes used for the next choice
are invariant under permutation of the four rows, and sorting
restricts only the choices in the selected column.

For each omitted row $`x`$ keep track of triples $`D`$ already excluded
from being bad, including when one or two assigned columns occur
in no bad pattern. The pattern list permits arbitrary column
permutations. For each possible pair $`L,L'`$ passing condition 1,
condition 2 permits any subset of the triples outside its required
list. Take the union of these downward closed families using bit sets
and reject excluded sets outside the union. Check the remaining
row and orthogonality conditions on complete arrays, then the
feasibility tests on triples and finally the tests after a single
exchange. The counts are

| Projection profiles | Complete arrays | After row tests | After triple tests | Survivors |
| ---: | ---: | ---: | ---: | ---: |
| 63095 | 424766665 | 786410 | 574 | 0 |

This excludes every counterexample.
