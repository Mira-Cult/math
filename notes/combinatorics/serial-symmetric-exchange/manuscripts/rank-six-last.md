# Prescribing the last exchange through rank six

**Theorem.** For any two bases $`A,B`$ with $`|A-B|\le6`$, the
[full exchange](../README.md#the-open-problem) can be arranged
with a specified occurrence first or last. In particular this holds
in rank or corank at most six.

Reversal of both orders interchanges first and last. Contract shared
elements, inserting any exchanges of their paired copies separately.
If a shared element is specified, use the [unrestricted result](rank-six.md)
on the remaining pair. We can assume the bases are disjoint and work on
their union. By the [rank-five prescribed-last theorem](rank-five-last.md)
we need only rank six. Write $`f\in A`$ for the element to be exchanged
first, interchanging the bases if necessary.

## Avoiding a column in a two-row exchange

We first give a lemma valid in every rank. Suppose two rows $`i,j`$
are prescribed and a column $`z`$ is a symmetric mate of neither. There
is a serial exchange of the two rows avoiding $`z`$.

Use the [rank-two projections](finite-test.md#projection-to-two-matroids)
$`P,Q`$ on $`\{i,j\}\cup B`$. The supports of $`z`$ on $`\{i,j\}`$ in the
two matroids are disjoint. If $`z`$ is a nonloop in both projections,
these supports must be opposite singletons.

Let $`D`$ consist of the columns other than $`z`$ that are nonloops in
both projections. Each row has a symmetric mate in $`D`$. Suppose there
is no common basis in $`D`$. Then $`D`$ is contained in a parallel class
in one of the two matroids. Indeed if two columns are independent
in one matroid, they must be parallel in the other. Every other column
is independent of at least one of those two in the first matroid, so
it belongs to the same parallel class in the other.

Write $`P`$ for the matroid in which $`D`$ is parallel and $`F`$ for the
rank-one flat containing $`D`$. Neither $`i`$ nor $`j`$ belongs to $`F`$, since
otherwise the other would have no symmetric mate in $`D`$. If $`z`$ is
a loop in either matroid, take $`G`$ to be the rank-one flat of $`Q`$
spanned by either row. Otherwise take $`G`$ to be the rank-one flat of
$`Q`$ spanned by the row in the $`Q`$-support of $`z`$. In all cases
$`F\cup G`$ contains every column, and excludes exactly one row.
This contradicts orthogonality of the two complementary cocircuits.

So there is a common basis in $`D`$. If no such basis admits a serial
exchange, it consists of two columns with opposite singleton supports
in the two projections. Every column in $`D`$ with a symmetric mate must
fail to form a common basis with either of these two columns, since we
could use that mate first. Thus it is parallel to one in $`P`$ and to the
other in $`Q`$, giving the same singleton support in both matroids.
Choosing one such mate for each row now gives a serial pair, a
contradiction.

## Two families of required patterns

Suppose a rank-six counterexample exists. The tight-set and
[defect-one reductions](regular-last.md#the-reduction) use only smaller
instances with prescribed last, so
```math
 2r_M(S)-|S|\ge2\qquad(2\le|S|\le10).
```
Use the [support array](rank-six.md#constraints-on-the-array) of
one-element replacements in $`M`$ and $`M^*`$. Conditions 1 through 3 there
hold in both orientations. The union size bound $`t+2`$ holds also for
$`t=4`$, since $`(A-I)\cup(B-N)`$ then still has at least two elements.
It is enough to check the bounds up to $`t=4`$ in one orientation
and the row and row-pair conditions in the opposite orientation.

Let $`W`$ be the columns with entry $`3`$ on row $`f`$, and put $`w=|W|\ge1`$.
Use the [local rank-three test](rank-six.md#the-local-test-on-three-rows)
to form two lists of three-by-three patterns. The ordinary list permits
a feasible but nonserial exchange. The second list permits a feasible
exchange with no serial order starting on the first row. To generate
the latter, require the forward edge to meet the first row when testing
for disjoint forward and reverse edges. Here are the two implications
we need.

* Every row triple containing $`f`$ has some column triple giving a
  pattern from the second list, with $`f`$ first. Indeed a serial
  exchange of the other three rows exists by the
  [prescribed triple theorem](prescribed-three.md). Its complement is
  feasible and must lack any serial order starting on $`f`$.
* Every column triple $`J`$ containing exactly $`w-1`$ members of $`W`$
  has some row triple **avoiding $`f`$** giving a pattern from the
  ordinary list. To see this, write $`B-J=\{c,b,d\}`$ where $`c\in W`$.
  Exchange $`f`$ with $`c`$. In these new bases neither $`b`$ nor $`d`$ is
  a symmetric mate of $`c`$. Such an exchange would give the original
  exchange of $`f`$ with that column. Apply the lemma to the prescribed
  pair $`b,d`$ in the new second basis, avoiding $`c`$ in the new first
  basis. This gives three exchanges starting with $`f`$ and using
  precisely the columns of $`B-J`$. Their complement is feasible, but
  if it were serial we could finish by reversing complements.

## Enumeration

The [program](../code/rank_six_last.py) generates the local lists from
the 487 rank-three matroids used in the unrestricted test. The ordinary
list has 1854 arrays and the list with specified first row has 13008.

For $`w\ge4`$ the program puts $`f`$ first and tests the first implication.
For $`1\le w\le3`$ it enumerates the transpose, puts $`f`$ in the first
column and tests the second implication using the transposed ordinary
patterns on the other five columns. In each case it appends rows in a
fixed order of two kinds, coded $`0,1`$. In the first case only the first
row has kind one. In the transposed case the rows in $`W`$ have kind one.
Thus the required triples of rows are precisely those whose kinds sum
to one in the first case or to $`w-1`$ in the second.

Within each kind the rows can be sorted lexicographically and the
columns can be sorted as well, except for the fixed first column in
the transposed case. Indeed take the lexicographically least row-major
matrix among all these permutations. The program allows repetitions.
It uses a bit set per kind for all permanent restrictions imposed by
rows already chosen. These include the union and intersection tests
and the local-pattern test on every required triple. Ordering tied
column prefixes constrains only the next row. After six rows it tests
the opposite orientation's row and row-pair conditions.

For each remaining array, in the original orientation, the program
finds a split into complementary pairs of triples. On at least one
half both support graphs have unique perfect matchings, giving
feasibility of the split as in the [rank-six argument](rank-six.md).
On each half it finds an entry $`3`$ and a containing two-by-two subarray
with unique perfect matchings in both bits. On the half containing $`f`$
it requires this entry to be in row $`f`$. The resulting two serial
triples give a full order starting with $`f`$.

| Row kinds | Complete arrays | After opposite checks | Without the path |
| --- | ---: | ---: | ---: |
| 100000 | 0 | 0 | 0 |
| 000001 | 3607 | 394 | 0 |
| 100100 | 683 | 1 | 0 |
| 110100 | 9835 | 16 | 0 |

This excludes all counterexamples.
