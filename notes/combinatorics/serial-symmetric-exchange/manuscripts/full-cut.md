# A prescribed cut in a full exchange

**Theorem.** Let $`A,B`$ be bases with $`|A-B|\le5`$. For every subset
$`X\subseteq A`$ there is a [full exchange](../README.md#the-open-problem)
in which the elements of $`X`$ move first, in some order.

As usual we can contract common elements and insert the exchanges of
their two labeled copies on the prescribed sides of the cut. Work with
disjoint bases and restrict the matroid to their union $`E`$. Reversing
both orders of a full exchange is allowed by complementation, so it
suffices to handle $`|X|\le |A|/2`$. Rank zero is immediate. In positive
rank the empty set and singletons follow from the [prescribed-last result](rank-five-last.md). This leaves a
specified pair in ranks four and five.

In a smallest counterexample there is no nonempty proper set $`S`$
with $`2r(S)=|S|`$. Indeed in this case the two bases restrict to bases
of the restriction to $`S`$ and their remaining parts are bases of the
contraction by $`S`$. Solve the smaller instances with the induced cuts.
Perform both prescribed parts and then both remaining parts. All states
lift since every union of a basis of the restriction and one of the
contraction is a basis of the original matroid.

Use the [support array](rank-six.md#constraints-on-the-array) with
the prescribed pair in its first two rows. As in the rank-six argument,
every row contains a $`3`$, both supports have size at least two, every
two rows have support union of size at least three in each bit, and
$`|P_i\cap Q_j|\ne1`$ for different rows $`i,j`$. The size bounds here
use $`2r(S)-|S|\ge1`$ for nonempty proper $`S`$. All four conditions apply
also to the transpose.

Apply [prescribed triples](prescribed-three.md) or
[Kotlar and Ziv, Theorem 3.3](../references.md#prescribed-and-composite-exchanges)
to the complementary rows. The two columns left over make a feasible
pair with the first two rows. That pair cannot contain a $`3`$, since its
single exchange followed by the other swap and then the reversed
complements of the given path would supply the desired cut. Hence the
first two rows include the column types $`(1,2)`$ and $`(2,1)`$, since
both projections on those rows require a basis and each column has
disjoint nonempty supports.

For every pair of columns whose subarray on the first two rows contains
a $`3`$ and admits a unique perfect matching in each bit, the corresponding
pair is feasible and serial. Its complementary subarray must therefore
admit a feasible nonserial pair or triple. For two remaining rows the only
possibilities have column types $`(1,2),(2,1)`$ in either order. For three
remaining rows we use the [list of 1854 patterns](rank-six.md#the-local-test-on-three-rows).

The [calculation](../code/full_cut.py) lists the rows, selects the first
two by adjoining any multiset of the remaining column types to the two
required types and sorting columns by their first two entries, and
appends the remaining rows in lexicographic order with repetition allowed.
It checks all row and row-pair conditions, the indicated complementary
subarrays and then the transpose conditions. The counts are

| Rank | Possible rows | First two rows | Arrays before transpose test | Survivors |
| ---: | ---: | ---: | ---: | ---: |
| 4 | 115 | 18 | 0 | 0 |
| 5 | 626 | 174 | 11 | 0 |

Thus every prescribed cut can be achieved.

## One symmetric mate in rank six

The preceding theorem suffices to prescribe a last element $`f`$ in rank
six if it has a unique symmetric mate $`c`$. More generally, in any rank
let $`f\in A`$, $`c\in B`$ be unique in this sense, and set
```math
 L=\{b\in B-c:A-f+b\text{ is a basis}\},\qquad
 R=\{b\in B-c:B-b+f\text{ is a basis}\}.
```
The sets $`L,R`$ are disjoint. In $`N=M/f\setminus c`$ use the bases $`A-f,B-c`$.
A full exchange in $`N`$ moving all elements of $`R`$ before any member
of $`L`$ suffices. In rank six such a solution follows by making $`R`$
the initial cut on the $`B-c`$ side.

Indeed exchange $`f,c`$ first, then follow this solution. The evolving
second basis contains $`f`$ and is therefore a basis by contraction.
The first basis has form $`D+c`$, where $`D`$ is a basis in $`N`$.
Until any member of $`L`$ moves, $`D`$ lies in the hyperplane spanned by
$`A-f`$, and $`c`$ lies outside that hyperplane. Once all of $`R`$ has
moved, $`D`$ contains $`R`$, and $`f`$ is spanned by $`R+c`$ by its fundamental
circuit in $`B+f`$. Hence $`D+c`$ spans $`D+f`$, a basis. These cases cover
every step. Reversing both orders puts $`f`$ last.
