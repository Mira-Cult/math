# Prescribed cuts through binary rank seven and full exchange through rank eight

**Theorem.** Let $`A,B`$ be bases of a finite binary matroid.

1. If $`|A-B|\le7`$, for every $`X\subseteq A`$ there is a
   [full exchange](../README.md#the-open-problem) moving the elements
   of $`X`$ first in some order.
2. If $`|A-B|\le8`$, there is a full exchange.

In particular these conclusions hold for rank or corank bounded by
seven and eight respectively. It follows that **eight is the smallest
binary rank where a prescribed set of four can fail even as a prefix**.
The [rank-eight example](prescribed-four.md#a-binary-example-of-rank-eight)
attains this bound. Over unrestricted matroids the minimum is
[seven](rank-six-pair.md).

We may contract common elements and insert the swaps of their labeled
copies separately on the prescribed sides of the cut. Restrict to the
union of the remaining disjoint bases of rank $`n`$. Part 1 needs only
$`n=7`$ by the [general rank-six cut theorem](rank-six-triple.md).
We may suppose the matroid has no parallel pair, since such a pair
gives a [tight set](full-cut.md) and we can solve the two smaller
instances with their induced cuts. The same holds in the dual, since
duality preserves the feasible complementary pairs and their exchange
orders.

## The two search problems

Use $`A`$ as coordinate basis, writing the representation as
$`[I_n\mid D]`$ and putting $`G=D^{-\mathsf T}`$. The second matrix gives
the same coordinates in the dual. A pair of subsets of rows and columns
of equal size is feasible if and only if the corresponding square
submatrices in **both** $`D,G`$ are nonsingular. This follows by expansion
along the retained identity columns. The row and column weights of
both matrices are the four kinds of fundamental support sizes used in
the [general rank-seven proof](rank-seven.md).

For part 1 all these weights are at least two by the parallel-pair
reduction. We test every one-sided prescription of size one, two or
three. This gives every size by reversing both orders, since reversing
prefixes takes complementary sets and preserves both basis conditions.

For part 2 we are left with $`n=8`$. First suppose a support has size
$`k\le4`$. Permuting the roles of the bases and taking the dual if
necessary, write this support as $`C=Q_f`$ for $`f\in A`$. Choose any
symmetric mate $`c\in C`$. By part 1, in $`M/f\setminus c`$ the bases
$`A-f,B-c`$ admit a full ordering with $`C-c`$ first on the second side.
Use the [fundamental circuit lift](rank-seven.md#moving-a-fundamental-circuit-first).
Its proof through $`k=3`$ uses only the existence of this ordering
and is independent of the ambient rank. For $`k=4`$ use the
[four-column test](rank-seven.md#four-columns) up through its list
of 19 surviving quadruples. The two rank-four projections, the four
rank-three matroids, the cut condition and the test for disjoint
reachable triples are exactly the same. Indeed the only outside sets
are contracted or deleted, and the required cut is again on three
columns. Every surviving quadruple has exactly two mates for $`f`$.
But the number of mates is odd, since the dot product of row $`f`$
of $`D`$ and row $`f`$ of $`G`$ equals $`1`$ over the binary field. This proves
part 2 whenever a support has size at most four. We do not use the
subsequent tests involving the number of outside rows.

It remains to consider binary $`8\times8`$ matrices for which the rows
and columns of $`D,G`$ all have weight at least five. Here we test the
stronger conclusion that any one occurrence can move first in a
full ordering.

## Enumeration

The [program](../code/binary_full.cpp) performs both tests as follows.

* Row and column permutations are independent. Also any of
  $`D,D^{\mathsf T},G,G^{\mathsf T}`$ may be used as the first test
  matrix. Interchanging the two matrices gives the same tests, and
  transposing both merely interchanges rows and columns. The program
  checks prescriptions on **both** sides.
* For each of the four choices take the histogram of row weights,
  with lightest rows first. Require that the histogram of $`D`$ be
  lexicographically greatest, allowing ties. A base-sixteen integer
  suffices since the counts are at most eight. We generate $`D`$ with
  minimum row weight two or five, respectively. The histogram test
  then also enforces this minimum for the other three choices.
* Order rows by nondecreasing weight. Among row permutations preserving
  this condition and all column permutations choose the lexicographically
  least row-major word, with most significant bit first within a row.
  Then rows of the same weight are in increasing binary order, and
  columns are in increasing lexicographic order. Equality of full rows
  or columns would contradict invertibility. We generate rows in this
  order, allowing a row only if it is nondecreasing on every run of
  columns whose prefixes are still tied. Thus a first row of weight
  $`w`$ has its ones in the $`w`$ low bits. At completion we discard
  singular matrices and perform the histogram comparison.
* To check a prescription, search recursively over pivots having a one
  in both matrices. Take the next row from the prescribed set while any
  remain. In each matrix clear the chosen column on the other active
  rows by binary row addition, then remove the pivot row. These are
  Gaussian elimination steps for the two submatrices chosen so far.
  Cleared columns stay zero, so successful paths certify both tests at
  every prefix and use each occurrence exactly once.
* A successful path certifies every row and column prefix and also
  their respective complements by reversal. Mark all these sets.
  For each still unmarked prescription perform the search, transposing
  both matrices for column prescriptions. Any failure raises an error.

The [reproduction counts](../code/README.md#binary-ranks-seven-and-eight)
include the number of successful search calls, which depends on how
the search orders the pivots and uses previous certificates. There
are no failing prescriptions in either test.
