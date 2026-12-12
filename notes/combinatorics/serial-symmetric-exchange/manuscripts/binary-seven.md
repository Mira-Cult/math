# Prescribing the last exchange in binary rank seven

**Theorem.** Let $`A,B`$ be bases of a binary matroid with $`|A-B|\le7`$.
One can prescribe any one occurrence to move last in
[Gabow's orderings](../README.md#the-open-problem). This includes
binary matroids of rank or corank at most seven.

This proof uses a [finite binary matrix calculation](../code/binary_last.cpp).
It only needs the prescribed-last property in lower ranks through
[rank five](rank-five-last.md).

Contract common elements and restrict to the two remaining bases.
The swaps of common labeled pairs can be inserted independently, saving
a specified one for the end. Work now with disjoint bases. Induct on
the rank $`n=|A-B|`$, which is bounded by both the original rank and
the original corank. It remains to consider $`n=6,7`$. By the
[tight-set and defect-one reductions](regular-last.md#the-reduction),
a counterexample would have no circuits or cocircuits of size at most
three. Indeed a pair of parallel elements gives defect zero and a
triangle gives defect one, and we can apply the same argument in the
dual. There are no loops or coloops.

Write the representation as $`[I_n\mid D]`$. Here $`D`$ is invertible.
Its columns have weight at least three and mutual Hamming distance
at least two, since otherwise at most three columns of the representation
would be dependent. The same holds for the rows by the dual
representation $`[D^{\mathsf T}\mid I_n]`$.

The calculation enumerates matrices meeting these row and column
conditions. Up to independent row and column permutations we may assume
both are lexicographically sorted. Indeed the least row-major matrix
in each orbit has this property. We append rows in strictly increasing
binary order, with the most significant bit first. Adjacent columns
whose prefixes agree must remain ordered in the new row. We enforce
the weight and distance conditions on rows when they are added and
on columns at completion. Gaussian elimination discards singular matrices.

For any ordered row and column selections, the two mixed-basis tests
at a prefix are nonsingularity of the corresponding square submatrices
of $`D`$ and $`D^{-\mathsf T}`$. The first test uses basis coordinates
of $`A`$ and the second uses those of $`B`$. The program checks every
possible first pair having a one in both matrices, skipping a pair if
both its row and column are already known to start successful paths.
It clears the pivot column by binary row addition in each matrix and
removes the pivot row. It searches recursively for a completion using
the same test. These operations are Gaussian elimination on the selected
prefixes. Previously cleared columns remain zero and cannot be selected
again. Thus the search tests the two required nonsingularity conditions
at every step and accepts only full paths.

| Rank | Complete matrices before elimination | Invertible matrices checked |
| --- | ---: | ---: |
| 6 | 5130 | 1648 |
| 7 | 6495367 | 2084618 |

In every case all row and column labels can be first. Reversing both
orders puts the specified occurrence last, as required.
