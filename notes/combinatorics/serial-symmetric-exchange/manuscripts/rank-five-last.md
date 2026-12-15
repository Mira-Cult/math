# Prescribing the last exchange in rank five

**Theorem.** If $`A,B`$ are bases of a finite matroid and $`|A-B|\le5`$,
one may specify any one occurrence to be exchanged last in a
[full exchange](../README.md#the-open-problem). This includes rank
or corank at most five. For disjoint bases in rank five, it proves the
four-element prescription at that rank.

The proof uses a [finite support calculation](../code/rank_five_last.py)
with the same [local list](rank-six.md#the-local-test-on-three-rows)
as the unrestricted rank-six result. It uses neither the rank-six
enumeration nor its conclusion.

Contract common elements, inserting any exchanges of the two labeled
copies independently, last if so prescribed. When the specified element
is itself common we can use the [unrestricted result](rank-five.md)
on the remaining pair. Otherwise interchange the two bases if needed to
put the specified element $`f`$ in $`A`$. At ranks at most four, prescribe
the other elements of $`A`$ first using the [triple theorem](prescribed-three.md),
[Kotlar and Ziv, Theorem 3.3](../references.md#prescribed-and-composite-exchanges)
or symmetric exchange as appropriate. The last step is automatic.

Suppose there is a counterexample in rank five and restrict to
$`E=A\sqcup B`$. By the tight-set and
[defect-one reductions](regular-last.md#the-reduction) we have
$`2r_M(S)-|S|\ge2`$ for $`2\le |S|\le8`$, since both smaller minors in
the reductions have the prescribed-last property. Use the
[replacement array](rank-six.md#constraints-on-the-array) with
$`P_i,Q_i`$ recording the exchanges for row $`i`$ in $`M,M^*`$,
respectively. Every row has a $`3`$, every union of $`k`$ row supports in
either bit has size at least $`k+2`$ for $`k=1,2,3`$, and
$`|P_i\cap Q_j|\ne1`$ for $`i\ne j`$. The proofs for rank six apply
unchanged, since the set $`(A-I)\cup(B-N)`$ there has at least two
elements also for $`k=3`$.

Write
```math
 W=P_f\cap Q_f,\qquad L=P_f-Q_f,\qquad R=Q_f-P_f.
```
For each $`i\ne f`$, exchange the three rows outside $`\{f,i\}`$ serially.
Neither unused column can belong to $`W`$. Otherwise its exchange with
$`f`$ is a feasible singleton and the complement of that singleton gives
the fourth step, leaving $`f`$ last. Thus the two unused columns form
a feasible pair on rows $`f,i`$ avoiding $`W`$. In the rank-two projections
each matroid needs at least one column whose support contains $`f`$.
So the pair comprises one member of $`L`$ and one of $`R`$. The member of
$`L`$ must have $`i`$ in its second support and that of $`R`$ must have $`i`$
in its first. In particular $`L,R`$ are nonempty, and
```math
 P_i\cap R\ne\varnothing,\qquad Q_i\cap L\ne\varnothing\qquad(i\ne f).
```
With both supports of $`f`$ of size at least three, the first row is,
up to interchanging the two bits and permuting columns, one of
$`01233,11223,12233,12333`$.

Call a three-by-three array *bad* if it belongs to the local list
of 1854 patterns permitting a feasible nonserial triple. We use two
more tests.

1. For $`i\ne f`$ and a column pair $`J`$ meeting $`W`$, if the two supports
   on $`\{f,i\}\times J`$ each have a unique perfect matching, then
   the complementary three-by-three array must be bad. Indeed these
   unique matchings force feasibility in the two rank-two projections.
   The pair can be reached by a swap of $`f`$ with a member of $`W\cap J`$
   and then the remaining swap. If its complement were serial, follow
   that path and then the complements of the two swaps in reverse,
   exchanging $`f`$ last.
2. For **each** $`c\in W`$ and $`b\in B-W`$ there must be an $`i\ne f`$ for
   which the complementary array to $`\{f,i\}\times\{c,b\}`$ is bad.
   After exchanging $`f`$ with $`c`$, symmetric exchange supplies a mate
   for $`b`$. This mate cannot be $`c`$, since exchanging $`c`$ with $`b`$
   would make the original exchange of $`f`$ with $`b`$ feasible. Hence
   the mate is some $`i\in A-f`$. We again have a two-step path starting
   with $`f`$, so its complement is feasible but not serial.

The [enumeration](../code/rank_five_last.py) fixes each of the four first
rows. It lists all allowable other rows, including the conditions involving
the first row. It appends four of them with repetition allowed, checking
all pair and triple support conditions. We may sort the four rows and
the columns lexicographically, by taking the least row-major array with
$`f`$ first. Adjacent columns whose prefixes are still equal must therefore
remain in order at the next row. The two tests use the complementary
three-by-three arrays on all ten column pairs and four choices of omitted
ordinary row. The resulting counts are as follows.

| First row | Possible other rows | Candidate arrays | After test 1 | After both |
| --- | ---: | ---: | ---: | ---: |
| 01233 | 100 | 96074 | 0 | 0 |
| 11223 | 169 | 756249 | 264 | 0 |
| 12233 | 150 | 468928 | 7 | 0 |
| 12333 | 121 | 212433 | 1 | 0 |

This excludes every possible counterexample.
