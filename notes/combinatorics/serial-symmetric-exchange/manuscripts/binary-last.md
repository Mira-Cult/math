# Prescribing the last exchange in three classes of binary matroids

**Theorem.** Let $`M`$ be a finite binary matroid. Suppose at least one of
the following conditions holds.

1. The rank or the corank is at most five.
2. The branch-width is at most three.
3. At least one of $`P_9,P_9^*`$ is absent as a minor.

For any two bases of $`M`$, and any one occurrence
in these bases, [Gabow's orderings](../README.md#the-open-problem)
exist with this occurrence exchanged last. Here $`P_9`$ is the matroid in
[DW, Figure 1](../references.md#prescribed-and-composite-exchanges).

The small-rank and branch-width proofs are direct. In a minimal counterexample the tree
would display neighboring four-element circuits that are also cocircuits.
We will replace their union by two columns of a smaller minor, so that
the exchange order on every outside element is preserved. The excluded
minor case then uses the structure theorem of Ding and Wu.

## Reductions

Write $`r`$ for the rank of the whole matroid and $`r^*`$ for dual rank.
Branch-width at most three means that a tree with leaves indexed by the
ground set and all internal degrees three displays only cuts $`S,E-S`$ with
```math
\lambda(S)=r(S)+r(E-S)-r=r(S)+r^*(S)-|S|\le2.
```
Thus the width convention is $`\lambda+1`$. We include ground sets of size
at most one by convention. This condition is self-dual and minor-closed.
Deleting a leaf and suppressing its degree-two neighbor restricts the
cuts. Deletion cannot increase their connectivity, since a drop in whole
rank forces the same drop on the side of the deleted element. Contraction
follows by duality.

Each of the three classes is closed under minors and duality. Choose a
counterexample of smallest ground-set size among all matroids in the
theorem. Denote the bases by $`A,B`$ and the specified occurrence by $`h`$. Delete elements outside these bases and contract their intersection.
A solution after contraction lifts by keeping the intersection in both bases
and exchanging the paired common labels at the beginning, except that a
specified common label is saved for the end. When the designated label
disappears in contraction, any full ordering suffices in the smaller instance.
Hence $`E=A\sqcup B`$ with $`|A|=|B|=r`$. The hypotheses are closed under
duality, and the two evolving sets are bases in the dual exactly when they
are bases in the original, as they are complementary.

Ranks one and two are immediate as in the [regular proof](regular-last.md#application-to-regular-matroids).
By the [tight-set and defect-one reductions](regular-last.md#the-reduction)
we have
```math
2r(S)-|S|\ge2\qquad (2\le |S|\le 2r-2).
```
Indeed equality $`2r(S)=|S|`$ would allow independent solutions on the
restriction and contraction, performing the part containing $`h`$ last.
Defect one requires an odd size, so the cited reduction applies to smaller
minors, taking the dual when needed. In particular the matroid has no
parallel pairs or triangles and is 3-connected, since the two defects
across a cut sum to $`2\lambda(S)`$ and there is no loop or coloop. Dually
there are no series pairs or triads.

## The small binary case

Write the representation as $`[I\mid D]`$, with $`I`$ indexed by $`A`$ and
$`D`$ indexed by $`B`$. The matrix $`D`$ is invertible. Each column has weight
at least three, and distinct columns have Hamming distance at least two.
Indeed a violation gives a dependence of size at most three with the help
of identity columns. The same holds for rows by the dual representation
$`[D^{\mathsf T}\mid I]`$. This rules out rank three. In rank four
the sets of zero positions in the columns are necessarily the four distinct
singletons.

In rank five these zero sets are distinct and have size at most two. Draw
the two-element sets as edges on the five row indices. Degrees are at most
two, by the row weight bound. No singleton can meet an edge, or coexist
with an empty set, by column distances. An even cycle is impossible since
its columns would sum to zero.

If there is an empty set, the four edges have no vertex of degree one,
since its row would differ in at most one place from its neighbor's row.
Thus they form a forbidden four-cycle. Otherwise, after removing the
singleton vertices the number of remaining vertices equals the number
of edges. The remaining graph is a union of cycles. Five singletons give
a singular matrix, since every row has even weight. Thus the only cases
are a five-cycle and a triangle with two singletons.

The table gives a path in each case. A string in the first
column lists the zero positions of one column of $`D`$, in order, with
indices starting at zero. For each row of the table, permute the rows and
columns of $`D`$ according to the two orders. The leading and trailing
principal determinants of each size from one through $`r-1`$ are all
$`1`$ over $`\mathbb F_2`$, by direct expansion. These are exactly the two
mixed-basis tests at each proper prefix.

| Zero sets in column order | Order of $`A`$ | Order of $`B`$ |
| --- | --- | --- |
| 0, 1, 2, 3 | 0123 | 1032 |
| 01, 12, 23, 34, 40 | 01243 | 21340 |
| 0, 1, 23, 34, 42 | 01234 | 20341 |
| 0, 1, 23, 34, 42 | 02341 | 20314 |

The table allows every $`h`$. Simultaneous permutations in the singleton
case and rotations in the five-cycle act transitively on each of rows
and columns. With two singletons and a triangle, permuting the singleton
vertices and the triangle vertices independently acts transitively within
each type on both sides. The last two paths cover both types for the last
row and the last column. We conclude that $`r\ge6`$, ruling out the first class since $`M`$ also
has corank $`r`$.

## Binary branch-width at most three

Suppose that the matroid has branch-width at most three.
We work over $`\mathbb F_2`$, writing $`\langle X\rangle`$ for a column span.
A line means a one-dimensional subspace. A *quad* is a four-element
circuit that is also a cocircuit. For any quad $`Q`$, its complement spans
a hyperplane $`H_Q`$ and its four vectors sum to zero. Hence the pair sums
in $`Q`$ give the three nonzero vectors of
```math
T_Q=\langle Q\rangle\cap H_Q,
```
a plane. Each pair has the same sum as the complementary pair. The quad
is closed, since any other nonzero vector in its span is a pair sum and
would give a triangle. It is also closed in the dual.

### A quad meeting both bases twice

Suppose $`h`$ lies outside $`Q`$ and $`A,B`$ each contain a pair from $`Q`$,
with common sum $`t`$.
The outside sets $`X=A-Q`$ and $`Y=B-Q`$ each extend by $`t`$ to bases of
$`H_Q`$. Contract the pair from $`A`$ and delete the rest of $`Q`$. The minor
on the outside columns is represented in $`H_Q/\langle t\rangle`$.
It therefore has a path exchanging $`X,Y`$ with $`h`$ last by minimality. This
path lifts with the pairs held fixed, since a set of $`r-2`$ outside elements extends
by either pair exactly when it gives a basis in that quotient.

We must also transfer all four elements of $`Q`$. At each state, still
denoted $`X,Y`$, their spans meet $`T_Q`$ in lines different from
$`\langle t\rangle`$. If these lines ever agree, they agree at some state
before the end, since the end reverses the initial state. At such a
state exchange the two pairs by two swaps. For the intermediate pairs
we can choose the third line, different from both the common line and
$`\langle t\rangle`$, as their sum direction. The remaining outside path lifts with the pairs
reversed.

Otherwise the two lines are different throughout. They exchange places
at some step $`x\leftrightarrow y`$ with $`x\in X,y\in Y`$, since the final
state reverses the initial state and there are only two choices. Then
$`\langle X-x\rangle`$ misses $`T_Q`$ except at zero, being contained in
both consecutive spans on that side. Also $`Y+x`$ is a basis of $`H_Q`$,
since otherwise the span of $`Y`$ would not change. If this step uses $`h`$,
name the sides so that $`h=y`$. Write the current pairs as $`a,b`$ on the
first side and $`c,d`$ on the second. Replace the step by
```math
x\leftrightarrow c,\qquad a\leftrightarrow d,\qquad b\leftrightarrow y .
```
After either of the first two swaps, $`X-x`$ is extended by three elements
of $`Q`$, which span $`\langle Q\rangle`$, and $`Y+x`$ by one element outside
$`H_Q`$. Both sets are bases. The third swap reaches the next lifted state
with the pairs reversed. The replacement still moves $`h`$ last.
Therefore every quad avoiding $`h`$ must meet $`A`$ in an odd number of elements.

### Finding two adjacent quads

Every displayed cut with both sides of size at least two has $`\lambda=2`$
by 3-connectivity. A three-leaf side is impossible, since it would have
rank and dual rank three, giving $`\lambda=3`$. A four-leaf side must have
rank and dual rank three, so is a quad.

Root the tree at the leaf $`h`$. Take a deepest vertex with at least three
descendant leaves. Each child has at most two leaves, so this vertex
displays a quad $`Q`$. Its sibling has at most four leaves, because each
child of the sibling has at most two. Let $`S`$ be the sibling's leaf set.
The union $`Q\cup S`$ avoids $`h`$.
The cut displaying $`Q\cup S`$ exists and has at least four leaves on its
other side, since $`2r\ge12`$. A singleton $`S`$ would increase both rank and
dual rank of $`Q`$ by one, contradicting $`\lambda(Q\cup S)=2`$.

If $`|S|=2`$, then $`Q\cup S`$ has rank and dual rank four. Both elements
of $`S`$ lie outside $`\langle Q\rangle`$, so their sum is in $`T_Q`$ and
equals the sum of each of two complementary pairs of $`Q`$. With either
pair they give a four-circuit. The dual gives the same partition into
pairs, since a different partition would give a circuit and cocircuit
intersecting in three elements, impossible over $`\mathbb F_2`$ by
orthogonality. Thus $`S`$ and the two pairs of $`Q`$ form three disjoint
pairs, any two making a quad. Two pairs must meet $`A`$ in counts of the
same parity, contradicting odd intersection for their union.

The sibling must consequently display another quad $`R`$. Put $`P=Q\cup R`$.
It has rank and dual rank five, since each rank is at least five by
the defect bounds in both primal and dual, and their sum is ten. Each of
$`A,B`$ contains between three and five elements of $`P`$, with odd counts in each quad.
Hence, renaming the sides if necessary, $`A`$ contains one element of $`Q`$
and three of $`R`$, and $`B`$ has the opposite counts.

### Replacing the two quads by two columns

Let $`L=A-P`$, $`K=B-P`$, $`W=\langle P\rangle`$ and $`U=\langle E-P\rangle`$.
We have $`\dim W=5`$, $`\dim U=r-3`$ and $`\dim D=2`$ for $`D=W\cap U`$.
The planes $`T_Q,T_R`$ meet in a line. Indeed the two three-dimensional
quad spans sum to $`W`$, and each quad lies in the other's complementary
hyperplane. Write $`t`$ for the nonzero vector of that line. The sum
$`H=T_Q+T_R`$ has dimension three and equals $`W\cap H_Q\cap H_R`$.
The two hyperplanes impose independent conditions on $`W`$, as witnessed
by any element of each quad. Also $`D\subseteq H`$.

A four-set with one from $`Q`$ and three from $`R`$ is independent. Its span
meets $`H`$ precisely in $`T_R`$, since the three span $`\langle R\rangle`$ and
the single element is outside $`H_Q`$. In particular its span meets $`U`$
in $`T_R\cap D`$. This is a line, since the specific four-set in $`A`$
extends $`L`$, of size $`r-4`$, to a basis. Similarly the span of the opposite
four-set meets $`U`$ in the line $`T_Q\cap D`$. Write
```math
\langle a\rangle=T_R\cap D,\qquad \langle b\rangle=T_Q\cap D.
```
Then $`L+a,K+b`$ are bases of $`U`$, with $`a,b`$ new labels even if their
vectors coincide.

The matroid on the outside elements with these two additional columns
is a minor. Choose a pair from $`Q`$ whose sum $`u`$ lies outside $`D`$.
Contract this pair together with one element $`z`$ of $`R`$. Their span
meets $`H`$ exactly in $`\langle u\rangle`$, so it misses $`U`$ except at
zero. Identify $`U`$ with its image in the quotient. Each of the two
remaining $`Q`$ elements now represents $`b`$, since the image of $`T_Q`$
is the line of $`b`$ and a third $`Q`$ element is independent of the
contracted three. The partner of $`z`$ in $`R`$ with sum $`a`$ now represents
$`a`$. Retain one representative of each and delete the other elements of
$`P`$. By minimality exchange $`L+a,K+b`$ in this minor with $`h`$ last.

### Lifting the exchange

Until either added column moves, lift the minor states with the original
four-sets of $`P`$ on their respective sides. After both move, use the
reversed four-sets. The span calculation above guarantees these lifts.
We describe how to pass between them while leaving every outside element
in its given order.

If $`a,b`$ exchange with each other, replace that step by four internal
swaps. First exchange one element of $`R`$ in $`A`$ with one of $`Q`$ in $`B`$,
choosing the resulting pair sums as $`t`$ in $`Q`$ and any nonzero vector
of $`T_R`$ other than $`t`$ in $`R`$. The choices are independent, because
the partner of each singleton realizes all three sums. On both sides the
two pairs are independent together and their span meets $`H`$ exactly in
$`T_R`$. Indeed the two sums span $`T_R`$ and one representative from each
pair gives independent images modulo $`H`$. Thus both spans meet $`U`$ in
$`\langle a\rangle`$, compatible with both outside sets since the minor
swap works in both directions. Next swap a second original $`A`$ element
of $`R`$ with a second original $`B`$ element of $`Q`$. We now have the final
counts in each quad. Finish with a swap of the two unmoved elements in
each quad. Every choice with the final counts imposes exactly the final
lines on $`U`$, as shown above.

Otherwise $`a\ne b`$, since equal vectors in the two bases can only move
together. By symmetry take $`a`$ to move first. Between the two steps the
first outside set is a basis of $`U`$, and the second is a basis modulo $`D`$
since it extends by both $`a,b`$ to a basis of $`U`$. During this interval
it suffices to have three independent elements of $`P`$ on the first side
whose span meets $`D`$ trivially, and five independent elements on the
second, spanning $`W`$.

For three elements consisting of one from $`Q`$ and two from $`R`$, these
conditions hold if the $`R`$ pair sum avoids both $`a`$ and $`t`$. Indeed
their span meets $`H`$ in the line of this sum, which then lies outside
$`D`$. The complementary five comprise three elements spanning
$`\langle Q\rangle`$ and two of $`R`$ whose sum is different from $`t`$,
so the two spans meet only at zero. Likewise, with two from $`Q`$ and
one from $`R`$, it suffices that the $`Q`$ pair sum avoids $`b`$ and $`t`$.

At the step of $`a`$, send an original $`A`$ element of $`R`$ to the second
side for the specified outside element, choosing the $`R`$ pair sum to
avoid $`a,t`$. Perform these three internal swaps before $`b`$ moves.

1. Swap the singleton from $`Q`$ on the first side for another $`Q`$ element.
2. Swap one of the two remaining original $`A`$ elements of $`R`$ for a
   second original $`B`$ element of $`Q`$, making the $`Q`$ pair sum avoid
   $`b,t`$. This is possible by choosing the first and second incoming
   $`Q`$ elements together. The three pairs among the original triple
   realize all three sums.
3. Swap the last original $`A`$ element of $`R`$ for the original $`B`$
   singleton of $`R`$.

The first internal swap leaves the $`R`$ pair sum unchanged and the third
leaves the $`Q`$ pair sum unchanged. Thus the interval conditions hold
throughout. At the step of $`b`$, send the remaining original $`B`$ element
of $`Q`$ to the first side for the specified outside element. The four-sets
have now reversed exactly. In either case we have moved every element
once and preserved the last exchange of $`h`$, a contradiction.

## The excluded minor case

Thus our counterexample has branch-width at least four. By duality
suppose $`M`$ has no $`P_9`$ minor. Apply
[DW, Theorem 1.2, pp. 3–4](../references.md#prescribed-and-composite-exchanges).

* Regular matroids satisfy the [prescribed-last theorem](regular-last.md).
* The binary spikes $`Z_s`$, their duals and single deletions all have
  branch-width at most three. In $`Z_s`$ each of the $`s`$ legs forms
  a triangle with the tip, by the
  [spike definition in BMS-W, p. 4](../references.md#prescribed-and-composite-exchanges).
  Make the two elements of each leg neighboring leaves at one vertex
  of the tree. For a cut keeping every leg together, each side with $`k`$
  legs has rank at most $`k+1`$, by adjoining the tip and one element
  per leg. This gives $`\lambda\le2`$ since the total rank is $`s`$.
  Other cuts isolate a single leaf.
* Figure 2 of Ding and Wu gives $`Y_{16}`$ corank five. Corank cannot
  increase under minors, whereas the corank here is $`r`$.
* In their starfish construction, start with the cographic matroid of
  $`K_{3,n}`$ with $`j`$ added edges inside the three-vertex part, $`0\le j\le 3`$.
  It has $`3n+j`$ elements and rank $`2n+j-2`$. Each of $`t\ge 1`$ triangle
  3-sums with the Fano matroid adds one element and one rank, by the
  [3-sum formula in BMS-R, §2](../references.md#prescribed-and-composite-exchanges).
  Hence $`3n+j+t=2(2n+j-2+t)`$, or $`n+j+t=4`$. This gives $`r=n+2\le 5`$.

All alternatives give a contradiction. The proof uses Ding and Wu's
classification as an external theorem, including its computational
component described on p. 4. A binary counterexample to the prescribed-last property or to Gabow’s
assertion would have to contain both minors.
