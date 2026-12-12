# High connectivity and the difference between the two exchange questions

The [prescribed-four obstruction](prescribed-four.md) persists for binary
matroids with arbitrarily high connectivity, even with just four elements
prescribed. For [Gabow's full ordering](../README.md#the-open-problem),
we give a different construction reducing the general question to
instances with high connectivity, girth and cogirth. The second construction
uses arbitrary finite matroids.

## How far a prefix may have to miss its target

Take a direct sum of $`t`$ copies of the binary rank-eight example. In each
copy choose the completion with full paths used in the
[supplementary enumeration](../code/README.md), and let $`X`$ be the
union of the $`t`$ prescriptions. Every exchange acts within one summand,
so each initial segment of any full ordering induces an initial segment
in each copy. Its set of exchanged rows must differ from $`X`$ in at
least one position per copy. At length $`4t`$ this requires at least
$`\lceil t/2\rceil`$ rows outside $`X`$.

In fact any full row order has at least $`t(t+1)/2`$ pairs in which a
row outside $`X`$ precedes a row in $`X`$. Choose, in each copy, a row
outside its prescription preceding the last prescribed row of that
copy. Such a row must exist by failure of the prescription. In the
order of these $`t`$ chosen rows, the $`j`$-th precedes at least $`t-j+1`$
of the indicated last rows. The distance bounds follow from the
obstruction alone. The full-path count in the enumeration ensures that
the choice of a full order is possible.

## Failure at arbitrarily high connectivity

The binary obstruction persists even with no proper nonempty tight set
in the union of the bases. In fact for every sufficiently large $`t`$ we
can obtain a binary matroid $`M`$ of rank $`n=8t`$ with a failing prescription
of size $`4t`$, and with
```math
 2r_M(S)-|S|\ \ge\ \min\{|S|,|E-S|,t/6400\}
 \qquad (S\subseteq E).
```
This also bounds the connectivity function
$`r_M(S)+r_M(E-S)-n`$ from below by the same quantity, by averaging
the bounds for both sides.

Write $`u_p,v_p`$ for the eight column pairs in the [binary example](prescribed-four.md#a-binary-example-of-rank-eight).
Independently choose uniform invertible $`t\times t`$ binary matrices
$`O_p`$. Replace each $`u_p,v_p`$ by the $`4t\times t`$ blocks
```math
 u_p\otimes O_p,\qquad v_p\otimes O_p^{-\mathsf T}
```
respectively, obtaining matrices $`U,V`$. Then $`UV^{\mathsf T}=I_{4t}`$.
Both rank bounds in the matrix criterion become $`2t`$, while the supports
on the blocks of $`L\cup R`$ are still disjoint for each column pair.
The same proof rules out serial exchange of the prescribed $`4t`$ elements.

Complete $`U`$ to $`D`$ by appending a uniform ordered row basis of
$`\ker V`$. As before, represent $`M`$ by $`[I_n\mid D]`$ and put
$`D'=D^{-\mathsf T}`$. Conditional on $`U,V`$, the bottom $`4t`$ rows
of $`D'`$ are a uniform ordered basis of $`\ker U`$, since inverse
transpose bijects the two sets of completions.

For any fixed nonzero row $`x`$ and any row $`y`$ of length $`n`$,
```math
 \Pr(xD=y)\le (2^t-1)^{-1}.
```
Indeed when $`x`$ uses the bottom rows their contribution is uniform on the
nonzero vectors of $`\ker V`$ conditional on $`U,V`$. Otherwise the result
in some label block $`p`$ is a fixed nonzero vector times $`O_p`$, since
the $`u_p`$ span dimension four. The bound also holds for $`D'`$ by symmetry.
The rows of $`[I_n\mid D']`$ span the orthogonal complement of the row space
of $`[I_n\mid D]`$ over $`\mathbb F_2`$. A union bound over both matrices
and at most $`(1600e)^{t/100}`$ binary pairs $`(x,y)`$ of total weight at most
$`t/100`$ shows that with probability tending to one neither row space has
a nonzero vector this small. Thus any set of size at most $`t/100`$ is
independent and its complement spans. This gives the desired inequality
for small sides.

For a subset $`S`$ with indices $`I,J`$ in the two blocks, we have
```math
 2r_M(S)-|S|=\operatorname{rank}D[I^c,J]
                    +\operatorname{rank}D'[I,J^c].
```
Indeed projecting off the occupied identity columns gives
$`r_M(S)=|I|+\operatorname{rank}D[I^c,J]`$. In the dual representation
$`[I_n\mid D']`$ the same calculation gives
$`r_{M^*}(E-S)=n-|I|+\operatorname{rank}D'[I,J^c]`$, and duality
gives $`r_{M^*}(E-S)=n-|S|+r_M(S)`$.

Suppose both sides have size at least $`t/100`$. Choose the one of
the two displayed submatrices containing at least $`2t`$ bottom rows.
If it has fewer than $`t/400`$ columns, then the other has rank at
least $`t/200`$, since each of $`D,D'`$ is invertible. For instance if
$`|J|<t/400`$, then $`|I|-|J|\ge t/200`$, a lower bound for the rank
of $`D'[I,J^c]`$.

Otherwise the chosen submatrix includes $`h\ge2t`$ bottom rows on
$`\ell\ge t/3200`$ columns from one block $`p`$. Projection onto that
whole block maps both $`\ker U`$ and $`\ker V`$ onto $`\mathbb F_2^t`$.
Indeed deleting any single column leaves each four-row template of
rank four, as is seen from the table, so the other seven blocks
span $`\mathbb F_2^{4t}`$ in each matrix.

Choosing coordinates in the relevant kernel with that projection as
the first $`t`$ coordinates, we obtain a fixed $`h\times\ell`$ submatrix of
a uniform invertible binary $`4t\times4t`$ matrix. Conditioning a uniform
binary square matrix on invertibility costs a factor at most four,
since $`\prod_{i=1}^{4t}(1-2^{-i})\ge1/4`$ by the union bound on factors
after the first. For $`d=\lfloor t/6400\rfloor`$, the probability of rank
at most $`d`$ in our submatrix is bounded by
```math
 4\cdot 2^{d(h+\ell)-h\ell}\ \le\ 4\cdot 2^{-h\ell/4},
```
by factoring such matrices through dimension $`d`$. The bound tends to
zero even after summing over all $`2^{16t}`$ subsets. Hence all the stated
inequalities hold simultaneously with probability tending to one.

The same conclusion on $`2r_M(S)-|S|`$ holds with only four prescribed
elements. Take sufficiently large odd $`t`$, and replace each template
column pair by $`t`$ identical copies. We still have
$`UV^{\mathsf T}=I_4`$, since $`t`$ is odd. Neither rank bound in the
matrix criterion increases, so these four rows cannot be exchanged
serially. Complete the matrix by a uniform basis of $`\ker V`$ as
before. Each nonzero combination of the first four rows, in either
matrix, has weight at least $`t`$ deterministically. For combinations
using the bottom rows the same probability bound holds, now with
kernel dimension $`8t-4`$. In the large-cut argument there are at least
$`2t`$ bottom rows on the chosen side, projection onto any single block
is still surjective since deleting that block leaves rank four, and
the conditioning is on invertibility in dimension $`8t-4`$. Thus the
same estimates establish the bound for this family as well.

## The unrestricted problem at high girth and connectivity

Write $`g(M)`$ for the girth and $`d(M)=r(M)+1-g(M)`$ as in the
[dense exchange criterion](dense-exchanges.md). The next reduction
also applies to overlapping inputs by passing to the disjoint occurrence
restriction.

Start with a rank-$`k`$ matroid $`N`$ on the union $`E`$ of two disjoint bases $`A,B`$,
with $`k>0`$. For $`t\ge1`$, take a new set $`F`$ partitioned into two $`t`$-sets
$`F_A,F_B`$. Form
```math
 Q=\operatorname{Trunc}_{k+t}\bigl(N^*\oplus U_{2t,2t}\bigr),
 \qquad M=Q^*,
```
with the free summand on $`F`$. Truncation keeps exactly the old independent sets
of size at most the displayed rank. Complementary basis pairs are the same in a
matroid and its dual. In any such pair in $`Q`$, each part contains at most $`k`$
elements of $`E`$, independent in $`N^*`$. Hence each contains exactly $`k`$, and
their intersections with $`E`$ form complementary bases in $`N^*`$, equivalently in
$`N`$. Conversely every such pair on $`E`$ extends by any equally sized split of
$`F`$.

In particular $`A\cup F_A,B\cup F_B`$ are disjoint bases of $`M`$. Every single
exchange in a complementary path acts wholly in $`E`$ or wholly in $`F`$, since the
counts cannot change. Removing the steps in $`F`$ therefore gives the required
serial path for $`N`$. Conversely append arbitrary paired swaps of the new labels
to a solution in $`N`$.

Any hyperplane $`H`$ of $`Q`$ has rank $`k+t-1`$ before truncation as well. Its
nullity $`|H|-r_Q(H)`$ is at most $`k`$, the total nullity of the untruncated
direct sum. Thus $`g(M)\ge t+1`$ and $`d(M)\le k`$. Also $`M`$ is connected. Indeed
for a partition into nonempty sets $`X,\bar X`$ the connectivity value
```math
 \lambda(X)=r_Q(X)+r_Q(\bar X)-r_Q(E\cup F)
```
is unchanged by duality. If either part spans, this is the rank of the other,
positive since the matroid is loopless. If neither spans, both ranks are
unchanged by truncation so their sum is at least $`k+2t`$, giving $`\lambda(X)\ge t`$.

Consequently, for **any unbounded allowance** $`f`$ on the positive integers, the
universal assertion even just for connected instances with $`d(M)\le f(r(M))`$
implies the unrestricted conjecture. Choose $`t`$ so that $`f(k+t)\ge k`$. The same
holds with $`d(M^*)`$ in place of $`d(M)`$ by duality.

For a two-sided version, apply the construction to $`M^*`$ and take the dual of
the outcome, using $`s\ge1`$ new labels per block. The result
```math
 P=\operatorname{Trunc}_{k+t+s}\bigl(M\oplus U_{2s,2s}\bigr)
```
still encodes exactly the original instance. We have $`g(P)\ge t+1`$ because
every set of at most $`t`$ elements stays independent, and $`g(P^*)\ge s+1`$ by the
previous argument. For every partition, writing $`\bar X`$ for the complement in
this new ground set,
```math
 \lambda_P(X)\ge\min\{s,t,|X|,|\bar X|\}.
```
Indeed when neither part spans the truncation gives the bound $`s`$ as before,
and in the spanning case use $`g(P)\ge t+1`$ on the other part.

Taking $`s=t`$ gives rank $`r=k+2t`$ and both girths at least $`(r-k)/2+1`$. Thus for
each fixed $`\varepsilon>0`$ the full question is equivalent to its restriction
to instances with both girths at least $`(1/2-\varepsilon)r`$ and
$`\lambda(X)\ge\min\{(1/2-\varepsilon)r,|X|,|\bar X|\}`$ for every $`X`$. For the
nontrivial direction take $`t`$ sufficiently large and project the resulting path
twice.
