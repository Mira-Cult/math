# A prescribed last exchange across a small binary 3-separation

Use the hypotheses and notation of the
[binary separation theorem](binary-separation.md). Thus the ground set
of a finite binary matroid is partitioned into bases $`A,B`$, all proper
minors have the prescribed-last property, and the primal defect is at
least two on all sets with at least two elements on each side.
The same holds for the dual defect by complementation.

**Theorem.** Suppose $`S,T`$ partition the ground set, $`6\le |S|\le12`$,
$`|T|\ge4`$ and $`\lambda(S)=2`$. Then there is a
[full exchange](../README.md#the-open-problem) with any specified
element $`h`$ last.

The [balanced case](binary-separation.md#balanced-counts) is already
proved. We may work in the
[unequal case](binary-separation.md#unequal-counts), with
```math
 A=R\sqcup K,\qquad B=J\sqcup L,
 \qquad |R|=s,\quad |J|=s-2,\quad |K|=t-2,\quad |L|=t.
```
Here $`R,J`$ partition $`S`$ and $`K,L`$ partition $`T`$, which have ranks
$`s,t`$ respectively. Use the common plane $`W`$ and its three nonzero
points $`H`$. The sets $`R,L`$ are full bases on their sides, and $`J,K`$
are bases modulo $`W`$. The proof gives a sufficient condition on $`S`$
of arbitrary size and a [finite test](../code/binary_separation_last.cpp)
through $`s=7`$.

## Local orders

A local order on $`S`$ moves each element once. It consists of local
swaps between members of $`R,J`$, and two **transfers** of members
of $`R`$ from the first side to the second. Each transfer will be
paired with a member of $`L`$ moving the other way. Before the first
transfer the current sets in $`S`$ must be a full basis and a basis
modulo $`W`$, in that order. After the second they must be bases of
the opposite kinds.

In between, both sets have size $`s-1`$ and must be independent with
defined [directions](binary-separation.md#directions-and-lifts).
Call $`u,v\in H^2`$ compatible if they differ in both coordinates.
For an input $`u\in H^2`$, require the ordered pair of directions
in $`S`$ after the first transfer and at every subsequent state up to
the second transfer to be compatible with $`u`$. The pair $`v`$ just
before the second transfer is the output. Let $`C(u,v)`$ record
which elements of $`S`$ can occur on the first step of such a local
order. Include a separate flag in $`C(u,v)`$ if the first step can
itself be the first transfer.

There are two ways to combine local orders.

* **Distinct output entries.** Call $`v=(a,b)`$ with $`a\ne b`$
  universal if $`C(u,v)`$ is nonempty for every compatible $`u`$.
  In the [minor with two extra columns](binary-separation.md#two-extra-columns)
  take a full exchange of $`K+a+b,L`$, with $`b`$ moving before $`a`$.
  Remove both extra columns from the states. Just after the first
  extra column moves, the directions $`u`$ of the two sets in $`T`$
  are compatible with $`v`$, since the first extends by $`a`$ and
  the second by $`b`$. This compatibility persists up to the second
  extra column, though the directions may change.

  Choose the local order giving $`C(u,v)`$. Perform both local prefixes
  before the first transfer, then replace the step of $`b`$ by the
  first transfer paired with the partner of $`b`$. Perform the intervening
  local swaps on $`S`$ with the sets in $`T`$ fixed at directions $`u`$.
  Now perform those on $`T`$ with the sets in $`S`$ fixed at directions
  $`v`$. Use the step of $`a`$ for the second transfer and finish both
  local suffixes. This works by the direction and basis tests at
  each stage. For a particular input $`u`$ only the chosen order for
  $`C(u,v)`$ is needed.
* **Equal output entries.** Call $`z\in L`$ active if both
  $`u=(\ell(K+z),\ell(L-z))`$ are defined. Such a $`z`$ exists by
  the [support argument](binary-separation.md#unequal-counts).
  If $`C(u,(d,d))`$ supplies a local order, pair the first transfer
  with $`z`$. Again perform the intervening local swaps on $`S`$ first.
  Since $`d`$ differs from both entries of $`u`$, take an exchange of
  $`K+z,L-z`$ in the projection of $`T`$ modulo $`d`$, prescribing $`z`$
  last. Perform all but its last step with $`S`$ fixed. Both directions
  in $`T`$ avoid $`d`$. If that last step uses $`z,w`$, the sets in $`T`$
  just before it are $`L-w,K+w`$. Pair the second transfer with $`w`$
  and finish the local order on $`S`$.

Both constructions use only the stated proper minors of the original
matroid on the $`T`$ side.

## Prescribing an element

Either a first or a last occurrence of $`h`$ suffices, by reversing both
orders of a full exchange. The test imposes the following conditions.

1. There is a universal $`v`$.
2. For each $`h\in S`$, either some universal $`v`$ has $`h\in C(u,v)`$
   for every compatible $`u`$, or for every $`u`$ there is a $`d`$ with
   $`h\in C(u,(d,d))`$.
3. For every $`u\in H^2`$, at least one of the following holds.
   * Some $`C(u,(d,d))`$ contains the flag.
   * The entries of $`u`$ are equal and $`u`$ is incompatible with some
     universal $`v`$.
   * Some universal $`v=(a,b)`$ has the flag in $`C(u,v)`$ and, if the
     entries of $`u`$ are equal, also in $`C(u,(b,a))`$.

Here is why these conditions suffice. For $`h\in S`$ use condition 2.
In the distinct-output construction prescribe $`b`$ first in the
augmented minor and start with the local order on $`S`$. For equal
output choose any active $`z`$ and use its directions $`u`$. In both
cases the first step involves $`h`$.

Suppose $`h\in T`$. For a universal $`v=(a,b)`$ use the augmented minor,
now prescribing $`h`$ first. If this step is local to $`T`$, orient the
exchange so $`b`$ moves before $`a`$, reversing both orders if needed.
The local step of $`h`$ is still first or last. We can preserve it in
the combined order since the two prefixes can be interleaved arbitrarily
and likewise the suffixes. This settles $`h\in K`$ and inactive $`h\in L`$
by condition 1, since neither can pair with an extra column on the
first step.

For active $`h\in L`$ apply condition 3 with
$`u=(\ell(K+h),\ell(L-h))`$. The first option works directly by
the equal-output construction with $`z=h`$. Otherwise use the indicated
universal $`v`$, again prescribing $`h`$ first in the augmented minor.
The local case is already settled. If $`h`$ moves against an extra
column then $`u`$ is compatible with $`v`$ if $`b`$ moves first and with
$`(b,a)`$ if $`a`$ moves first. This rules out the second option. In the
third option $`u`$ is compatible with $`v`$. If compatible with both
orientations, both entries of $`u`$ must be the third point of $`H`$.
Hence in either order of the extra columns the required flag is
available. Pair the first transfer directly with $`h`$.

## Enumerating the small side

Use coordinates $`R`$ on $`\langle S\rangle`$ and let $`D`$ be the
$`s\times(s-2)`$ matrix of $`J`$. The quotient by $`W`$ has coordinates
$`J`$, so its projection map has matrix $`G^{\mathsf T}`$ satisfying
```math
 G^{\mathsf T}D=I,\qquad W=\ker G^{\mathsf T}.
```
In particular $`M/T`$ is represented by $`[G^{\mathsf T}\mid I]`$ and
$`M^*|S`$ by $`[I\mid G]`$. In each of $`D,G`$ every column has weight
at least three and distinct columns have Hamming distance at least
two. Indeed smaller weights or distances give dependencies of size
at most three, contrary to the defect bounds.

The program enumerates independent columns of $`D`$ with these
conditions, keeping one representative under row and column
permutations at each length. For an appended column put its ones
first within each class of previously equal rows. Take the least
sorted row list over all orders of the current columns as the key.
These reductions lose no extension, since row permutations act
also on the appended column and columns can be freely reordered.
For every completed $`D`$ enumerate all $`G`$ satisfying the displayed
equation and the weight and distance bounds. Choose standard vectors
$`p,q`$ independent modulo the columns of $`D`$. The map
$`I-DG^{\mathsf T}`$ projects onto $`W`$ along these columns. The images
of $`p,q`$ and their sum supply the three direction labels.

### Computing the table

A local state is indexed by the moved sets $`I\subseteq R`$ and
$`U\subseteq J`$. The current first set on $`S`$ is $`(R-I)+U`$.
Before the first transfer $`|I|=|U|`$. Both tests hold exactly when
$`D[I,U]`$ and $`G[I,U]`$ are nonsingular, by the two representations.
Starting with the empty state, take the union of all possible first
labels from valid predecessors obtained by deleting one row and
one column. For a predecessor equal to the empty state use the two
labels of the current move. Suffixes after both transfers are
tested by the same prefix calculation with complementary masks,
by reversing the local order.

Between transfers $`|I|=|U|+1`$. Let $`c`$ be the vector supported on
$`I`$ whose entry at $`x\in I`$ is $`\det D[I-x,U]`$. The first set
extends by $`w\in W`$ to a full basis precisely when $`c^{\mathsf T}w=1`$
by determinant expansion. Thus if this functional is nonzero on
$`W`$, the unique nonzero point it kills gives the direction.
Otherwise the state cannot be used. Do the same on the complementary
masks for the second set.

For each input $`u`$ retain compatible intermediate states. A first
transfer of $`x`$ enters such a state from the earlier table at
$`(I-x,U)`$, contributing its first labels, or $`x`$ and the flag if
starting immediately. A second transfer of $`y`$ permits a valid
suffix exactly when $`(R-I-y,J-U)`$ is reachable in the earlier
table. The program first tests the three conditions allowing just
these two consecutive transfers. If needed, propagate first labels
and flags among intermediate states by the same local swaps as in
the earlier table, keeping $`u`$ fixed. For each state permitting a
suffix add its data to $`C(u,v)`$ with $`v`$ its directions. This covers
all local orders by induction on the number of moves.

For a remaining configuration check subsets $`I+U`$ in $`S`$ with both
$`I,U`$ nonempty. Their ranks in the two restrictions are
```math
 |I|+\operatorname{rank}D[R-I,U],\qquad
 |I|+\operatorname{rank}G[R-I,U].
```
When $`|I|=|U|\ge2`$ and the two matrix ranks are one, this is a
balanced cut of connectivity two, already settled. A defect below
two on either side also excludes the configuration by hypothesis.
The counts, in test order, are

| $`s`$ | $`D`$ | Pairs $`(D,G)`$ | Consecutive | Further orders | Balanced cut | Small defect | Unresolved |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 1 | 1 | 1 | 0 | 0 | 0 | 0 |
| 5 | 9 | 83 | 74 | 8 | 1 | 0 | 0 |
| 6 | 168 | 8866 | 7449 | 1409 | 8 | 0 | 0 |
| 7 | 10355 | 2735287 | 2364489 | 369382 | 1024 | 392 | 0 |

This proves the theorem. The calculation uses both primal and dual
restrictions on the small side. The other side has no rank bound.

## The four-element side

For $`|S|=4`$ the same conclusion holds when $`h\in S`$ or when $`h`$
is active in $`L`$. Here $`S`$ is a quad. In fact both its rank and
dual rank are three, and no set of size at most three is dependent
in either test. Write $`J=\{j\}`$. Sending $`x\in R`$ first gives
both directions equal to $`x+j`$, since all four vectors sum to zero
and $`x+j\in W`$ by the cocircuit property. The three choices give
all three points of $`H`$. For active $`h\in L`$ take $`z=h`$, and for
$`h\in S`$ choose any active $`z`$. Choose $`x`$ so $`x+j`$ avoids both
entries of $`u=(\ell(K+z),\ell(L-z))`$. Apply the equal-output
construction, sending any other element of $`R`$ second and finally
swapping the remaining element with $`j`$. When $`h\in S`$ it can be
saved for this last swap unless it is $`x`$, which already moves first.
For $`h\in K`$ or inactive $`h\in L`$ this argument gives no prescription.
