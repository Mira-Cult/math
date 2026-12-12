# A prescribed triple in a full rank-six exchange

**Theorem.** Let $`A,B`$ be disjoint bases of rank six in a finite matroid.
For any partition $`A=X\sqcup Y`$ into triples there is a
[full exchange](../README.md#the-open-problem) moving $`X`$ first.

Consequently, when $`|A-B|\le6`$, every subset of $`A`$ can be prescribed
as the initial set in a full exchange. Contract common elements,
inserting exchanges of their labeled copies on the prescribed sides
of the cut. For differences at most five use the
[full cut theorem](full-cut.md). For six, reversal reduces the size
of the prescription to at most three. The other cases follow from
[unrestricted rank six](rank-six.md), the
[prescribed last theorem](rank-six-last.md) and the
[prescribed pair theorem](rank-six-pair.md).

## Two triples and four projections

Restrict to $`M`$ on $`A\sqcup B`$. Use [seriality and complementation](rank-six.md#reductions)
and the [two-bit support array](rank-six.md#constraints-on-the-array).
Suppose no full order moves $`X`$ first. Then $`2r(S)>|S|`$ for every
nonempty proper set $`S`$ by the [tight-set reduction](full-cut.md)
with the induced cuts. Thus in each row there is an entry $`3`$,
each bit support has at least two elements, any two rows have
support union of size at least three in each bit, and
$`|P_i\cap Q_j|\ne1`$ for distinct rows. The same tests hold on
columns by transposition.

Consider the rank-three matroids $`P=M/Y`$ and $`Q=M^*/Y`$ on $`X\sqcup B`$,
and put $`G=P|B`$ and $`H=Q|B`$. Their restrictions still have rank
three because $`B`$ spans both original matroids. On the other half,
the corresponding restrictions $`(M/X)|B,(M^*/X)|B`$ are $`H^*,G^*`$
respectively, by duality of restriction and contraction.

Let $`\mathcal C`$ be the common bases of $`G,H`$. These are exactly the
triples $`D\subseteq B`$ feasible on $`X`$, and their complements are
exactly the triples feasible on $`Y`$. For each $`D\in\mathcal C`$ at
least one of $`(X,D)`$ and $`(Y,B-D)`$ fails to be serial. The
[prescribed triple theorem](prescribed-three.md) gives a serial triple
on each half, so $`|\mathcal C|\ge2`$ and each half has at least one
feasible nonserial triple.

Call an array on a half and a triple of columns **bad** if it belongs
to the [list of 1854 patterns](rank-six.md#the-local-test-on-three-rows)
admitting a feasible nonserial exchange. This condition is necessary
for an actual feasible nonserial exchange. Hence for every
$`D\in\mathcal C`$ at least one of the two corresponding arrays is bad.

There is an extra condition if column $`b`$ contains a unique $`3`$ on
$`X`$. Start with this entry and exchange the two remaining rows of
$`X`$ using the [two-row avoidance lemma](rank-six-last.md#avoiding-a-column-in-a-two-row-exchange).
The forbidden label is the row just moved to the second basis.
Its symmetric mates on those two rows are exactly the original mates
there of $`b`$, so there are none. Thus some $`D\in\mathcal C`$ containing
$`b`$ has a bad array on $`Y\times(B-D)`$. Impose also the corresponding
condition for $`Y`$.

## Finite reduction

The [calculation](../code/rank_six_triple.cpp) gives the following
conclusion. On each half, in one bit every entry is one. In the
other bit the three row supports partition $`B`$ into pairs. The dense
bit and the partition may differ between the halves. We describe
the enumeration before treating these arrays directly.

1. List every rank-three matroid on $`B`$ by testing all nonempty
   families of triples. For each listed basis $`D`$ and each $`b\in D`$
   the set of labels that fail to complete $`D-b`$ must contain no
   listed basis. This is exactly basis exchange. These sets are
   the rank-two flats. Their pairwise intersections and the loop
   set give the remaining proper flats. A set has rank at most one
   precisely when no basis meets it in at least two elements.
   Among the 2053 matroids, use the 487 having both designated
   disjoint triples as bases to compute the bad patterns as in the
   rank-six proof. There are 36 such patterns up to row and column
   permutations and interchanging bits.
2. On one half, arrange a feasible nonserial triple in the first
   three columns. Choose one of the 36 representatives there and
   append any three columns in sorted order with repetitions allowed.
   Keep the 60711 arrays passing the row and row-pair tests above.
   Interchanging bits on a half is permitted here because both
   orders of the projected matroids are accounted for at the join.
3. For each array list possible $`G,H`$. In the first bit, columns
   with empty support are exactly the loops of $`G`$. The zero set
   of each row is a proper flat, since it is the intersection of $`B`$
   with the flat of $`P`$ spanned by the other two rows. The common
   zero set of two rows has rank at most one, since its columns are
   spanned by the remaining row by their fundamental supports.
   Require the initial three columns to be a basis. On each column
   triple zero perfect matchings in this bit prohibit a basis by
   Hall's theorem and one [forces a basis](rank-six.md#enumeration-and-the-remaining-cycle).
   Apply the same tests to $`H`$ in the second bit. This yields
   16610815 assignments of ordered matroid pairs to the arrays.
4. Group pairs $`(G,H)`$ up to column permutations and interchange.
   There are 5989 classes of all pairs before imposing the array
   tests. A record for one half consists of its three rows in
   representative coordinates and the subset of $`\mathcal C`$ giving
   bad arrays. The other half belongs to the class of $`(H^*,G^*)`$.
   After aligning its columns, complement its triples so that its
   bad subset is indexed by the same $`\mathcal C`$. The union of the
   two bad subsets must cover $`\mathcal C`$.

For efficiency the program makes two passes in step 4. The first
stores just the inclusion-maximal bad subsets in each class, including
all images under column permutations preserving the unordered pair.
Discarding a subset in favor of a superset cannot remove a possible
cover. The second pass keeps all records that can cover with some such
maximal partner subset. For this test any one identification of the
partner class with $`(H^*,G^*)`$ suffices because the maximal family
includes all these images.

Sort each record's three rows, remove duplicates in each class,
and compare the records of partner classes in one order. At this
point try **every** column permutation and bit interchange taking
the second representative to the ordered pair $`(H^*,G^*)`$. This
allows the first record to use just its stored coordinates. Indeed
any simultaneous relabeling of the two halves needed to put the first
record in those coordinates leaves one of the tested identifications
on the second. Test coverage, the cross-half row conditions, the
column and column-pair conditions, and the unique-$`3`$ test.

| Records | Comparisons | Covering | After row tests | After column tests | Remaining |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 16177 | 1649223 | 142765 | 121421 | 1890 | 340 |

All 340 have the claimed form on each half.

## The remaining arrays

Consider the $`X`$ half and suppose its dense bit is $`P`$, interchanging
the matroids if needed. Write $`X=\{x_1,x_2,x_3\}`$. In $`Q`$ the two
columns in pair $`B_i`$ are parallel to $`x_i`$. In $`P`$ every column
has full support, so no column lies on a line spanned by two members
of $`X`$. Moreover $`B_i+x_i`$ is a circuit of $`P`$. Indeed it is the
fundamental circuit of $`x_i`$ in $`B+x_i`$ in $`M`$, by the second-bit row.
Thus $`x_i`$ is spanned by $`B_i`$ even after contracting $`Y`$. Neither
member of $`B_i`$ is parallel to $`x_i`$ in $`P`$, so the three still form
a circuit.

Every $`D\in\mathcal C`$ chooses one $`b_i`$ from each $`B_i`$. If $`(X,D)`$
is nonserial, then
```math
 x_i\in\operatorname{cl}_P(D-b_i)\qquad(i=1,2,3).
```
Indeed otherwise $`D-b_i+x_i`$ is a common basis of $`P,Q`$. Start with
either of the other two rows and its corresponding column, then
reach this common basis and finish with $`x_i,b_i`$.

It follows that changing any one choice $`b_i`$ to its partner gives
another member of $`\mathcal C`$. The partner lies outside the line
spanned by $`D-b_i`$, since together with $`x_i`$ it spans $`b_i`$.

Furthermore any two distinct nonserial choices must differ at **all
three** positions. If they differ at $`j`$ but agree at $`k`$, let $`i`$
be the remaining position. The line through $`x_i,b_k`$ is well-defined
and contains both members of $`B_j`$ by the displayed relations.
It therefore contains $`x_j`$, contradicting the full support of $`b_k`$.

Thus there are at most two nonserial choices on each half.
The supposed failure forces $`|\mathcal C|\le4`$. A nonserial choice
on $`X`$ and its three single changes already give four common bases.
So there must be two nonserial choices on each half. The second
nonserial choice on $`X`$ differs from the first at all three positions,
giving a fifth common basis. This contradiction proves the theorem.
