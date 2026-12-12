# Full exchange across a triangle with a split side

Use the [triangle sum](triangle-sum.md) of $`M_1,M_2`$ along $`H`$,
with the same hypotheses on the ground sets and ranks as there. Write
G for [Gabow's assertion](../README.md#the-open-problem) on every
pair of bases, and PL for its [prescribed-last version](regular-last.md).

**Theorem.** Suppose $`M_2`$ is split. More generally, it may instead
be any PL matroid with $`M_2/H`$ uniform.

* If $`M_1`$ has PL then the sum has G.
* If $`M_2`$ has no Fano minor retaining $`H`$ as a triangle, the sum
  inherits G from $`M_1`$, and likewise inherits PL from $`M_1`$.

There is no representability hypothesis on either side. In the first
assertion it also suffices that $`M_1`$ have G and each $`(M_1/d)|E_1`$,
$`d\in H`$, have PL.

## The surviving sides

In either assertion, take a smallest minor $`P`$ of the sum failing
the desired property. Both inputs have that property, using
[the split theorem](split-prefix.md). Apply the
[triangle-sum reduction](triangle-sum.md#proof-of-the-theorem)
with the sides interchanged. The ground set of $`P`$ is partitioned
into the two bases. Each surviving side has at least two elements.
For the surviving part $`T`$ on side two we have
```math
 d(D),d^*(D)\ge2\qquad(D\subseteq T,\ |D|\ge2)
```
in the [defect notation](triangle-sum.md#a-restriction-on-3-separations).
In the G assertion, the defect-one reductions here use PL only on
the minor with at most one element outside $`T`$, as supplied by the
PL input $`M_2`$ with one point added freely on the triangle. In
particular the regularity hypothesis of the earlier theorem is
unneeded for these reductions.

Thus the surviving sides $`S,T`$ have connectivity two. As in the
[minor calculation](triangle-sum.md#passing-to-a-minor-of-the-sum),
$`P`$ is the same triangle sum of minors $`N_1,N_2`$ of $`M_1,M_2`$
on $`S+H,T+H`$ respectively, each spanned by its part outside $`H`$.
Writing their ranks as $`s,t`$, we have
```math
 |S|=2s-2,\quad |T|=2t-2,\quad r(P)=s+t-2 .
```
The restrictions of $`P,P^*`$ to $`T`$ equal those of $`N_2,N_2^*`$.
Every prescribed projection of $`N_1`$ used below, $`(N_1/d)|S`$ for
$`d\in H`$, is a minor of $`(M_1/d)|E_1`$.

In either hypothesis on $`M_2`$, **every** $`(t-2)`$-subset of $`T`$
is a basis modulo $`H`$, that is, a basis of $`N_2/H`$. This is immediate
for $`t=2`$ or for $`M_2/H`$ uniform. Otherwise $`t\ge3`$ and $`N_2`$
is split by [BS, Proposition 4(a)](../references.md#prescribed-and-composite-exchanges).
It is 3-connected by the initial connectivity argument in the
[restriction lemma](triangle-sum.md#a-restriction-on-3-separations),
using only the triangle and the defect and restriction hypotheses.
Use the elementary split presentation from [BS, §2, (H1)–(H4)
and Proposition 5]. The circuit $`H`$ must lie in a hyperedge of
bound two by minimal dependence. No element $`x`$ of $`T`$ belongs
to this hyperedge. Otherwise $`x`$ is a loop modulo $`H`$, contradicting
$`d^*(T-x)=d(S+x)\ge2`$. Thus the hyperedge is exactly $`H`$.
Every other hyperedge of bound $`c`$ meets $`H`$ in at most $`c+2-t`$
points by (H1), so a $`(t-2)`$-subset of $`T`$ together with any two
points of $`H`$ obeys all bounds, as claimed.

On either side call a basis full, a basis modulo $`H`$ low, and an
independent set one below full size which spans upon adjoining $`H`$
a middle set. Write $`f(I)=\operatorname{cl}(I)\cap H`$ for a middle
set, using closure in the indicated input minor. This forbidden
set has size at most one. We sometimes write $`f(I)=a`$ for the
singleton $`\{a\}`$. In particular on $`T`$ every independent
$`(t-1)`$-set is middle. The minimum rank formula gives the following
tests for a basis of $`P`$.

* One side is full and the other low.
* Both sides are middle and their forbidden sets are disjoint.

Indeed sizes must be full and low, or both middle sizes, by the
two rank bounds and the total size. For a full side the minimum
uses $`H`$ and gives the first test. At middle sizes the term for
the empty set tests independence, that for $`H`$ tests spanning with
$`H`$, and the singleton terms test the disjointness.

Write the bases as $`R+K,J+L`$ with $`R,J\subseteq S`$ and $`K,L\subseteq T`$.
The two parts on each side partition it. The guiding observation is
that while one part of $`T`$ is full and the other low, any sequence
of ordinary basis exchanges on the full part lifts, keeping the
other side fixed at low and full. Indeed the complementary part
of $`T`$ is automatically low. Between two full sets such a sequence
can move exactly their differences, using basis exchange. The first
step can be required to use any given point of either difference,
using basis exchange or its dual.

## Balanced counts with no prescription on $`T`$

Suppose all four sets are middle. First require G, or PL with the
specified element in $`S`$. We give two ways to insert the exchange of
$`K,L`$ into an order on $`S`$.

If there are distinct $`a,b\in H`$ covering the forbidden sets,
meaning $`f(K)\subseteq\{a\}`$, $`f(L)\subseteq\{b\}`$, choose these
with $`a\notin f(R),b\notin f(J)`$. This is possible unless $`K,L`$
both forbid the same singleton, since an empty forbidden set leaves
at least two choices. Exchange $`R+a,J+b`$ in $`N_1`$, prescribing the
last element when required. Before either marker moves we can hold
$`K,L`$ fixed, and after both move we can hold $`L,K`$ fixed.

If the markers swap directly, both current sets on $`S`$ without
markers extend by either point, hence can forbid only the third
point $`c`$. Substitute an exchange of $`K,L`$ modulo $`c`$ in $`N_2`$.
Otherwise name the bases so the first marker to move is $`a`$, for
an element $`y`$ from the second basis. Later $`b`$ moves for an
element $`x`$ from the first basis. Between these steps the first
part on $`S`$ without markers is full and the second low. Choose
$`i\in K,j\in L`$ so $`L+i,K+j`$ are full. Such elements exist since
$`T`$ spans. Swap $`i`$ with $`y`$. While the sets on $`S`$ are full and
low, exchange the full $`L+i`$ to $`K+j`$ by ordinary basis exchange
as above, keeping $`i,j`$ there, and perform any intervening steps
on $`S`$. Then swap $`j`$ with $`x`$. This reverses $`K,L`$ and realizes
both marker steps in the original order on $`S`$.

It remains that $`f(K)=f(L)=a`$. Exchange $`R,J`$ in $`N_1/a`$, with
the last element specified if needed. At any state on $`S`$ where
both sets avoid forbidding the same $`c\in H-a`$, we may insert
an exchange of $`K,L`$ modulo $`c`$. Such an insertion need never be
after the last step since the final state reverses the initial one.
If no such state occurs then the two forbidden sets on $`S`$ always
give the two distinct points of $`H-a`$, and they switch at some
swap $`x,y`$. Name the bases so that $`x`$ is in the first set,
choosing $`x`$ as the specified last element if this is its swap.
Before the swap the first set becomes full on adjoining $`y`$,
since otherwise its closure could not change. The second becomes
low on removing $`y`$. Indeed if that common $`(s-2)`$-subset of
the consecutive second sets did not span with $`H`$, adjoining $`H`$
to it would raise its rank by at most one. The two distinct
forbidden points of the consecutive sets would then force the same
forbidden point in both. More explicitly, a point of $`H`$ spanned
by one of those middle sets must already be spanned by their common
subset, since otherwise it spans all of $`H`$ modulo that subset.
Now use the preceding two-swap insertion at this single step
$`x,y`$. In each construction every element moves once and the
prescription on $`S`$, if any, is preserved.

## Balanced counts with a prescription on $`T`$

Here both inputs have PL. Name the bases so the specified element
$`h`$ is in $`K`$. We first describe the steps on $`T`$ in a construction
where $`y\in L`$ moves from the second to the first basis, local
steps take place between a full and a low part, and $`x\in K`$ then
moves to the second basis. On $`S`$ the two transfers will have
partners leaving a low and a full part between transfers, and
the sets on $`S`$ will be $`J,R`$ immediately afterwards.

If $`L+h`$ is full, take $`x=h`$, choose $`y\in L`$ with $`K+y`$ full,
and use the ordinary exchanges $`K+y\to L+x`$ between transfers.
This ends at $`L,K`$ with $`h`$ last.

Otherwise choose $`a,b\in H`$, possibly equal, covering the forbidden
sets of $`R,J`$ respectively and avoided by $`K,L`$ respectively.
In a symmetric exchange of $`h`$ between $`K+a,L+b`$ its mate must
be some $`g\in L`$, since $`L+h`$ is dependent. Thus $`L-g+h`$ and
$`K-h+g`$ are middle, compatible with $`J,R`$ respectively. Choose
$`y\in L-g`$ outside $`\operatorname{cl}(K)`$ and $`x\in K-h`$ outside
$`\operatorname{cl}(L)`$. The latter exists since $`T`$ spans. The
former exists because $`T-g`$ spans by the defect bound, with
$`t=2`$ impossible in this case since $`T`$ would be an independent
pair. Use the ordinary exchanges
```math
 K+y\longrightarrow L-g+h+x
```
between transfers. The target is full since $`L-g+h`$ has the
same closure as $`L`$. This retains $`x,h,y`$. After transferring
$`x`$, complete the exchange by swapping $`h,g`$.

To supply the two partners from $`S`$, first suppose we can choose
distinct $`p,q\in H`$ covering the forbidden sets of $`K,L`$ and
avoided by $`R,J`$ respectively. Exchange $`R+p,J+q`$ with $`p`$ last.
All steps until a marker moves lift with $`K,L`$ fixed. If $`q`$
moves first, replace its swap with $`i\in R`$ by the swap of $`i,y`$.
Between the marker steps the first part on $`S`$ is low and the
second full, so perform both intervening lists, and replace the
last swap of $`p`$ with $`j\in J`$ by the swap of $`x,j`$. This gives
exactly the required transfers.

If instead $`p,q`$ swap directly at the end, omit that swap.
The sets on $`S`$ are already $`J,R`$ and both avoid $`p,q`$.
Use an exchange of $`K,L`$ modulo the third point with $`h`$ last.
It lifts with $`J,R`$ held fixed.

Finally if no distinct $`p,q`$ as above exist, $`K,L`$ both forbid
the same $`p`$. If the forbidden sets of $`R,J`$ are contained in a
single $`\{c\}`$ with $`c\ne p`$, exchange $`R,J`$ modulo $`p`$, then
$`K,L`$ modulo $`c`$ with $`h`$ last. Otherwise $`R,J`$ forbid distinct
singletons. Choose $`j\in J`$ outside $`\operatorname{cl}(R)`$ such
that $`J-j`$ is low. Indeed the point forbidden by $`J`$ is spanned
by its fundamental circuit support on $`J`$, so some member $`j`$
of that support lies outside $`\operatorname{cl}(R)`$. Replacing $`j`$
by the forbidden point preserves the span, which extends by
another point of $`H`$. Exchange $`R,J`$ modulo $`p`$ with $`j`$ last.
If its mate is $`i`$, do all but this last step, leaving
$`J-j+i,R-i+j`$. Swap $`i,y`$, carry out the steps on $`T`$ between
transfers with $`J-j,R+j`$ fixed, and swap $`x,j`$. This completes
all balanced cases.

## Unequal counts and two transfers

Interchange the bases so $`R,L`$ are full and $`J,K`$ low. Call
$`w\in L`$ active if $`K+w`$ is independent. For active $`w`$ put
```math
 a_w=f(K+w),\qquad b_w=f(L-w).
```
Choose $`z\in L-w`$ so $`K+w+z`$ is full, possible since $`L`$ spans.
First carry out the ordinary exchanges $`L\to K+w+z`$, keeping
$`w,z`$ there. Transfer $`z`$ to the first basis and later $`w`$.
The intervening sets on $`T`$ are
```math
 L-w,\quad K+w,
```
with forbidden sets $`b_w,a_w`$ in this order. At the end of the
transfers $`T`$ is finished. Alternatively transfer $`w,z`$ in that
order before the local exchanges and finish on $`T`$ by the ordinary
exchanges $`K+w+z\to L`$ on the first part. In this version the
two intervening forbidden sets are $`a_w,b_w`$.

For distinct $`p,q\in H`$ write $`p\to q`$ if some active $`w`$ gives
$`b_w\subseteq\{p\},a_w\subseteq\{q\}`$. For such an arrow, take a
full exchange of
```math
 R,\quad J+p+q
```
in $`N_1`$. The two markers give the two partners on $`S`$ for the
transfers from $`T`$. If $`p`$ moves first use the first version above,
otherwise use the second. Between transfers the sets on $`S`$
extend by the corresponding ordered markers, so they are compatible
with the sets on $`T`$. Before and after the transfers the full and
low tests apply and local lists on the two sides can be interleaved.
In particular any arrow suffices for G. A full exchange can also
be reversed, starting at the original pair, since each state of
the reversed list reverses the corresponding pair of bases.

Here is another construction when prescribed-last orders are
available in the projections of $`N_1`$. Suppose
$`a_w\cup b_w\subseteq\{d\}`$ and some $`u\in R`$ has $`R-u,J+u`$
both extending by $`d`$. After first sending $`u`$ to the second
basis, use a full exchange of $`R-u,J+u`$ modulo $`d`$ with $`u`$ last.
Carry out all but its last step. Just before that step pairing
$`u`$ with $`v`$ the sets on $`S`$ are $`J+v,R-v`$. Send $`v`$ to the
second basis instead. Thus $`u,v`$ provide the two partners on
$`S`$, using the first version on $`T`$. We can equally send $`v`$
first, reverse the intervening order and send $`u`$ last. All
intervening sets extend by $`d`$. We call this the common-point
construction.

There always exists at least one $`d\in H`$ for which such a $`u`$
exists, independently of the data on $`T`$. Indeed swap one marker
of $`J+p+q`$ symmetrically with some $`u\in R`$, for any distinct
$`p,q\in H`$. Both $`R-u,J+u`$ are middle and together forbid at
most two points.

## The possible forbidden sets

For $`t\ge3`$ and any $`d\in H`$, at least two active $`w`$ have $`a_w\ne d`$.
Indeed all inactive elements together with the active ones having
$`a_w=d`$ lie in $`\operatorname{cl}(K+d)`$. Its intersection with
$`T`$ has size at most $`2t-4`$ since it has rank at most $`t-1`$.
Indeed use the defect bound if its size is at least two.
Subtracting $`|K|=t-2`$ from this intersection bound gives the assertion. For $`t=2`$ the two
points of $`L=T`$ are independent, but one may be parallel to $`d`$,
so we treat that rank separately below.

Each singleton value $`b_w=d`$ occurs at most once. Otherwise
$`d`$ lies in the closures of $`L-w`$ and $`L-w'`$ for different
$`w,w'`$, hence in the closure of $`L-w-w'`$ by independence of $`L`$
and submodularity. This contradicts the low property.

For $`t\ge4`$ at least four elements are active. Indeed all inactive
elements together with $`K`$ have rank $`t-2`$ and hence number at
most $`2t-6`$ by the defect bound. For $`t=3`$ all three elements are
active since the defect bound excludes parallel pairs.

At $`t=2`$, writing $`L=\{w,z\}`$, we have $`a_w=b_z,a_z=b_w`$.
These two values cannot be the same singleton since $`L`$ is
independent. There is thus a pair of opposite arrows. For
$`t\ge3`$ absence of an arrow forces $`a_w=b_w`$ a singleton for
every active $`w`$. There are at most three such $`w`$ by uniqueness
of $`b_w`$, so $`t=3`$ and both lists exhaust $`H`$. The common-point
construction then gives G under the first assertion of the theorem.

In fact whenever $`t=3`$ and both lists have only singleton values,
$`N_2`$ is Fano. Each list then exhausts $`H`$ by the two bounds
above. Opposite pairs of points in $`T`$ must have the same
forbidden point. For if two pairs sharing a point had this
property, their three points would be collinear since the shared
point and the forbidden point span both pairs. This contradicts
the defect bound on triples of $`T`$. Thus each point of $`H`$
completes the two opposite pairs of one partition of $`T`$ into
triangles. These six triangles and $`H`$ itself give the Fano plane.
Indeed they account for every pair exactly once, $`T`$ has no
dependent triple, and adjoining two points of $`H`$ to a point
of $`T`$ gives a basis. This rules out the no-arrow case under
the second assertion.

## Prescribing an element for unequal counts

Now assume the Fano exclusion and PL on $`M_1`$. At least one
arrow exists.

If $`h\in T`$, use any $`w`$ giving an arrow $`p\to q`$, with the
first version on $`T`$ and $`q`$ last on $`S`$. If $`h\in K`$, start
the ordinary exchanges on $`T`$ with $`h`$ and reverse the whole
exchange. If $`h\in L`$ itself gives an arrow take $`w=h`$, so the
last transfer uses $`h`$. Otherwise choose $`w`$ giving an arrow
and $`z`$ completing $`K+w`$ with $`z\ne h`$. This is possible since
$`T-h`$ spans by the defect bound for $`t\ge3`$, and at $`t=2`$ both
elements give arrows. Again begin with $`h`$ in the ordinary
exchanges and reverse the whole list.

Let $`h\in S`$. For any arrow $`p\to q`$, use the augmented exchange
of $`R,J+p+q`$ with $`h`$ last. If $`p`$ moves first the construction
works. If $`q`$ moves first and $`h`$ is used after the second
marker step, put all local exchanges on $`T`$ after the second
transfer but before $`h`$. Opposite arrows suffice in every case,
since we may choose the arrow agreeing with the marker order.
Thus the only possible failure for an arrow is that $`q`$ moves
first and $`p`$ pairs with $`h`$ last. This requires $`h\in R`$,
$`J+h,R-h`$ middle, and
```math
 U=f(J+h),\quad V=f(R-h),\qquad q\notin U,\quad p\notin V.
```
If $`h\notin R`$ or the indicated sets are not middle we are done.
Otherwise any arrow $`p\to q`$ with $`q\in U`$ or $`p\in V`$ suffices.
Also any $`d\notin U\cup V`$ with $`a_w\cup b_w\subseteq\{d\}`$ for
some active $`w`$ suffices by the common-point construction with
$`u=h`$ sent last.

We verify that these possibilities exhaust all patterns. Assume
there are no opposite arrows. Then $`t\ge3`$, and some active $`w`$
has at least one of $`a_w,b_w`$ empty by uniqueness of the $`b_w`$
values, the bound on the number of active elements and the Fano
exclusion. We may suppose it is $`b_w`$, since the sufficient tests
just given are symmetric under interchanging the two lists,
reversing all arrows and interchanging $`U,V`$. If an interchange
is needed then all original $`b_w`$ are nonempty, so $`t=3`$ and
each singleton occurs at most once in either list. In particular
both counting bounds are preserved.

All labels with $`b_w`$ empty must have the same singleton $`a_w=d`$,
since an empty pair or two different such singletons give opposite
arrows. Thus $`p\to d`$ for every $`p\ne d`$. If $`d\notin U\cup V`$
the common-point construction works, and if $`d\in U`$ any of
these arrows works. It remains that $`V=d`$ and $`d\notin U`$.

There are at least two active labels with $`a_w\ne d`$. Their
$`b_w`$ values are nonempty by the preceding paragraph and differ
from $`d`$ since an outgoing arrow from $`d`$ would give opposite
arrows. By uniqueness their values are the other two points
$`c,e`$ of $`H`$. For the label with $`b_w=e`$ we have either
$`a_w\subseteq\{e\}`$ or $`a_w=c`$, and similarly with $`c,e`$
interchanged. If $`U=c`$ the first alternative gives a common
point $`e`$ and the second the arrow $`e\to c`$. This also handles
$`U=e`$ by symmetry. If $`U`$ is empty, either a common point
outside $`V`$ exists or we have opposite arrows. This proves PL
and the theorem.
