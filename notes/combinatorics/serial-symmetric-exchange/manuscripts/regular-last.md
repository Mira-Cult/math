# Prescribing the last exchange in regular matroids

This is a refinement of [Gabow's two-block problem](../README.md#the-open-problem).
[Source keys and exact versions](../references.md#prescribed-and-composite-exchanges)
are shared across the structural results.

**Theorem.** Given any two bases of a finite regular matroid
and any one occurrence in the two bases, the two-block Gabow orderings
can be chosen so that this occurrence is exchanged last. Reversal with
interchange of the basis labels also allows it to be exchanged first.

The unrestricted regular result is [BMS-R, Theorem 1.2]. Their Theorem
4.3 and Remark 4.4 give the specified last occurrence for graphic
matroids and connect it with the $`(r-1)`$-serial exchange property.
We use their structural Proposition 5.7, but our reduction for
$`2r(S)-|S|=1`$ below works at arbitrary connectivity.

## The reduction

Work first with any finite matroid $`M`$ of rank $`r`$ whose ground set
$`E=A\sqcup B`$ is a partition into bases. A full exchange uses each
element once and preserves both bases at every step. Define
$`d_M(S)=2r_M(S)-|S|`$. This is nonnegative, since each of $`S\cap A`$
and $`S\cap B`$ is independent. For $`T=E-S`$, dual rank gives
$`d_{M^*}(T)=d_M(S)`$. Complementary pairs of bases and their valid
exchanges are identical in $`M`$ and $`M^*`$.

Suppose $`3\le |S|\le 2r-3`$ and $`d_M(S)=1`$. For a prescribed last
element $`h`$, we may arrange $`h\in T`$ by replacing $`(M,S)`$ with
$`(M^*,T)`$ if necessary. We show that the prescribed-last property
for smaller rank minors of this matroid suffices. Both minors used
below have rank between $`2`$ and $`r-1`$.

Write $`s=r_M(S)`$, and after interchanging $`A,B`$ if needed write
```math
 A=P\sqcup R,\quad B=Q\sqcup U,\quad
 P,Q\subseteq S,\quad R,U\subseteq T,\quad |P|=s,\quad |Q|=s-1 .
```
Choose $`p\in P`$ such that $`Q+p`$ is a basis of $`M|S`$.
For any basis $`V`$ of $`M|S`$, a set $`Z\subseteq T`$ is a basis of
$`M/S`$ exactly when $`V\cup Z`$ is a basis of $`M`$, since $`V`$ spans $`S`$.
Consequently the rank-$`(r-s+1)`$ minor
```math
 N=(M/Q)|(T+p)
```
has complementary bases $`R+p,U`$. Take a full exchange in $`N`$ ending
with $`h`$. Each of its states $`(J+p,K)`$ lifts to
$`(P\cup J,Q\cup K)`$ in $`M`$. Indeed $`Q\cup K`$ is a basis by
contraction and $`J`$ is a basis of $`M/S`$ by the observation with
$`V=Q+p`$. States $`(K,J+p)`$ lift in the reversed order.
Thus exchanges away from $`p`$ lift unchanged.

The unique exchange using $`p`$ has the form
```math
 (J+p,K)\longrightarrow (J+u,K-u+p).
```
Here $`J`$ and $`K-u`$ are both bases of $`M/S`$. Form the rank-$`s`$ minor
```math
 L=(M/(K-u))|(S+u).
```
Its complementary bases are $`P,Q+u`$ since $`P\cup(K-u)`$ and
$`Q\cup K`$ are bases of $`M`$. Take a full exchange in $`L`$ with $`u`$
last. Until its last step each state $`(V,W+u)`$ lifts to
$`(V\cup J,W\cup K)`$ in $`M`$. The second set is a basis by contraction
and $`V`$ is a basis of $`M|S`$ by independence and size. The last step
exchanges $`f`$ and $`u`$ for some $`f\in P`$, from $`(Q+f,P-f+u)`$.
On the lifted sets it produces
```math
 (Q\cup(J+u),P\cup(K-u)),
```
precisely the required lift after the $`p`$ exchange.

Substitution therefore exchanges every member of $`S`$ once, and preserves
the order in which elements of $`T`$ move. Its length is $`(r-s+1)-1+s=r`$.
If $`h=u`$, then the substituted sequence runs at the end and itself ends
with $`u`$. Otherwise the last exchange is unchanged.

## Application to regular matroids

Regularity is closed under duality and minors. Contract elements common to
both bases and restrict to the remaining elements. Swaps of the labeled
common copies with one another can be inserted independently of all other
swaps, so a specified occurrence can still be last. It remains to treat
$`E=A\sqcup B`$ by induction on rank. Ranks one and two follow from
symmetric exchange. In rank two choose a symmetric mate of $`h`$ and
exchange the other pair first, obtaining the reversed pair of bases of
the single exchange involving $`h`$.

If a nonempty proper $`S`$ has $`d_M(S)=0`$, both restrictions to $`S`$
are bases of $`M|S`$ and both remainders are bases of $`M/S`$.
Solve these minors independently, performing the part containing $`h`$
last. This is the tight-set reduction of [BMS-R, §3.2].
The preceding reduction handles any nontrivial set of defect one,
here meaning $`3\le |S|\le 2r-3`$.

In the remaining case $`r\ge3`$. There is no circuit of size at most
three, since loops cannot occur in $`A\sqcup B`$, parallel pairs are
tight, and triangles have defect one. The dual identity excludes the
corresponding cocircuits. Moreover $`M`$ is 3-connected. Indeed
$`d_M(S)+d_M(T)=2(r_M(S)+r_M(T)-r)`$, so a separation with
$`|S|,|T|\ge2`$ and connectivity at most one forces a tight side
or both defects equal to one. In the latter case both sizes are odd
and at least three. A singleton component would be a loop or coloop.

The graphic case follows directly from [BMS-R, Theorem 4.3], and the
cographic case by duality. For $`R_{10}`$ the proof of [BMS-R, Proposition
5.5, §5.1.2] gives a full exchange and identifies every complementary
basis pair up to automorphism with a 5-cycle and its chords in the
even-cycle model on $`K_5`$. In detail, besides 5-cycles the first basis
can, up to vertex permutation, be $`\{12,13,23,24,35\}`$, and the cited
proof gives the edge permutation $`(12\ 13)(23\ 45)(14\ 15)`$
mapping it to a 5-cycle. Rotations of this 5-cycle act transitively on
its edges and also on its chords, while preserving the ordered pair.
The last exchange touches one element of each orbit, so rotating the
whole sequence puts the specified element last.

Otherwise all hypotheses of [BMS-R, Proposition 5.7, §5.1.3] hold.
It gives $`M`$ or $`M^*`$ as a 3-sum with one part the graphic matroid
of a simple 4-regular graph on $`v`$ vertices. For this choice of dual,
let $`S`$ be the graph edges outside the common triangle. Each side has
at least four elements after removal of the triangle, since the input
ground sets are each smaller than their symmetric difference
[BMS-R, §2, Decomposition of Regular Matroids]. The same source's
3-sum basis description makes every basis intersection with $`S`$
independent in the graphic part. Thus $`r(S)\le v-1`$, while
$`|S|=2v-3`$. This gives $`0\le d(S)\le1`$ and odd parity gives
$`d(S)=1`$, the excluded case. This finishes the induction.
