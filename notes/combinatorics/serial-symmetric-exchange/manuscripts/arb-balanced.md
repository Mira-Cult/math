# Transfer orders for a balanced join in an arbitrary matroid

Consider a finite matroid of branch-width at most three in which
the prescribed-last property fails for a given pair of bases and
specified occurrence $`h`$. Assume every proper minor has the
property for every pair and occurrence. No representability
restriction is needed.
As in [the branch reductions](width-fields.md#rooting-at-the-specified-element),
every nontrivial displayed side $`D`$ has $`2r(D)-|D|=2`$, and its
connectivity is two. Use the pair-rooted tree and transfer orders
defined there. The words full and low refer to bases of $`M|D`$
and $`M/(E-D)`$ respectively. A middle part is independent of size
$`r(D)-1`$ and spans with the exterior.

For disjoint $`X,Y`$ put
```math
 i(X,Y)=r(X)+r(Y)-r(X+Y).
```
We use monotonicity in each argument and the following saturation
rule. If $`X\subseteq X'`$ and $`i(X,Y)=i(X',Y)`$, then
$`i(X,Z)=i(X',Z)`$ for each $`Z\subseteq Y`$. Indeed the rank increase
on adding $`X'-X`$ to $`X`$ is unchanged after adjoining $`Y`$, hence also
after adjoining $`Z`$ by submodularity. At a displayed side $`D`$, a
middle part $`P`$ has $`i(P,E-D)=1`$. Its profile is the function
$`X\mapsto i(P,X)`$ on the subsets of the exterior.

**Lemma.** Let $`T`$ be a balanced branch with two balanced children
$`T_1,T_2`$ both admitting transfer orders. Then $`T`$ admits a transfer
order, and its initial parts $`P,Q`$ have different profiles.

Write $`S=E-T`$, $`P_i=P\cap T_i,Q_i=Q\cap T_i`$. All three pairwise
values of $`i`$ on $`S,T_1,T_2`$ are one, by the defect equalities.
For $`X\subseteq S`$ put $`d_j(X)=i(T_j,X)`$. If $`i(P_j,S)=1`$ then
the profile of $`P`$ equals $`d_j`$ by saturation. If $`i(P_j,T_k)=1`$
for $`k\ne j`$, then the profile of $`P`$ equals $`d_k`$. Indeed
```math
 i(T_k+P_j,S)=i(T_k,S)+i(P_j,T_k+S)-i(P_j,T_k)=1.
```
Use saturation twice, with $`P,T_k\subseteq T_k+P_j`$. The same
statements hold for $`Q`$.

## Direct reversal

Suppose the two exterior parts $`I,J`$ are middle and each is
compatible with both $`P`$ and $`Q`$ in the sense that all four unions
are bases. A direct reversal exchanges $`P,Q`$ with $`I,J`$ fixed.
There is one unless exactly one of $`I,J`$ has both $`d_1,d_2`$
equal to one and the other has both zero.

Indeed combine the two child transfer orders in opposite orientations,
pairing their first transfers as a swap and their last transfers as a
swap. Between these swaps a full child and a low child combine with
an exterior part $`X`$ to give a basis when $`d_j(X)=0`$ for the full
child $`T_j`$. The low child is independent modulo its whole exterior.
Thus either matching of the full children to $`I,J`$ works if the
corresponding two values are zero.

It remains to handle the case when one of $`d_1,d_2`$, say $`d_2`$,
equals one on both $`I,J`$. We have
```math
 i(T_1,T_2+I)=i(T_1,T_2)+i(T,I)-i(T_2,I)=1,
```
and likewise for $`J`$. Neither $`P_1`$ nor $`Q_1`$ has positive $`i`$
with $`T_2`$, since that would give the associated parent part
profile $`d_2`$. Hence $`P_1,Q_1`$ are bases on $`T_1`$ after contracting
$`T_2`$. Reverse them first in this smaller minor. Every intermediate
basis has zero $`i`$ with both $`T_2+I`$ and $`T_2+J`$ by saturation.
This exchange therefore lifts.

Also $`i(T_2,I)=i(T_2,J)=i(T_2,S)=1`$, so the initial independence
of $`P_2+I,Q_2+J`$ makes $`P_2,Q_2`$ bases on $`T_2`$ after contracting
$`S`$. Reverse them in this minor. Every intermediate basis combines
independently with either $`I`$ or $`J`$, and the reversed parts on
$`T_1`$ are still independent modulo $`T_2+I`$ and $`T_2+J`$. This
proves the direct assertion.

## Transfer

If $`P,Q`$ have the same profile $`d_j`$, we are done immediately.
Indeed use an exterior exchange on $`S`$ after contracting $`T_j`$,
with $`h`$ last. Its states avoid $`d_j`$, so at the initial state
the direct reversal works. Perform it and then all exterior swaps.

To begin a transfer from $`P_i`$ to $`Q_i`$ holding child $`k\ne i`$
fixed we require
```math
 i(P_k,S)=0,\qquad i(Q_k,T_i)=0.
```
The first gives the low test on the side with a low part in $`T_i`$,
the second the full test on the other side. The corresponding final
test interchanges $`P_k,Q_k`$.

Some child can be held initially. Indeed both $`P_j`$ cannot have
positive $`i`$ with $`S`$, since the two parts are independent together
and $`i(P,S)=1`$. Both $`Q_j`$ cannot have positive $`i`$ with the opposite
child since saturation would give $`i(Q_1,Q_2)=1`$. Thus failure
requires, after relabeling, $`i(P_1,S)=i(Q_2,T_1)=1`$, giving both
parent profiles $`d_1`$. Likewise some child can be held at the end.

If two different children can be held at the two ends, perform the
two transfer orders in succession. Pair the final transfer of the
first with the initial transfer of the second. Otherwise one child
$`k`$ alone can be held at either end, and $`i\ne k`$ fails both tests.
The two failures either give both parent profiles $`d_i`$ or both
$`d_k`$, or some $`X\in\{P_i,Q_i\}`$ satisfies
```math
 i(X,S)=i(X,T_k)=1 .
```
In this last case $`i(S+X,T_k)=1`$ by the rank identity above with
$`S,T_k`$ interchanged. For every $`Y\subseteq T_k`$ we have
```math
 i(Y,S)=i(Y,X)=i(Y,T_i)
```
by saturation. Thus reverse $`k`$ after contracting $`S`$ during the
transfer interval of $`i`$. Both holding tests hold at every state.
This completes the transfer construction.

## Distinct profiles

Finally suppose the profiles of $`P,Q`$ are equal. Exchange the
exterior in $`(M/P)|S`$ prescribing $`h`$ last. All exterior parts
are compatible with either $`P`$ or $`Q`$. Indeed $`P`$ is middle, so
this minor has rank $`r(S)-1`$. Every exterior part in the exchange
is itself middle since it forms a basis with $`P`$. If a direct
reversal is possible at any state before the final step, insert it
there. The final state interchanges the initial parts, so it
suffices to use the initial state if that final state satisfies
the direct criterion.

Otherwise at every state one exterior part has values $`(1,1)`$
and the other $`(0,0)`$ under $`d_1,d_2`$. Some swap changes both
vectors, since the final state reverses the two parts. For either
exterior part involved, adjoining its incoming element makes it
full, since otherwise the span and both values would be unchanged.
Removing its outgoing element leaves it low. Indeed if it retained
positive $`i`$ with $`T`$ then saturation with the two consecutive
middle parts would force the same two values. Split this exterior
swap into two transfers and use the transfer order on $`T`$ to
reverse $`P,Q`$ at that step. Choose the orientation to save $`h`$
for the later transfer if this is the final swap. This contradiction
proves the lemma. In particular an instance as above cannot have
a decomposition in which every pair of leaves sharing a neighbor
is split between the two bases. In that case every branch is
balanced. The lemma supplies transfer orders up the tree from the
immediate orders on two leaves. At the root pair we pair the
transfers of the opposite branch first with the other label of
the pair and finally with $`h`$.
