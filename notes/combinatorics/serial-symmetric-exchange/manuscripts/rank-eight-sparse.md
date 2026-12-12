# Lifting an exchange across four spanning elements

**Theorem.** Let $`A,B`$ be disjoint bases in a finite matroid $`M`$.
Suppose $`F\subseteq A`$ has size two, $`C\subseteq B`$ has size four and
$`F\subseteq\operatorname{cl}_M(C)`$. Choose $`G\subset C`$ with $`|G|=2`$
such that $`A-F+G,B-G+F`$ are bases. Such a choice exists by the
[prescribed pair theorem of Kotlar and Ziv](../references.md#prescribed-and-composite-exchanges),
since a possible pair of partners must be contained in $`C`$.

In $`N=M/F\setminus G`$ suppose that $`A-F,B-G`$ admit a full exchange
moving $`C-G`$ first, in either order. Then $`A,B`$ admit a
[full exchange](../README.md#the-open-problem).

**Rank-eight consequence.** The hypothesis on $`N`$ holds in rank eight
by the [rank-six pair theorem](rank-six-pair.md). Thus a counterexample
on two disjoint bases of size eight must have union of size at least five
for every two row supports in each bit, and likewise for columns.
Indeed the second bit gives the fundamental supports on $`B`$ of the
members of $`A`$, and their union for a pair $`F`$ is the smallest set of
columns spanning it. Apply also duality and interchange of the bases
in the [support array](rank-six.md#constraints-on-the-array).

## The four steps to be lifted

Restrict to $`A\sqcup B`$. Let $`X=\{x,y\}`$ be the first two rows
exchanged in $`N`$, $`Z=A-F-X`$, and $`V=B-C`$. At the cut in $`N`$,
$`Z+(C-G)+F`$ and $`V+X+F`$ are bases in $`M`$. Since $`C`$ spans $`F`$,
$`Z+C`$ is a basis as well. It suffices to exchange $`F+X`$ for $`C`$
serially. The tail in $`N`$ then lifts by adjoining $`G`$ to the first
side and $`F`$ to the second. Indeed the first side always contains $`C-G`$,
so adjoining $`G`$ spans everything obtained by adjoining $`F`$.

On $`F+X+C`$ take
```math
 P=(M/Z)|(F+X+C),\qquad Q=(M/V)|(F+X+C).
```
These rank-four matroids have $`F+X,C`$ as bases and the same restriction
$`H=M|(F+C)`$ on $`F+C`$. Indeed contraction of $`Z`$ or $`V`$ preserves the
independence of every subset of $`F+C`$ since the latter is spanned by $`C`$,
which extends either contracted set to a basis.

Write $`U=F+X`$. A state with rows $`I\subseteq U`$ exchanged for an
equal-sized $`J\subseteq C`$ requires $`U-I+J`$ a basis in $`P`$ and
$`C-J+I`$ a basis in $`Q`$. These tests are also sufficient.
For $`I=F,J=G`$ both tests hold by the original choice of $`G`$.
Moreover the first step of the exchange in $`N`$ shows that for some
$`i\in X,b\in C-G`$,
```math
 U-i+b\text{ is a basis in }P,\qquad
 F+(C-G-b)+i\text{ is a basis in }Q.                 \tag{1}
```

## Enumerating possible restrictions

Here is the [finite calculation](../code/rank_eight_sparse.py).
All constraints used are necessary. It is harmless to include records
which do not actually arise from matroids.

The dual $`H^*`$ has rank two, with basis $`F`$ and spanning set $`C`$.
Enumerate its loops and parallel classes, keeping one representative
per list of class sizes with each class marked if it contains an element
of $`F`$. This covers every labeling up to permutations of $`F`$ and of $`C`$,
because the two members of $`F`$ are in distinct classes.

For each $`H`$ describe a candidate $`P`$ by $`H`$ and three smaller matroids
on $`F+C`$ as follows.
```math
 T=P/X,\qquad L_x=P/x\setminus y,\qquad L_y=P/y\setminus x.
```
These determine exactly the possible bases of $`P`$ using both, just $`x`$,
or just $`y`$ of the added labels. List every rank-two $`T`$ with basis $`F`$.
To list $`L_x`$, consider $`(P\setminus y)^*`$, of rank three on $`F+x+C`$.
It has $`F+x`$ as a basis and $`C`$ spanning because $`F+x`$ is independent
in $`P\setminus y`$. Thus it occurs in the
[rank-three enumeration](rank-seven.md#the-finite-test).
Contracting $`x`$ must yield $`H^*`$, and deleting it gives $`L_x^*`$.
Use the same list for $`L_y`$. No cocircuit of $`T`$ can meet a circuit of
$`H,L_x`$ or $`L_y`$ in a singleton. For the first condition, $`T`$ is a
contraction and $`H`$ a deletion of $`P`$. For the second they are respectively
a contraction and a deletion of $`P/x`$, and for the third use $`P/y`$.
In the program the circuits are found as dual cocircuits by
listing the nonempty sets of completions of independent sets one short
of a basis.

## A necessary test for each candidate

Suppose the four steps are impossible. We can test each candidate $`P`$
separately, since the part of $`Q`$ needed for exchanges on $`F`$ is just
$`H`$. Call a pair $`G'\subset C`$ a serial choice on $`F`$ if it is a basis
of $`T`$ and $`H^*`$ and some $`F-a+b`$ with $`a\in F,b\in G'`$ is a basis
of both. This says precisely that $`F`$ can be exchanged first for $`G'`$.
There is at least one such choice by the prescribed pair theorem.

For every such choice let $`J=C-G'`$. In the two rank-two matroids
obtained by contracting $`G'`$ in $`P,Q^*`$ and restricting to $`X+J`$,
both $`X`$ and $`J`$ are bases. These two bases cannot exchange serially
in the two matroids simultaneously. Thus at $`J`$ each member of $`X`$
has disjoint nonempty supports, hence opposite singletons, and in each
matroid they are different for $`x,y`$ by independence. In particular
the two sets
```math
 \{b\in J:C-b+x\text{ is a basis of }P\},
 \qquad
 \{b\in J:C-b+y\text{ is a basis of }P\}
```
are distinct singletons. This tests $`L_x,L_y`$.

The same conditions hold for $`Q`$, by starting at the feasible
endpoint $`V+X+F,Z+C`$ and reversing the four steps. In particular the
prescribed pair theorem still exchanges $`F`$ with a pair in $`C`$, since
$`C`$ spans $`F`$.

## Joining the records

Pair the surviving records for $`P,Q`$ at the same $`H`$. For each pair
try all states with $`|I|=|J|=2`$. At a feasible such state it suffices
that some first exchange uses a row in $`I`$ and a column in $`J`$, and
some reverse first exchange uses a row in $`U-I`$ and a column in $`C-J`$.
The other step on each half is automatic.

The 25 types of $`H^*`$ give 3,998 individual records and 1,153,292
ordered pairs at matching $`H`$. Of these 9,568 admit no four-step path.
None of the latter allows a choice of $`G`$ satisfying feasibility on $`F`$
and (1). Thus the required cut in $`N`$ always gives a lift.
