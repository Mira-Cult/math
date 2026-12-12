# Which graphs admit common representatives?

For [positive-fragment membership](../README.md#positive-fragment-membership) we classify the finite directed
graphs to which the [forest gluing theorem](forest-gluing.md#the-statement-and-rank-bound)
extends. A cycle among the cover relations of a partial order can
force incompatible shifts of five short binary patterns. This gives
an obstruction at ordinary quantifier rank three, independently of
the size of the graph.

Let $`\Gamma`$ be a finite alphabet of subsets of a finite predicate set.
On finite words in $`\Gamma^*`$, including the empty word, write
$`u\preceq v`$ for pointwise inclusion at equal length. Use two-variable
logic with order alone. Write $`u\equiv_q v`$ for agreement on all
ordinary sentences of rank at most $`q`$, and $`u\sqsubseteq_k v`$ for
preservation from $`u`$ to $`v`$ of all predicate-positive sentences of
rank at most $`k`$.

Fix a finite digraph $`G`$. We ask whether for every $`q\ge1`$ some
$`k\ge1`$ works for **every** family of words $`(u_v)`$ indexed by its
vertices. Whenever $`u_v\sqsubseteq_k u_w`$ on each edge $`v\to w`$, there
should be one word $`a_v`$ per vertex such that

```math
a_v\equiv_q u_v\quad\text{for all }v,\qquad
           a_v\preceq a_w\quad\text{for all }v\to w.
```


**Theorem.** If $`\Gamma`$ is an antichain, every graph works. Otherwise
the property holds exactly when reachability, including paths of
length zero, is a partial order whose undirected Hasse diagram is a
forest. In the positive cases $`k`$ is computable and polynomial in $`q`$
for fixed $`G,\Gamma`$. In all other cases $`q=3`$ already fails for
every $`k`$, using only two comparable letters.

**Proof.** On an antichain, testing all present bits of a letter by
conjunction identifies it exactly. A negated predicate is therefore
a disjunction of positive letter tests. Use $`x\le x`$ and $`x<x`$ for
the empty conjunction and disjunction. Structural complements are
available by reversing comparisons, so every ordinary sentence has a
positive equivalent at the same rank. At $`k=q`$, each edge gives
ordinary equivalence, and we can use a single word throughout each
weakly connected component.

When reachability is a partial order, each cover is an edge and
every strict relation is a chain of covers. By transitivity of both
comparisons it suffices to impose them on covers. Thus for a forest
the stated bound follows from the forest gluing theorem. Loops impose
no condition.

For necessity choose two letters $`0\subsetneq1`$ in $`\Gamma`$.
Ordinary rank one already forces a representative of a binary word
to use only these two letters. We use the
[middle-factor and concatenation lemmas](separation.md#approximating-ordinary-rank-equivalence).
In particular a constant run can change length without affecting
ordinary rank $`k`$ provided both lengths are at least $`2k`$.

## Mutually reachable vertices

Suppose distinct vertices reach each other. For any $`k\ge1`$ take
$`N\ge2k+2`$ and put

```math
U=1^N0^N \preceq V=1^N\,01\,0^{N-2}
         \preceq U'=1^{N+2}0^{N-2} \equiv_k U.
```

Thus $`U`$ and $`V`$ compare in both directions at positive rank $`k`$.
Assign them to the two vertices, using $`U`$ elsewhere. Common
representatives would have to agree at the two vertices by
antisymmetry of $`\preceq`$. Yet $`V`$ has the scattered subword $`01`$
and $`U`$ does not, a distinction of ordinary rank two.

## An undirected cycle of covers

Suppose now that reachability is a partial order and its Hasse
diagram has an undirected cycle. Use $`<`$ for strict reachability
and $`\parallel`$ for incomparability. Choose a vertex $`a`$ minimal
among the vertices of this cycle in the reachability order. Both
incident covers on the cycle point away from $`a`$. Mark one of
them, say $`a\to b`$.

The set $`D=\{v:v<a\}`$ misses the cycle and is downward closed.
We will give all its vertices words of zeros. On the remaining
vertices we will force the zeros at each vertex to shift as a unit.
The shifts must agree across every unmarked cover outside $`D`$,
while the marked cover requires a shift of one.

The table partitions the vertices outside $`D`$ into five classes.
Each vertex $`v`$ there receives a binary pattern $`B_v`$ with zero set
$`Z_v`$ numbered from zero. The last column lists the possible target
classes of a cover leaving the given class, omitting targets in the
same class.

| Class | Condition on $`v`$ | $`B_v`$ | $`Z_v`$ | Other targets |
| --- | --- | --- | --- | --- |
| $`A`$ | $`v=a`$ | $`00010`$ | $`\{0,1,2,4\}`$ | $`B,Y`$ |
| $`X`$ | $`v<b`$ and $`v\parallel a`$ | $`00100`$ | $`\{0,1,3,4\}`$ | $`B,Y`$ |
| $`B`$ | $`v=b`$ | $`0010`$ | $`\{0,1,3\}`$ | $`T`$ |
| $`Y`$ | $`v\parallel b`$ | $`00110`$ | $`\{0,1,4\}`$ | $`T`$ |
| $`T`$ | $`v>b`$ | $`00`$ | $`\{0,1\}`$ | none |

Indeed no vertex lies strictly between $`a`$ and $`b`$, so the vertices
strictly below $`b`$ outside $`D`$ are precisely $`A`$ and $`X`$. No cover
from either can go strictly above $`b`$, and there are no comparisons
between $`A`$ and $`X`$. A vertex incomparable to $`b`$ cannot reach $`b`$
or anything below it. These facts give the listed possibilities.

For each cover $`v\to w`$ outside $`D`$ there is exactly one integer $`t`$
such that

```math
t+Z_w\subseteq Z_v .
```

It is $`1`$ on $`a\to b`$ and $`0`$ otherwise. Within one class a finite
nonempty set admits only the zero translation into itself. For target
$`Y`$ the target set contains both $`0`$ and $`4`$, forcing $`t=0`$, and it
is contained in both possible source sets. For target $`T`$, both
possible sources $`B`$ and $`Y`$ have just one consecutive pair of zeros,
starting at zero. Finally $`\{0,1,3\}`$ fits in the set for $`X`$ only
without a shift and in the set for $`A`$ only after a shift of one.

Given $`k\ge1`$, choose $`N\ge2k+1`$. Use words $`u_v`$ of common length
$`2N+5`$, all zeros on $`D`$ and with zero sets $`N+Z_v`$ elsewhere,
numbering positions from zero. Every comparison starting in $`D`$
holds pointwise, and none enters $`D`$ from outside. On any one
cover outside $`D`$ shift the zeros of $`u_w`$ to the right by the
prescribed $`t`$, keeping the length fixed. Both outer runs of ones
retain length at least $`2k`$, so the resulting word agrees with
$`u_w`$ at ordinary rank $`k`$. Its zero set is contained in that of
$`u_v`$. Thus $`u_v\sqsubseteq_k u_w`$ holds on each cover.

## Fixing the patterns at rank three

For each of the five patterns $`B_v`$ the language $`1^*B_v1^*`$ is
definable by an ordinary sentence of rank at most three. First
require every letter to be $`0`$ or $`1`$. Let $`h`$ and $`m`$ be the
numbers of zeros and ones in $`B_v`$. Require $`B_v`$ as a scattered
subword and forbid both scattered subwords

```math
0^{h+1},\qquad 0\,1^{m+1}\,0.
```

Requiring $`B_v`$ and forbidding $`0^{h+1}`$ force exactly $`h`$ zeros,
so every scattered occurrence of $`B_v`$ uses all of them.
The last test permits at most $`m`$ ones between the first and last
zero. The chosen occurrence already uses $`m`$ such ones, since the
pattern starts and ends with zero. Thus it occupies the entire
interval between and including those zeros. Conversely a word of
$`1^*B_v1^*`$ satisfies all these tests.

All three scattered subwords have length at most five because
$`|B_v|\le5`$, $`h\le4`$ and $`m\le2`$. For any such subword quantify a
central position $`x`$ with its specified letter. At $`x`$ require the
specified left and right chains independently by conjunction. For
instance, two letters $`c,d`$ in order to its left are tested by

```math
\exists y\bigl(y\lt x\land d(y)\land
                   \exists x\,(x\lt y\land c(x))\bigr),
```

where letter tests are exact and the inner $`x`$ is local to the
chain. Use the reverse comparisons on the right, starting with
the nearer letter there too. Each side uses at most two nested
quantifiers, so the outer choice gives rank at most three.
Negating the forbidden tests preserves the rank.

Consequently in any common assignment at $`q=3`$ the zero set of
$`a_v`$ outside $`D`$ is $`s_v+Z_v`$ for some integer $`s_v`$. Pointwise
inclusion on a cover $`v\to w`$ outside $`D`$ requires
$`s_w+Z_w\subseteq s_v+Z_v`$, so $`s_w-s_v`$ is the unique shift found
above. The unmarked edges of the cycle force $`s_a=s_b`$,
contradicting $`s_b-s_a=1`$. $`\square`$

## Regular guards

The same classification holds for the
[all-ranks equivalence](forest-gluing.md#all-ranks-at-a-fixed-radius)
at radius zero required uniformly over regular guards $`L_v`$.
In the positive cases apply the theorem for each $`q`$ and use
positivity for the reverse implication.

In both counterexamples there are fixed regular guards such that
for every $`k`$ one can choose $`u_v\in L_v`$ satisfying all the
positive rank-$`k`$ comparisons, yet at $`q=3`$ no choice admits
common representatives. For mutually reachable vertices take
$`1^*0^*`$ at the vertices assigned $`U`$ and $`1^*\,01\,0^*`$ at
the vertex assigned $`V`$. The former binary language forbids
the scattered subword $`01`$. The latter requires $`01`$ and forbids
$`001`$ and $`011`$. Thus the first zero and the last one must be
adjacent in that order.

For a cycle of covers take $`L_v=0^*`$ on $`D`$ and $`L_v=1^*B_v1^*`$
elsewhere. The all-zero words of the common length used above
belong to the former guards. The latter guards are closed under
ordinary rank-three equivalence, so the cycle alone excludes all
common assignments regardless of the words chosen on $`D`$.

All these guards are bounded, each lying in a product of stars of
fixed words. They are also Boolean combinations of scattered
subword tests of length at most five, including the exclusion of
all other letters. Failure of the equivalence implies no
undecidability result for the original all-ranks comparison problem.
