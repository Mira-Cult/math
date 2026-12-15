# Points occurring in at most three generators

[Back to the collection overview](../README.md)


Let $`\mathcal F`$ consist of all distinct unions of a finite nonempty
collection of nonempty finite sets $`A_u`$, including the empty union.
A probability law on $`\mathcal F`$ is increasing if
$`\Pr(B)\le\Pr(C)`$ whenever $`B\subseteq C`$ in $`\mathcal F`$. In particular,
uniform counting is allowed.

**Theorem.** Suppose that no point belongs to more than three generators.
Under every increasing law on $`\mathcal F`$ some point occurs with
probability at least $`1/2`$.

The generator sizes and their pairwise intersections are unrestricted.
Removing the empty union only increases the frequencies under uniform
counting. This answers Frankl's union-closed sets conjecture for these
families. The unweighted graph case goes back to [Knill94](../references.md),
Theorem 3.1. For comparison, [HG26](../references.md) reports a stronger
bound for **every** point for uniform generators with exactly three
occurrences per point and large incidence girth. The arguments below
do not imply such an individual bound.

## Counting on the generator set

Let $`V`$ index the generators and give each point $`p`$ a nonempty edge
$`E_p=\{u:p\in A_u\}`$ in $`V`$. Denote the family of distinct edges by
$`\mathcal H`$. Call a subset of $`V`$ admissible if it is a union of edges,
allowing the empty union. Write $`\mathcal U`$ for the admissible subsets.

When some generators are chosen, the points absent from their union
are exactly those whose edges are contained in the unchosen vertices.
Replace the unchosen vertices by the union $`S`$ of all edges contained
in them. This gives the same absent points, which recover $`S`$ as
the union of their edges. Every admissible $`S`$ arises by choosing the
generators outside $`S`$. This is an order-preserving bijection from
complements of members of $`\mathcal F`$ to $`\mathcal U`$. The probability
of absence of $`p`$ is $`\Pr(E_p\subseteq S)`$, and $`S`$ has an antitone
law, meaning that smaller admissible sets have at least as much weight.

It suffices to prove each average inequality for $`S`$ uniform on any
nonempty downset $`\mathcal D`$ of $`\mathcal U`$. Indeed an antitone weight
is a nonnegative combination of indicators of its upper level sets,
which are such downsets relative to $`\mathcal U`$.

Fix $`S\in\mathcal D`$. Call an edge active if it is contained in $`S`$.
For $`u\in S`$, put
```math
D_S(u)=\{a\in S:\text{every active edge through }a\text{ contains }u\}.
```
This defines a preorder $`a\preceq u`$ on $`S`$ by membership in $`D_S(u)`$.
Every active edge meeting an equivalence class contains that class and
all vertices above it. The set $`S\setminus D_S(u)`$ is admissible as
the union of the active edges avoiding $`u`$. In particular deleting a
minimal class preserves admissibility. All such deletions stay in
$`\mathcal D`$.

We count triples $`(S,u,E)`$ for $`S\in\mathcal D`$ and $`u\in E\in\mathcal H`$.
Call one present if $`E`$ is active and absent otherwise. Assign a
nonnegative mass to each incidence $`(u,E)`$, the same at every $`S`$.
We will send present mass to absent triples, subdividing it as needed
and using each absent triple up to its mass.

For later use, let $`C`$ be a minimal class at $`S`$, choose a representative
$`a\in C`$, and consider the following two collections of absent triples
as $`F`$ ranges over the inactive edges through $`a`$.
```math
(S,a,F),\qquad (S\setminus\{a\},a,F).\qquad\text{(1)}
```
We use the second collection only when $`C=\{a\}`$. All these collections
are disjoint across states $`S`$ and classes $`C`$. The output identifies
$`a`$ and $`F`$, and whether the output set contains $`a`$ tells us which
form was used and recovers $`S`$.

## A proof for arbitrary generator sizes and intersections

We may remove repeated generators and identify points having the same
edge. This keeps the inclusion order on rows and all relevant occurrence
probabilities. If a generator now has one point, adjoining it injects
the rows missing that point into those containing it. If a generator
has two points, adjoining it injects the rows containing neither into
those containing both. The injections move weights upward, giving a
point of frequency at least half. We may therefore assume that every
vertex has at least three distinct incident edges.

### Choosing the masses

Call a vertex $`a`$ a *child* if all its incident edges contain some
other vertex $`u`$, its *parent*. In terms of generators this means
$`A_a\subsetneq A_u`$. The parent is unique. Two different parents
would force at least three distinct edges to contain the same three
vertices, impossible since all edges have size at most three. For the
same reason a parent cannot itself be a child.

We choose masses $`w(u,E)\in[0,1]`$ with
$`\sum_{E\ni u}w(u,E)=2`$ at every vertex. Unless otherwise specified,
unselected incidences have mass zero.

- At a child select two distinct incident edges and give their
  incidences mass one each.
- At a parent $`u`$ select two incident edges meeting only at $`u`$ and
  give their incidences mass one each. If $`u`$ has at least two children,
  designate two of them, $`c_1,c_2`$. Choose an edge through $`c_1`$
  avoiding $`c_2`$, then one through $`c_2`$ avoiding all vertices of
  the first except $`u`$. If $`u`$ has just one child $`c`$, first choose
  an edge through $`u`$ avoiding $`c`$ by strict containment, then one
  through $`c`$ avoiding all other vertices of the first except $`u`$.
  Each choice through a child forbids at most two of its at least
  three edges, since only one additional vertex can occur besides
  the child and parent.
- At a vertex $`u`$ of neither kind make the same choice of two edges
  meeting only at $`u`$ if possible. Otherwise the distinct sets
  $`E\setminus\{u\}`$ for edges through $`u`$ meet pairwise and have no
  common vertex. They must be the three sides of a triangle. Indeed
  no singleton is possible, and two sides $`\{x,y\},\{x,z\}`$ force
  a third side $`\{y,z\}`$ avoiding $`x`$. No further side can meet all
  three. Give all three incidences mass $`2/3`$.

Two observations will be used for every state $`S`$.

1. If $`u`$ is not a child and there is a different $`v`$ with $`u\preceq v`$,
   the active mass at $`u`$ is at most one. The selected edges meet only
   at $`u`$ in the two-edge case. In the triangle case any two active
   edges would make the third active as well, excluding $`v`$.
2. Two equivalent vertices cannot both have active mass greater than
   one. By the first observation both would be children, and the two
   selected edges through the first would contain both children as
   well as the first child's parent. These three vertices are distinct.

We will prove
```math
\sum_{E\in\mathcal H}\left(\sum_{u\in E}w(u,E)\right)
              \Pr(E\subseteq S)\ \le\ |V|.
```
The coefficients sum to $`2|V|`$, so the desired point exists. We work
on an arbitrary nonempty downset as above. Whenever we use the
collections (1), choose a child as class representative if one is
available.

### Paying for minimal vertices and allocating the collections

For each $`u`$ in a minimal class send its present triples directly to
$`(S\setminus D_S(u),u,E)`$. The deleted class is contained in $`E`$, so
adjoining $`E`$ recovers $`S`$ and this assignment is injective. The label
$`u`$ is absent from the output set. Restoring $`u`$ alone either fails
admissibility or restores $`E`$, so this assignment avoids (1).

Let $`C`$ be a minimal class with representative $`a`$ and a vertex
strictly above it. Write $`k`$ for the number of active edges through
$`a`$. Each of these edges contains $`C`$ and every vertex strictly above
it.

- If $`k=1`$, let $`E`$ be that sole edge. Allocate one collection in (1)
  to each vertex strictly above $`C`$. There are at most $`3-|C|`$ such
  vertices, and each collection gives capacity $`2-w(a,E)\ge1`$.
- If $`k\ge2`$, then $`C=\{a\}`$ and there is exactly one vertex strictly
  above $`C`$, since distinct edges cannot share three vertices. Allocate
  both collections to this vertex. When $`a`$ is not a child they give
  capacity at least two by observation 1. When $`a`$ is a child its
  parent is that unique vertex. Call a class of this last kind
  *exceptional*.

Fix a nonminimal $`u\in S`$. Its active mass is at most two. We use
the collections allocated to $`u`$ whenever they suffice.

### A unique minimal class below $`u`$

Let $`C`$ be this class. Every vertex of $`D_S(u)`$ lies weakly above
$`C`$. Thus each active edge $`E`$ through $`a`$ contains $`D_S(u)`$. We
have the additional absent triple
```math
(T,a,E),\qquad T=S\setminus D_S(u),
```
of capacity $`w(a,E)`$. Indeed $`T\cup\{a\}`$ is inadmissible since
$`a\preceq u`$ and $`a\ne u`$. This excludes both collections in (1).
Adjoining $`E`$ recovers $`S`$. At that state the minimal-vertex assignment
with label $`a`$ deletes only $`C`$, leaving $`u`$ behind, so it cannot give
this triple.

Two uses of the same additional triple for different vertices would
recover the same $`S`$ and the same deleted set, so those vertices
would be equivalent. When $`k\ge2`$ there is only one vertex strictly
above $`C`$ anyway. When $`k=1`$ we use this additional triple only for
vertices whose active mass is greater than one. Observation 2 shows
that there is at most one such vertex per equivalence class.

When $`k=1`$ the additional capacity augments $`2-w(a,E)`$ to two.
When $`k\ge2`$ the additional triples cover all active incidences through
$`a`$ and even one collection covers all inactive ones. Again the sum
of the capacities is at least two.

### Several minimal classes below $`u`$

If any nonexceptional class has $`k\ge2`$, or two classes have $`k=1`$,
the allocated collections suffice. In the remaining cases there is
at least one exceptional class and at most one class with $`k=1`$.
The exceptional classes are singleton children of $`u`$, so $`u`$ is a
parent with two selected edges meeting only at $`u`$.

We will sometimes pay for a selected active edge $`E`$ at $`u`$ by
deleting a minimal class $`B`$ contained in $`E`$, sending $`(S,u,E)`$ to
```math
(T,u,E),\qquad T=S\setminus B .
```
We ensure that $`u`$ is nonminimal at $`T`$ or that a child of $`u`$ lies
in its class at $`T`$. In either case $`u`$ cannot be the representative
of a minimal class there. Since $`u\in T`$, this excludes both
collections and every preceding direct assignment and additional
triple. These new assignments are injective by restoring $`E`$.

In particular, deleting $`B`$ is allowed if any exceptional class
below $`u`$ in the original state survives. Its child is still weakly
below $`u`$, so if $`u`$ becomes minimal they are equivalent.

If no class below $`u`$ has $`k=1`$, there are at least two exceptional
children there. Each selected active edge at $`u`$ contains its
designated child. A minimal class weakly below that child must be
exceptional, and its only strict upper vertex is $`u`$. Thus the
designated child itself forms that exceptional class. Delete it to
pay for this edge, leaving another exceptional child.

Finally suppose there is just one class $`C`$ with $`k=1`$. Its collection
has capacity at least one, so it suffices to handle the case in which
both selected edges are active. If either meets $`C`$, it contains $`C`$.
Delete $`C`$ to pay for that edge, leaving an exceptional child. Pay for
the other edge from the collection.

If neither selected edge meets $`C`$, at least one selected edge contains
an exceptional child. This is immediate if $`u`$ has only one child.
Otherwise consider the two designated children. Each has a minimal
class weakly below it, necessarily below $`u`$. If that class is
exceptional, the child itself forms that class as before. If neither
is exceptional, both are weakly above $`C`$. The sole active edge through
$`C`$ must then contain $`u`$, both designated children and $`C`$, which
is impossible since $`C`$ meets neither selected edge.

Delete such an exceptional child to pay for its selected edge. The
other selected edge remains active since the edges meet only at $`u`$.
The members of $`C`$ remain weakly below $`u`$. If $`u`$ became minimal they
would be equivalent to it, forcing that other edge to contain $`C`$.
Thus $`u`$ remains nonminimal and the assignment is valid. Pay for the
other edge from the collection of $`C`$. This completes the proof.

## More specific average inequalities

The following arguments give explicit alternative weights under extra
hypotheses. In particular, if the generators have equal size and each
point occurs in exactly three of them, the ordinary average point
frequency is at least $`1/2`$.

## Equal total weights on generators

Combining weights of points with the same edge, take $`c_E\ge0`$ such
that $`\sum_{E\ni u} c_E=d>0`$ at every vertex. We claim
```math
\sum_{E\in\mathcal H}|E|c_E\Pr(E\subseteq S)
      \le \tfrac12\sum_{E\in\mathcal H}|E|c_E.\qquad\text{(2)}
```
Use mass $`c_E`$ on $`(u,E)`$.

For a present triple with $`D_S(u)\subseteq E`$, set $`T=S\setminus D_S(u)`$.
Send it directly to $`(T,u,E)`$ except when $`|D_S(u)|>1`$ and
$`T\cup\{u\}`$ is admissible. In that case send it to $`(T,v,E)`$ for
any $`v\in D_S(u)\setminus\{u\}`$. Here $`T\cup\{v\}`$ is inadmissible
since every active edge through $`v`$ in $`S`$ contains $`u`$. Thus a
direct output $`(T,a,E)`$ has $`a\notin T`$, and either $`T\cup\{a\}`$ is
inadmissible or $`E\subseteq T\cup\{a\}`$. This excludes both forms
in (1). Also $`S=T\cup E`$ and $`D_S(u)=S\setminus T`$ are determined.
If two vertices have the same $`D_S`$, they are equivalent and neither
could be restored alone. Both would keep their original labels.
Consequently the direct assignments are injective.

For a remaining present triple choose $`x\in D_S(u)\setminus E`$ and a
minimal class $`C`$ at or below the class of $`x`$. Then $`C\cap E=\varnothing`$
since an active edge containing a member of $`C`$ must contain $`x`$.
In particular $`u`$ lies strictly above $`C`$. At most $`3-|C|`$ vertices
lie strictly above it, as they all belong to each active edge through
its representative $`a`$.

Let $`k`$ be the total weight of active edges through $`a`$. They all
contain $`u`$, so for each such $`u`$ the remaining mass assigned from
$`u`$ to $`C`$ is at most $`d-k`$. Each collection in (1) has exactly
that capacity. Give one collection to each vertex strictly above $`C`$.
There are enough even for $`|C|=2`$, when just the first collection
is used. This proves (2).

## Unequal sizes and bounded intersections

Here all degrees count distinct edges. Put $`d_u=|\{E:u\in E\}|`$.
Identifying points with identical edges preserves the inclusion order
on rows and the occurrence probabilities of the remaining points.
If some generator now has size one, adjoining it injects the rows
missing its point into those containing it, moving weights upward.
A generator of size two similarly injects rows containing neither point
into those containing both. The two frequencies then sum to at least
one. Thus suppose
```math
d_u\ge3,\qquad
 |\{E:u,v\in E\}|\le \min(d_u,d_v)/2\quad(u\ne v).
```
We prove
```math
\sum_{u\in V}\frac1{d_u-1}\sum_{E\ni u}\Pr(E\subseteq S)
       \le \tfrac12\sum_{u\in V}\frac{d_u}{d_u-1}.\qquad\text{(3)}
```

Use incidence mass $`b_u=1/(d_u-1)`$. Fix $`S`$ and a minimal class $`C`$
with representative $`a`$ and some vertex $`u`$ strictly above $`C`$.
Let $`k`$ be the number of active edges through $`a`$. Each available
collection in (1) has mass $`(d_a-k)b_a`$.

- If $`k=1`$, each collection has mass one. As before, assign one to each
  vertex strictly above $`C`$.
- If $`k\ge2`$, the class is a singleton and $`u`$ is the only vertex strictly
  above it. Otherwise two distinct edges would share three vertices.
  Give both collections to $`u`$. Since $`2k\le\min(d_a,d_u)`$, their
  combined mass is
```math
\frac{2(d_a-k)}{d_a-1}\ge \frac{2k}{2k-1}\ge 1+b_u .
```

For $`u`$ in a minimal class, $`D_S(u)`$ is that class and is contained
in every active edge through $`u`$. Send each present triple directly
to $`(S\setminus D_S(u),u,E)`$. These outputs avoid (1) since restoring
$`u`$ alone either gives an inadmissible set or restores $`S`$ containing
$`E`$. All direct assignments with $`D_S(u)\subseteq E`$ and unchanged
label $`u`$ are injective since adjoining $`E`$ recovers $`S`$.

If $`u`$ has a minimal class strictly below it, use the collections
assigned to $`u`$ to cover its active incidence mass, at most
$`d_u b_u=1+b_u`$. This suffices unless all $`d_u`$ incidences are
active and there is exactly one minimal class $`C`$ below $`u`$, with
$`k=1`$. In this exceptional case let $`E`$ be the sole active edge through
$`C`$. It contains $`D_S(u)`$, because every vertex there has a minimal
class below or equal to its class and that class must be $`C`$. Use the
collection for all incidences other than $`(u,E)`$, leaving mass $`b_u`$.

If a vertex $`v`$ lies strictly between $`C`$ and the class of $`u`$, it
is nonminimal. Hence the triples $`(S,v,F)`$ with $`F`$ inactive through
$`v`$ are unused by (1). No direct assignment uses them since the
direct label is absent from the output set. They have total mass at
least $`(d_v/2)b_v>1/2\ge b_u`$ since every active edge through $`v`$
contains $`u`$. Use them for the remaining mass. No such collection is
assigned twice. Any vertex strictly above $`v`$ is in $`E`$, which already
contains a member of $`C`$ as well as $`v,u`$, leaving room for only $`u`$
strictly above $`v`$.

Otherwise $`D_S(u)`$ consists of the class of $`u`$ and $`C`$. Send the
remaining mass directly to $`(T,u,E)`$ for $`T=S\setminus D_S(u)`$.
If $`u`$ is equivalent to another vertex, restoring $`u`$ alone is
inadmissible. If its class is a singleton, restoring it gives
$`S\setminus C`$, in which $`u`$ has $`d_u-1>d_u/2`$ active edges.
No vertex lies strictly above $`u`$ there, by the intersection bound.
Thus no second collection in (1) at that state was assigned through
$`u`$. This avoids all collisions and proves (3).

## At most two occurrences

The graph case admits a direct choice of incidence weights without
any degree hypothesis. Regard the two-element edges as a simple graph,
marking the vertices that have a singleton edge. Admissible sets are
exactly those in which each unmarked vertex has a neighbour in the set.
If there are no two-element edges, deleting a marked vertex gives
the conclusion. Otherwise use the open graph neighbourhood $`N`$.
There is a nonempty set $`I`$ of nonisolated vertices with a surjection
$`f:I\to N(I)`$ such that $`f(u)\in N(u)`$. Indeed choose $`I`$ maximizing
$`\rho=|I|/|N(I)|`$, which is at least one by taking all nonisolated
vertices. For $`W\subseteq N(I)`$ all neighbours of $`I\setminus N(W)`$
belong to $`N(I)\setminus W`$, so
```math
|I\cap N(W)|\ge\rho |W|\ge|W|.
```
Hall's theorem on separate copies of $`N(I)`$ and $`I`$ gives a matching
covering $`N(I)`$. Complete the map $`f`$ arbitrarily along edges.

We claim $`\sum_{u\in I}\Pr(\{u,f(u)\}\subseteq S)\le |I|/2`$.
For $`S\in\mathcal D`$ and $`u\in I`$, call $`(S,u)`$ present if both
endpoints are in $`S`$. If either endpoint can be deleted preserving
admissibility, delete one and retain $`u`$ as label. If the endpoints
are unmarked and have only each other as neighbours in $`S`$, delete
both and retain $`u`$. These images are absent and are distinct by
restoring the endpoints.

In the remaining case $`u`$ cannot be deleted. Thus it has an unmarked
neighbour $`a`$ whose only neighbour in $`S`$ is $`u`$. This $`a`$ cannot
equal $`f(u)`$, since then deleting $`a`$ would be possible unless the
two-endpoint deletion applied. Hence $`S\setminus\{a\}`$ is admissible
as $`u`$ still has neighbour $`f(u)`$. Take $`t\in I`$ with $`f(t)=a`$.
Since $`t\ne u`$ we have $`t\notin S`$. Send $`(S,u)`$ to
$`(S\setminus\{a\},t)`$. Both endpoints are absent yet $`a`$ has a
neighbour in the output set, excluding the earlier rules. Restore
$`a=f(t)`$ to recover $`S`$, then recover $`u`$ as its unique neighbour in
$`S`$. This completes the injection.


---

[References](../references.md) · [Reproducible certificates](../code/README.md)
