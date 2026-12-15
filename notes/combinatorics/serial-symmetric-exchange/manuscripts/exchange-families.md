# Large exchange families when lines are bounded in both directions

We work in the [prefix framework](long-prefixes.md#framework) for
[Gabow's two-block problem](../README.md#the-open-problem). Let $`A,B`$ be disjoint bases
of a finite matroid $`M`$ on their union, with rows restricted to a prescribed
set in $`A`$. Let $`P=M`$, $`Q=M^*`$. A state $`(X,Y)`$ with $`X`$ a set of permitted
rows and $`Y\subseteq B`$ is feasible when $`A-X+Y`$ is a basis of both $`P,Q`$.
Reachable states are obtained from the empty state by feasible steps adding
one row and one column.

Suppose $`M`$ and $`M^*`$ both exclude $`U_{2,q+2}`$ as a minor, for an integer
$`q\ge2`$. This includes matroids representable over a field of at most
$`q`$ elements. For a representation the hypothesis still holds after the
[occurrence convention](../README.md#the-open-problem), since parallel
copies can be represented by identical columns.

Fix a target $`k\ge 2`$, and set
```math
 H=(k^2+1)^2(3k+2),\qquad L_0=64(q+1)^2 kH^2,\qquad
 E(0)=1,\quad E(h)=L_0E(\lfloor h/2\rfloor)\quad(h\ge1).
```

**Theorem.** Suppose $`|X|=t-1,\ |Y|=t`$ and every state
$`(X+s,Y)`$ with $`s\in S`$ is reachable, where $`S`$ consists of permitted
rows outside $`X`$. Let $`1\le t\le k`$ and $`0\le h\le k-t`$. If
$`|S|\ge E(h)`$ then one such state admits $`h`$ more steps using only rows
in $`S`$. Given the initial paths, one can construct the result
deterministically in polynomial time in the rank and the bit length of $`q`$
using an independence oracle.

For fixed $`q`$, the bound $`E(k)`$ is $`\exp(O(\log^2 k))`$. If no path has length
$`k`$, the theorem bounds the number of unprocessed permitted partners of
each unused column in every reachable state by $`E(k)-1`$. Indeed one can
append that column with each of its partners and apply the theorem. This
will yield a [bound on the length of a prefix](product-prefix.md).

## The projected pair

We use induction on $`h`$, the case zero being immediate. Assume $`h\ge1`$.
Put $`V=B-Y`$. In each of $`P,Q`$ contract $`A-(X+S)`$ and $`Y`$, and keep
only $`S+V`$. Denote the results by $`N_P,N_Q`$. In both, $`S-s`$ is a basis
for each $`s\in S`$, so $`S`$ is a circuit. For $`T\subseteq S`$ nonempty
and $`C\subseteq V`$ with $`|T|=|C|+1`$,
```math
 (X+T,Y+C)\text{ is feasible}\quad\Longleftrightarrow\quad
 S-T+C\text{ is a common basis}.
```
Write $`N_P^T=N_P/(S-T)`$ and similarly for $`Q`$. For every partition
$`V=V_P+V_Q`$ we have
```math
 r_{N_P^T}(V_P)+r_{N_Q^T}(V_Q)\ge |T|-t-1.\qquad\text{(1)}
```
Indeed use the [rank inequality](long-prefixes.md#framework) on rows
$`X+T`$, assigning $`Y`$ to one side. Adding $`Y`$ to both parts and contracting
it in both tests loses at most $`2t`$ in the sum, from a lower bound of
$`|X|+|T|`$.

For $`b\in V`$ in each matroid define a partition of $`S`$. If $`b`$ is a loop,
use just one class. Otherwise in $`(N_P|(S+b))^*|S`$ use the parallel
classes, and likewise in $`Q`$. These are loopless rank-two matroids
because each $`S-s`$ is a basis and $`b`$ is a nonloop. Thus each partition
has at most $`q+1`$ classes. In each test, at the basis $`S-s`$, the support
of $`b`$ consists exactly of the rows outside the class of $`s`$. This
follows by complementing a pair $`s,x`$ to $`S-s-x+b`$. The same rule
holds in the projections $`N_P^T,N_Q^T`$ for $`s\in T`$, intersecting
the support with $`T`$.

## Splitting the family

For a column $`b`$, partition $`S`$ by the pair of classes of a row in
its two tests. Suppose two cells $`I,J`$ differing in both classes have
size at least $`E(\lfloor h/2\rfloor)`$. Then $`(X+x+y,Y+b)`$ is reachable
for all $`x\in I`$, $`y\in J`$. Fix $`y_0\in J`$. Starting with the family
varying $`x\in I`$, obtain
```math
 h_1=\lfloor(h-1)/2\rfloor
```
additional steps by induction, using only rows of $`I`$. Every prefix
from the two-row state onwards remains feasible with $`y_0`$ replaced by
any $`y\in J`$. Indeed the rows used outside $`X`$ have form $`U+y`$ with
$`\varnothing\ne U\subseteq I`$. In the projection to $`U+y`$ in either
matroid, $`b`$ is parallel to $`y`$ by the support rule with $`s\in U`$.
Contracting $`b`$ in this projection therefore has the same effect on
the other used columns as projecting directly to $`U`$. This test is
independent of $`y`$. Starting each path at its corresponding two-row
state gives a new reachable family varying $`y`$ in $`J`$. Induction for
$`h_2=h-1-h_1`$ further steps completes the path.

We may therefore suppose that the large cells of each column, those
of size at least $`E(\lfloor h/2\rfloor)`$, have a common class in one
of the partitions. Indeed if two differ in the first partition they
agree in the second and every other large cell must agree with both
in the second. At least one large cell exists by the size of $`S`$.
Choose such a common class. Call the column of type $`P`$ or $`Q`$ according
to the chosen partition, and write $`D_b`$ for the rows outside its
chosen class. Then
```math
 |D_b|\le L=(q+1)^2 E(\lfloor h/2\rfloor),\qquad
 |S|\ge64 k H^2L.
```

## Blocks and acyclic graphs

We give the construction for type $`P`$, interchanging the two matroids
for type $`Q`$. A block consists of rows $`W+a`$ in $`S`$, and distinct
markers $`C=\{c_i:i\in W\}`$ of type $`P`$ such that
```math
 D_{c_i}\cap(W+a)=\{i\},\qquad
 D=S-(W+a)+C\text{ is a basis in }N_Q.
```
The set $`D`$ is also a basis in $`N_P`$, since in the projection to $`W+a`$
the markers are parallel to their respective rows by the support rule.
In fact every such state is reachable. To shorten it when $`W\ne\varnothing`$,
in $`N_Q^{W+a}`$ insert the unmarked row $`a`$ into the basis $`C`$, removing
one marker $`c_i`$. This is possible since $`a`$ is a nonloop by the circuit
property. Thus we can use row set $`W`$ with markers $`C-c_i`$, now with
$`i`$ unmarked. The marker condition remains true. Repeat to one row
and reverse these deletions, beginning with the corresponding initial
path. A block with $`|W|\ge k`$ consequently suffices.

Start with just $`a`$ in a specified row set. While constructing a block,
form a directed graph on the remaining rows of this set outside
$`W+a`$ and all $`D_c`$ for $`c\in C`$. Use all type $`P`$ columns $`b\notin C`$
with $`D_b`$ disjoint from $`W+a`$. Such a column witnesses an arc
$`x\to y`$ if
```math
 x\in D_b,\qquad D-y+b\text{ is a basis in }N_Q.
```
Loops are allowed. A shortest directed cycle enlarges the block by
adjoining its vertices to $`W`$ and their outgoing witnesses to $`C`$.
Each witness occurs just once, its exception set meets the cycle in
just its tail, and its support in $`N_Q`$ at $`D`$ meets the cycle in just
its head. Any additional incidence would yield a shorter cycle. This
also covers a cycle with one vertex. The enlarged marker condition
follows, and the $`N_Q`$ basis test holds since after contracting the
other members of $`D`$ the witnesses are parallel to the heads. Continue
until the block suffices or its graph is acyclic.

Construct $`v=4H^2L+1`$ blocks of each type, excluding the rows $`W+a`$ of
every preceding block, but using all columns of the chosen type. If
no block suffices, each uses at most $`k`$ rows. There are at least
$`|S|-2kv\ge16kH^2L`$ rows outside them all. Each block excludes at most
$`kL`$ of these rows from its graph by marker exceptions. Choose the $`H`$
outside rows with fewest such exclusions as $`S_0`$. The total number
of exclusions there is at most $`2vkLH/(16kH^2L)\le v/8`$.

## Two graphs on the same rows

For each $`x\in S_0`$, take in $`N_Q^{S_0}`$ a basis of the set of all
type $`P`$ columns $`b`$ with $`x\in D_b`$. This selects at most $`H^2`$ columns
of type $`P`$ altogether. Similarly select at most $`H^2`$ columns of type
$`Q`$. For each type choose a block such that its graph contains every
row of $`S_0`$ and its rows $`W+a`$ avoid every selected exception set
of its type. At most $`v/8+H^2L`$ blocks of that type are ruled out,
since the blocks have disjoint row sets. All the selected columns of
that type are therefore available as witnesses in the chosen graph.

Restrict the two acyclic graphs to $`S_0`$. A set $`R`$ independent
in both graphs has size at most $`3k+1`$. We can suppose $`R`$ nonempty.
Consider type $`P`$ columns $`b`$. If $`D_b`$ misses $`R`$, the column is
a loop of $`N_P^R`$ by the support rule. Otherwise take $`x\in R\cap D_b`$.
Every column chosen in the basis at $`x`$ has no support on $`R`$ in
$`N_Q`$ at the chosen block basis $`D`$, since otherwise there is an arc
out of $`x`$ in $`R`$. Thus those columns lie in the closure of $`D-R`$,
hence of $`(S-R)+C`$. They span $`b`$ in $`N_Q^{S_0}`$, so $`b`$ too lies in
that last closure in $`N_Q`$, since $`S-S_0\subseteq S-R`$. All type $`P`$
columns of the second kind together therefore have rank at most
$`|C|<k`$ in $`N_Q^R`$. The symmetric argument handles the type $`Q`$ columns.
Assigning each column to its loop or bounded-rank side in (1) proves
the assertion.

At least one of the graphs consequently has a path on more than $`k^2+1`$
vertices. Otherwise group vertices by the pair of longest path lengths
starting there, counting vertices. Each group is independent in both
graphs by acyclicity, and the resulting bound $`(k^2+1)^2(3k+1)`$ is
less than $`H`$.

## Lifting a long path

Suppose the path comes from the type $`P`$ block $`W+a,C`$, and retain
the notation $`D=S-(W+a)+C`$. Let its successive vertices be
$`y_1,\ldots,y_d`$. For such a vertex $`y`$ put
```math
 U_y=\{w\in W+a:D-y+w\text{ is a basis in }N_Q\}.
```
Each $`U_y`$ is nonempty. Indeed $`S-y`$ is also a basis, and a replacement
of $`y`$ from that basis is necessarily in $`W+a`$.

Delete the last $`k-1`$ vertices from the path repeatedly, for at most
$`k`$ rounds. In some round the union of the sets $`U_y`$ is unchanged,
since this union is nonempty on every remaining path and has at most
$`k`$ possible labels. Let $`R_0`$ and $`R_1`$ be the paths just before and
after this round, with common union $`T`$. Each vertex of $`R_1`$ starts
a segment of $`k`$ vertices in $`R_0`$.

In $`N_Q`$ use a directed graph on $`W+a`$ with an arc $`w\to j`$ for
$`j\in W`$ if $`D-c_j+w`$ is a basis. There is a path from $`a`$ to $`T`$,
allowing zero length. Otherwise let $`Z`$ be the set of reachable
vertices, including $`a`$. Every element of $`Z`$ has support at $`D`$
avoiding $`R_0`$ and using only the markers indexed by $`Z-a`$. After
contracting $`S-((W+a)\cup R_0)`$ it follows that $`Z`$ has rank at most
$`|Z|-1`$. But $`Z`$ is independent in that contraction, since $`S`$ is a
circuit and $`R_0`$ is nonempty.

Choose a shortest such path $`a=w_0,w_1,\ldots,w_l=i`$ and put
$`C_0=\{c_{w_1},\ldots,c_{w_l}\}`$. Replacing these markers in $`D`$
by $`w_0,\ldots,w_{l-1}`$ gives a basis $`D'`$ of $`N_Q`$. Indeed each
$`w_j`$ can replace $`c_{w_{j+1}}`$ and none of the later markers by
shortestness, so the support test is triangular. Each inserted row
has support disjoint from $`R_0`$, since it is outside $`T`$. Thus
$`D'-R_0`$ and $`D-R_0`$ have the same closure. Every individual support
test at a vertex of $`R_0`$ is unchanged, by adjoining the other rows
of $`R_0`$ to these equal closures.

Choose $`y\in R_1`$ with $`i\in U_y`$. Now $`D'-y+i`$ is a basis in $`N_Q`$.
It uses the remaining markers $`C-C_0`$ and omits just their matched
rows and $`y`$ from $`S`$. Hence this is a reachable block, with unmarked
row $`y`$, by the deletion argument. This also applies when $`l=0`$.

Follow the segment of $`k`$ vertices in $`R_0`$ beginning at $`y`$, adding
each next row with a witnessing column for the corresponding arc.
At each prefix of this segment, the witnesses have exception sets
containing their tails and meeting the segment only at their tails
or earlier vertices, by acyclicity. These sets miss every retained
marker row, and the marker exceptions miss the path. Thus the
$`N_P`$ test holds by triangularity at the basis omitting the last
vertex of the prefix. In $`N_Q`$ at $`D'`$, each witness has its head
in its support, with any other support on the segment strictly later
than the head, again by acyclicity. The row $`i`$ can replace $`y`$.
Thus $`i`$ and the witnesses replace the vertices of the prefix by
triangularity at $`D'`$. In particular witnesses are distinct and unused.
The steps are all feasible, giving at least $`k-1\ge h`$ further steps.
This proves the induction.

## Implementation

All projections and individual supports use basis tests in the original
matroid and its dual, the latter by complementation. The small projected
bases on $`S_0`$ can be found greedily with independence queries, using
the dual rank formula when needed. One only needs shortest directed cycles
and longest paths in acyclic graphs. The induction splits the requested
number of steps into two numbers summing to one less, giving at most
$`2k+1`$ calls. The size hypotheses on $`S`$ bound the block lists and
graph sizes by polynomials in the original rank. All thresholds have
polynomial bit length, proving the stated time and query bounds.
