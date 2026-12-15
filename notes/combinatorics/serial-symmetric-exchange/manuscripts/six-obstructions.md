# Full serial exchange from two rank-three minor exclusions

The argument gives a class for
[full serial exchange](../README.md#the-open-problem). It is motivated by the
four tight hyperedges in
[BS, proof of Theorem 7, Claims 8–11](../references.md#prescribed-and-composite-exchanges).
Here we only need the replacement tests on two rows and two columns. A
rank-three argument propagates these tests backwards along a partial ordering.

Let $`L`$ be $`U_{2,3}`$ with one additional element parallel to a point. Thus $`L`$
has rank two on four elements with one parallel pair, and is self-dual up to
isomorphism by complementing its bases. Put
```math
 T_0=U_{1,2}\oplus U_{1,2}\oplus U_{1,2},\qquad
 T_1=U_{1,2}\oplus L .
```
Both matroids are self-dual up to isomorphism.

**Theorem.** If a finite matroid has neither $`T_0`$ nor $`T_1`$ as a minor
then every pair of its bases admits Gabow's two-block orderings.
The orderings can be found deterministically in polynomial time
with an independence oracle on this class.

Contract all common elements of the two bases and restrict to the remaining
labels. A solution lifts by exchanging the two occurrences of each common
element against each other. We may therefore assume the matroid $`M`$ is on two
disjoint bases $`A,B`$. Write $`P=M`$, $`Q=M^*`$. Both matroids avoid the two minors,
as do their minors. Feasibility of a first block means that it is a common basis
of $`P,Q`$, since the other block is its complement.

## A stopped sequence

At a basis the support of an outside element consists of the basis elements that
it can replace. This is the fundamental circuit with the outside element
omitted. In particular the outside element lies in the span of its support.
Contracting some basis elements intersects each remaining support with the
remaining basis.

Suppose we have performed a monotone sequence of exchanges, with feasible first
block $`C`$. Write $`U=C\cap A`$ and $`V=B-C`$. Assume $`U,V`$ are nonempty and there is
no feasible next exchange. Form a directed bipartite graph on $`U,V`$. Orient
$`a\to b`$ for $`a\in U,b\in V`$ when $`C-a+b`$ is a basis in $`P`$, and $`b\to a`$ when
it is a basis in $`Q`$. There are no opposite arcs by assumption. Each vertex has
an incoming and an outgoing arc by basis exchange between $`C`$ and the target $`B`$
in each matroid.

Every arc $`d\to a`$ on a directed cycle belongs to a directed four-cycle. To see
this take a shortest cycle containing the arc, written
```math
 a_1\to b_1\to a_2\to b_2\to\cdots\to a_k\to b_k\to a_1 ,
 \qquad a_1=a,\quad b_k=d .
```
Suppose $`k\ge3`$. Consider in $`P`$ the supports of $`b_1,b_2,b_3`$ on $`a_1,a_2,a_3`$.
Each $`a_i\to b_i`$ is present. There is no $`a_i\to b_j`$ with $`i<j`$ since that
gives a shorter cycle still containing $`d\to a`$. Nor can $`a_2\to b_1`$ or
$`a_3\to b_2`$ occur, by the absence of opposite arcs. Thus at most $`a_3\to b_1`$
is present in addition to the diagonal. Contract $`C-\{a_1,a_2,a_3\}`$ and
restrict to these six labels. With just the diagonal the result is $`T_0`$. With
the extra arc the result is $`T_1`$, since $`a_2,b_2`$ are parallel and the other
four elements lie on the line of $`a_1,a_3`$, with $`b_3`$ parallel to $`a_3`$ and
$`b_1`$ parallel to neither. This contradiction proves the assertion.

A directed four-cycle $`a\to b\to c\to d\to a`$ gives a checkerboard. On these
four labels the allowed exchanges in $`P`$ are $`ab,cd`$, and in $`Q`$ they are
$`ad,cb`$. Replacing $`a,c`$ simultaneously by $`b,d`$ is feasible. Indeed in either
matroid, after contracting $`C-\{a,c\}`$, the two outside labels are parallel to
distinct elements of the remaining basis. The same observation applies at any
state with this checkerboard.

## Moving a checkerboard back one step

Suppose a checkerboard is present at a feasible state just after an exchange of
$`x`$ for $`y`$, with $`a,c,b,d`$ still unused. Either the single exchange can be
replaced by three feasible exchanges using these six labels, or the same
checkerboard was present just before the step.

To prove this, contract the elements of the current first block other than
$`a,c,y`$ in each matroid and restrict to these six labels. In both resulting
rank-three matroids
```math
 X=\{x,a,c\},\qquad W=\{y,a,c\},\qquad Y=\{y,b,d\}
```
are bases. These represent the preceding, current and doubly exchanged first
blocks. A possible first exchange from $`X`$ and a possible last exchange into
$`Y`$, each feasible for both matroids and disjoint in their labels, suffice. The
remaining row and column give the middle step.

Consider one of the two rank-three matroids. Let $`f`$ be its bijection from
$`\{a,c\}`$ to $`\{b,d\}`$ given by the allowed checkerboard edges at $`W`$. For each
row $`r`$ the support of $`f(r)`$ in $`W`$ contains $`r`$ and is contained in $`\{r,y\}`$.
Put
```math
 I=\{r\in\{a,c\}:W-r+x\text{ is a basis}\},\qquad
 J=\{z\in\{b,d\}:W-y+z\text{ is a basis}\}.
```
If $`I`$ is empty then $`x`$ is parallel to $`y`$, and if $`J`$ is empty then each
$`f(r)`$ is parallel to $`r`$. Thus if both are empty the matroid is $`T_0`$. If
exactly one is empty the other must have size two. Indeed if the other were a
singleton, writing $`r`$ for the row such that $`r\in I`$ or $`f(r)\in J`$ and $`s`$ for
the other row, the elements $`s,f(s)`$ would be a parallel pair. The other four
elements $`r,y,x,f(r)`$ lie on a line with exactly one parallel pair, giving
$`T_1`$.

The following replacement tests hold in this matroid.

| Condition | Equivalent first-step test | Equivalent last-step test |
|---|---|---|
| $`r\in I`$ | $`X-r+y`$ is a basis | $`Y-f(r)+x`$ is a basis |
| $`f(r)\in J`$ | $`X-x+f(r)`$ is a basis | $`Y-y+r`$ is a basis |

The first-step tests follow from the definitions. For the first row's last
test, contract $`y`$ and use the parallel pairs. For the second row's last test,
$`r,f(r)`$ span the line of $`r,y`$ exactly when $`f(r)`$ is not parallel to $`r`$. The
other column is outside that line.

If $`I`$ has size two in one matroid and is nonempty in the other, then the two
$`I`$ sets have a common row and the two $`f(I)`$ sets have a common column. Use
that row with $`y`$ first and $`x`$ with that column last. The second row of tests
gives the same conclusion if $`J`$ has size two in one matroid and is nonempty in
the other, using the intersections of the two $`J`$ sets and of the two
$`f^{-1}(J)`$ sets.

Thus if one of the four sets is empty and no three-step alternative exists, the
ordered pair of sizes $`(|I|,|J|)`$ is $`(0,2)`$ in one matroid and $`(2,0)`$ in the
other. In each matroid the checkerboard persists at $`X`$, since either $`x,y`$ are
parallel or each $`f(r)`$ is parallel to $`r`$. We may now assume that $`I,J`$ are
singletons in both matroids.

Again work in one matroid. Write $`I=\{r\}`$, let $`s`$ be the other row, and put
$`u=f(r),v=f(s)`$. The support of $`x`$ in $`W`$ is $`\{r,y\}`$, since $`X`$ is a basis.
The elements $`x,u`$ lie on the line of $`r,y`$. They cannot be parallel. If they
were, then $`u\in J`$ and hence $`v`$ would be parallel to $`s`$, giving $`T_1`$ on the
six labels. Thus $`x,u`$ span that line. Both $`s,v`$ lie outside it. Consequently
```math
 Y-y+x=\{x,u,v\},\qquad X-r+u=\{x,s,u\},\qquad X-s+v=\{x,r,v\}
```
are bases. In particular $`xy`$ is a common possible last exchange and all
original checkerboard edges remain allowed in their respective matroids at $`X`$.
If any other edge on the four labels is allowed in either matroid then it is
common, and together with the last exchange $`xy`$ it gives three steps. Otherwise
the same checkerboard holds at $`X`$, proving the assertion.

## The contradiction

Take a longest sequence, and suppose it stops before completion. For each
directed four-cycle at the stopped state, move its checkerboard backwards
through the sequence. The three-step alternative at any stage would lengthen the
sequence by two. Indeed follow those three steps and then resume the original
later steps. At every later level the first block differs from its original
value only by exchanging $`a,c`$ for $`b,d`$, which is feasible by the checkerboard
already established there. The extra labels were unused throughout the original
sequence. Thus every such checkerboard persists to the initial state.

Choose a strongly connected component of the directed graph with no incoming arc
from outside. Every vertex has an incoming arc, so the component contains some
$`a\in U`$. Each arc $`d\to a`$ lies within this component, hence lies on a directed
cycle. By the first argument it belongs to a directed four-cycle. Its
checkerboard at the initial state says that $`A-a+d`$ is not a basis of $`M`$.

Write $`X_0=A-U`$ for the processed original rows. In $`M/X_0`$ restricted to
$`U\cup V`$, both $`U`$ and $`V`$ are bases, by the initial first block and the
stopped complementary block $`X_0\cup V`$. Symmetric exchange for $`a`$ gives
$`d\in V`$ with both $`U-a+d`$ and $`V-d+a`$ bases there. Indeed the fundamental
cocircuit of $`a`$ at $`U`$ and its fundamental circuit at $`V`$ cannot intersect just
in $`a`$, since a cocircuit's complement is a flat. The second basis condition
says $`X_0\cup V-d+a`$ is a basis in $`M`$, so $`C-a+d`$ is a basis in $`Q`$. Thus
$`d\to a`$ is an arc. But the first basis condition says $`A-a+d`$ is a basis in
$`M`$, a contradiction.

The proof also gives a polynomial-time construction. Extend any current sequence
greedily until stuck. Find the directed four-cycles, and for each such cycle
scan the sequence backwards, testing all three-step alternatives at each stage.
The contradiction shows that a lengthening is always found. All tests require
only full-block basis queries and the sequence length can increase at most $`|A|`$
times.

## Comparison with split matroids

Both $`T_0,T_1`$ have the five-element minor
```math
 F=U_{1,2}\oplus U_{1,2}\oplus U_{0,1}.
```
In $`T_0`$ contract any point. In $`T_1`$ contract a point in the parallel pair of
$`L`$. Thus excluding just $`F`$ suffices, and dually excluding just $`F^*`$ suffices.

Here is a criterion that allows nesting in a split presentation. Suppose a
rank-$`n`$ matroid has as bases the $`n`$-sets satisfying bounds
$`|C\cap H|\le r_H`$ with **integer** capacities $`r_H`$.
Assume that for all **incomparable** constraint sets
```math
 |H\cap K|\le r_H+r_K-n .
```
There is no restriction on comparable pairs. We claim that $`F`$ is excluded.

If $`F`$ occurs as a minor, take a basis $`a_1,a_2`$ of this minor, labels $`b_1,b_2`$
parallel respectively to $`a_2,a_1`$, and loop $`z`$. Lift the basis to a basis $`C`$
of the original matroid by adjoining a basis of the contracted set and extending
using deleted elements. The same added elements work for every basis of the
minor since the intermediate sets span the same flat. A dependent set in the
minor remains dependent after the basis of the contracted set is adjoined. Thus
$`a_i`$ cannot be replaced in $`C`$ by $`z`$ or $`b_i`$, but it can be replaced by the
other $`b_j`$.

Each forbidden replacement is witnessed by a tight constraint containing the
outside label and missing the basis label, where tight means $`|C\cap H|=r_H`$. If
a basis is tight on two incomparable constraints then it contains their
intersection and is contained in their union, by counting. Thus two tight
constraints containing the same outside element or missing the same basis
element must be comparable.

The two witnesses for $`z`$ are comparable, so the smaller one $`H`$ contains $`z`$
and misses both $`a_i`$. Each witness $`K_i`$ forbidding $`b_i`$ for $`a_i`$ is
comparable with $`H`$ because both miss $`a_i`$. But $`K_i`$ must contain the other
$`a_j`$ since $`a_j b_i`$ is allowed. Thus both $`K_i`$ contain $`H`$ and must be
comparable since both contain $`z`$. Their opposite memberships on the $`a_i`$
preclude this, proving the claim.

This includes all connected split matroids by
[BS, Proposition 5 and (H1)](../references.md#prescribed-and-composite-exchanges).
The extension on connected matroids is strict. In the
[example with linear deficits](dense-exchanges.md#examples-with-linear-girth-deficits)
use $`n\ge80`$ and $`c=\lfloor n/4\rfloor`$ instead. The same verification works. In
particular $`c+3\le n-2`$, $`2(n-c-1)>n`$, and $`2(c+1)+2<n-c`$. The four removed sets
give extra constraints of capacity $`n-1`$. They meet $`H`$ in $`c+3`$ labels, avoid
$`Z`$, and meet one another in $`n-2`$ labels. Thus all incomparable pairs satisfy
the displayed inequality. These connected examples are neither split nor binary
nor base-orderable, and their deficit sum $`2(c+1)`$ exceeds $`n/4`$. One can even
choose a first basis with $`n-c-1,c,1`$ labels respectively in $`Z,H-Z,E-H`$. Its
complement is also a basis. The outgoing label outside $`H`$ then misses $`c+1`$
neighbors at the first step.

For disconnected matroids the classes are incomparable. Both $`T_0,T_1`$
themselves are split, since each is a direct sum with at most one nonuniform
component, and $`L`$ is split by its single parallel-pair bound [CM, Theorem 1.4
and Proposition 1.5](../references.md#prescribed-and-composite-exchanges). In particular neither $`T_i`$ is the rank-four excluded
minor $`S_0`$ of split matroids, which is $`L\oplus L`$. One can apply the present
theorem separately to components and concatenate the resulting orderings.
