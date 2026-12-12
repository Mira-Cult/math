# Arbitrarily long prefixes of serial symmetric exchanges

This manuscript addresses [Gabow's two-block problem](../README.md#the-open-problem).
All matroids here are finite. We use the prescribed labelled occurrences
and restrict to the union of the two disjoint bases $`A,B`$. Call their
elements rows and columns, respectively.

**Theorem.** For every positive integer $`k`$ there is a threshold $`R(k)=O(72^k)`$
with the following property. In every pair $`A,B`$ as above, for every
$`D\subseteq A`$ of size at least $`R(k)`$, there are distinct $`a_1,\ldots,a_k`$
in $`D`$ and distinct $`b_1,\ldots,b_k`$ in $`B`$ such that for every
$`0\le j\le k`$, writing $`X_j=\{a_1,\ldots,a_j\}`$ and
$`Y_j=\{b_1,\ldots,b_j\}`$, both
```math
(A\setminus X_j)\cup Y_j,\qquad (B\setminus Y_j)\cup X_j
```
are bases. Such a sequence can be found deterministically in polynomial
time with an independence oracle.

In particular the minimum, over rank-$`r`$ instances, of the maximum
number of consecutive single exchanges without reusing any element is
$`\Omega(\log r)`$ as $`r\to\infty`$.
The full length $`r`$ remains open. Separate arguments guarantee
[four steps in every rank at least four](four.md) and show that an
[entire prescribed row set can fail](prescribed-four.md).
For comparison see [OS, p. 3 and Corollary 3.4(b)](../references.md#serial-prefixes).
The proof works in arbitrary finite matroids. It first bounds the
number of available partners of any column if no chain has length
$`k`$. It then compares four partial chains whose remaining rows have
the same exchange options in selected pairs of states.

## Framework

Put $`P=M`$ on $`A\cup B`$ and $`Q=M^*`$. For sets, write $`+`$ for disjoint
union and $`-`$ for removal, omitting braces for a single element.
A pair $`(X,Y)`$ with $`X\subseteq D`$, $`Y\subseteq B`$ is **feasible**
if $`A-X+Y`$ is a basis of both $`P`$ and $`Q`$. Duality gives exactly
the two required basis conditions. It is **reachable** if there is a
chain from $`(\varnothing,\varnothing)`$ to it through feasible pairs,
adding one row and one column at each step. Only rows in $`D`$ may move.

The **support** of a column outside a given basis consists of the basis
elements it can replace. These form its fundamental circuit with
the column removed. The column lies in the closure of its support,
and any element of the support is spanned by the column and the other
support elements. A loop has empty support. We will use the following
rank inequality. In the projections obtained by contracting $`A-R`$,
where $`R\subseteq A`$, every partition $`B=U+V`$ satisfies
```math
r_{P/(A-R)}(U)+r_{Q/(A-R)}(V)
= r_M((A-R)+U)+r_M(R+U)-r_M(A)-|U|+|R|
\ \ge\ |R|.
```
The equality follows from the dual rank formula and the inequality
from submodularity, since $`U`$ is independent and $`A+U`$ spans.

For $`k=1`$ set $`R(1)=1`$ and choose any $`a\in D`$. Its fundamental cocircuit at $`A`$
and fundamental circuit at $`B`$ meet in some element of $`B`$ in
addition to $`a`$. Indeed a circuit and cocircuit cannot meet in a
singleton since the complement of a cocircuit is a flat. This gives
the desired exchange. Now fix $`k\ge 2`$ and suppose for contradiction
that no chain has length $`k`$.

## Bounding the number of partners of one column

We first bound the number of rows simultaneously available to a fixed
unused column at any reachable state. The proof also handles a family
of states reached by different chains.

Set $`n_k=1`$ and define, for $`t=k-1,\ldots,1`$,
```math
n_t=7n_{t+1}+\binom{k+1}{t+1}.
```

**Lemma.** There are no $`X\subseteq D`$, $`Y\subseteq B`$,
$`S\subseteq D-X`$ with $`|X|=t-1`$, $`|Y|=t`$, $`|S|\ge n_t`$ such that
$`(X+s,Y)`$ is reachable for every $`s\in S`$.

**Proof.** Use descending induction, the case $`t=k`$ being our assumption.
Suppose such a family exists for $`t<k`$, and put $`m=n_{t+1}`$.
For $`b\in B-Y`$, form a graph $`G_b`$ on $`S`$ joining distinct $`i,j`$
when $`(X+i+j,Y+b)`$ is feasible. Each joined pair gives a reachable
state by one step from $`(X+i,Y)`$. Thus each $`G_b`$ has maximum degree
less than $`m`$, since $`m`$ neighbors of $`i`$ would violate the induction
hypothesis with $`X+i,Y+b`$.

**Two partitions.** For $`N=P,Q`$, project onto $`R=X+S`$ and restrict
to $`R+Y+b`$. If $`Y+b`$ is dependent in either projection, $`G_b`$ is
empty. Otherwise take the dual of each restriction, restrict to $`R`$
and contract $`X`$. This gives a loopless rank-two matroid on $`S`$.
Indeed the dual has rank $`t+1`$ and a basis contained in $`R`$, since
$`Y+b`$ extends to a basis of the projected restriction. Also each
$`X+i`$ is independent in the dual since its complement contains the
basis $`R-X-i+Y`$. A pair $`i,j`$ is a basis after the contraction
exactly when $`R-X-i-j+Y+b`$ is a basis in the corresponding projection.
Thus $`G_b`$ joins the pairs separated by **both** parallel-class partitions.

The union graph $`G=\bigcup_b G_b`$ has independence number at most
$`t+1`$. For any nonempty independent vertex set $`T`$, repeat the
construction projecting onto $`X+T`$. If $`Y+b`$ is independent in both
projections the two nontrivial partitions of $`T`$ separate some pair
in common. Otherwise every two points in different classes of the
first partition would be in one class of the second, making it trivial.
Such a common pair would be joined in $`G`$. Therefore each $`b`$ lies in
the closure of $`Y`$ in at least one projection. Assign the columns of
$`B`$ to the two projections accordingly, assigning $`Y`$ arbitrarily.
Both assigned ranks are at most $`t`$, so the rank inequality gives
$`|X|+|T|\le 2t`$.

**Shape of a nonempty graph.** Fix an edge $`i,j`$ of $`G_b`$. Write
$`C_v,D_v`$ for the two classes of a vertex $`v`$, in $`P`$ and $`Q`$
respectively. Every vertex outside the two neighborhoods of $`i,j`$
belongs to $`C_i\cap D_j`$ or $`C_j\cap D_i`$. Those two sets are
completely joined to one another. As $`|S|>4(m-1)`$, one of them is
empty and the other has size at least $`|S|-2(m-1)>m-1`$.
Write the latter as $`C\cap D'`$, and set
$`I_b=S-C`$, $`J_b=S-D'`$. They are disjoint, since a common exception
would be adjacent to all of $`C\cap D'`$. Both are nonempty. The graph
consists exactly of the pairs between $`I_b`$ and $`J_b`$, so each has
size less than $`m`$.

**Using the directed edges.** Include every arc from $`I_b`$ to $`J_b`$ for each nonempty $`G_b`$, keeping a
witness $`b`$ for each resulting arc. Opposite arcs are allowed. Here is how
to read supports from the partitions. For any $`T\subseteq S`$ with $`|T|\ge2`$,
project onto $`X+T`$ and contract $`Y`$. Each $`T-s`$ is a basis. If $`s\in T-I_b`$,
then the $`P`$-support of $`b`$ at $`T-s`$ is exactly $`I_b\cap T`$. In fact the
passage from $`S`$ to $`T`$ contracts $`S-T`$ in the projection, so replacing $`v`$
by $`b`$ works exactly when $`v,s`$ belong to different $`P`$-classes. Here $`s`$
lies in the large $`P`$-class. Likewise if $`s\in T-J_b`$, the $`Q`$-support at
$`T-s`$ is $`J_b\cap T`$.

Suppose there is a directed cycle of length two or three. Choose one of
minimum length $`\ell`$, with consecutive vertices $`s_1,\ldots,s_\ell`$, and
witnesses $`b_h`$ on $`s_h\to s_{h+1}`$ using cyclic indices. The witnesses are
distinct because consecutive edges cannot have a common witness. Each set
$`I_{b_h}\cup J_{b_h}`$ meets the cycle only at the endpoints of its
arc. Indeed a third vertex would give a two-cycle inside a chosen
three-cycle.

Begin at the reachable $`(X+s_1,Y)`$. For $`j=2,\ldots,\ell`$ successively add
$`s_j,b_{j-1}`$. For each prefix $`T=\{s_1,\ldots,s_j\}`$, the first $`j-1`$
witnesses are parallel to their tails in $`P`$ and their heads in $`Q`$ in the
projections just described, by their singleton supports. Thus they form
bases in both projections, representing $`T-s_j`$ and $`T-s_1`$ respectively, as
required for feasibility.

Now take any
```math
 s\in S'=S\setminus\bigcup_{h=1}^\ell(I_{b_h}\cup J_{b_h})
```
and append $`s,b_\ell`$. In the projections on the enlarged row set
$`T=\{s_1,\ldots,s_\ell,s\}`$, all $`\ell`$ witnesses again have singleton
supports, this time at $`T-s`$ in both projections. They represent the entire
cycle once in each, so the last step is feasible. If $`t+\ell\ge k`$ this
suffices. Otherwise we have produced a family of the forbidden form at depth
$`t+\ell`$, since
```math
 |S'|\ge |S|-6(m-1)\ge m\ge n_{t+\ell}.
```

It remains to consider a digraph with no two- or three-cycle. Put $`p=k-t+1`$.
The underlying graph contains a clique of size $`p`$, since its independence
number is at most $`t+1`$ and the elementary Ramsey bound for a $`p`$-clique or
$`(t+2)`$-element independent set is $`\binom{k+1}{t+1}`$. To see this
constructively, with targets $`p,q\ge2`$ and $`\binom{p+q-2}{p-1}`$ vertices,
select one vertex. Its neighbors suffice for targets $`p-1,q`$ or its
nonneighbors suffice for $`p,q-1`$, by Pascal's identity. Recurse on one
sufficient part, adding the selected vertex to the corresponding set when
needed. A target of one is immediate.

The clique is a tournament without a directed triangle, hence has a total
order $`s_1,\ldots,s_p`$ with every arc forward. For witnesses $`b_h`$ on
consecutive arcs, $`I_{b_h}`$ contains no later clique vertex than $`s_h`$, and
$`J_{b_h}`$ no earlier one than $`s_{h+1}`$. Otherwise a backward arc occurs. In
particular the witnesses are distinct. For any prefix $`T=\{s_1,\ldots,s_j\}`$
with $`j\ge2`$ and $`h<j`$ the $`P`$-support of $`b_h`$ at $`T-s_j`$ contains $`s_h`$
and is contained in $`\{s_1,\ldots,s_h\}`$. Thus the first $`j-1`$ witnesses
span $`T-s_j`$, by successively recovering $`s_h`$ from $`b_h`$ and earlier rows.
In $`Q`$ their supports at $`T-s_1`$ contain $`s_{h+1}`$ and are contained in
$`\{s_{h+1},\ldots,s_j\}`$, so the reverse induction gives the same conclusion
there. Hence starting at $`(X+s_1,Y)`$ and appending $`s_{h+1},b_h`$ gives a
feasible path of length $`t+p-1=k`$. $`\square`$

In particular at every reachable state each unused column has at most
$`\Delta=\max_{1\le t\le k}n_t`$ available partners among unused rows
of $`D`$. Otherwise extending the state with the one column and each
possible partner would give a family excluded by the lemma.

## Four reachable states

For $`k\ge2`$ take
```math
R(k)=12\cdot9^{k-1}\Delta+1.
```
Expanding the recursion gives
$`\Delta=n_1=(8^{k+1}-1-7(k+1))/49`$, so $`R(k)=O(72^k)`$.
Suppose $`|D|\ge R(k)`$.

Take disjoint $`X,W\subseteq D`$ and disjoint $`Y,Z\subseteq B`$
such that the following four bases correspond to reachable states.
```math
F_0=A,\qquad F_1=A-X+Y,\qquad F_2=A-W+Z,\qquad
F_3=A-(X+W)+(Y+Z).
```
Select $`S\subseteq D-(X+W)`$. Require
$`\operatorname{cl}_N(F_i-S)=\operatorname{cl}_N(F_j-S)`$
for the following choices.

| Matroid $`N`$ | Pairs $`(i,j)`$ |
|---|---|
| $`P`$ | $`(0,2)`$ and $`(1,3)`$ |
| $`Q`$ | $`(0,1)`$ and $`(2,3)`$ |

Put $`d=|X|+|W|`$ and consider the auxiliary matroids
```math
J=(P|(A+Y))^*,\qquad K=(Q|(A+Z))^*
```
of ranks $`|X|`$ and $`|W|`$. Start with empty exchanges and $`S=D`$.
We will maintain
```math
\Phi=\frac{9^d |S|}{3^{r_J(S)+r_K(S)}}\ \ge\ |D|.
```
Initially both auxiliary ranks are zero. Since $`d<k`$ by reachability
of the last state, the invariant implies $`|S|\ge|D|/9^d>12\Delta`$.

For a column $`b\in B-(Y+Z)`$ write $`p_i(b),q_i(b)`$ for the parts
of its supports on $`S`$ relative to $`F_i`$ in $`P,Q`$, respectively.
Adding $`S-a`$ to each of the equal spans shows equality of the
hyperplanes obtained by omitting $`a`$, for every $`a\in S`$. Consequently
```math
p_0=p_2,\quad p_1=p_3,\qquad q_0=q_1,\quad q_2=q_3.
```
Put $`U_b=p_0(b)\cup p_1(b)`$ and $`V_b=q_0(b)\cup q_2(b)`$.
Each of the four pairwise intersections contributing to $`U_b\cap V_b`$
is precisely the set of partners on $`S`$ at one of the four states.
By the lemma,
```math
|U_b\cap V_b|\le 4\Delta.
```

For any $`a\in S`$ there exists a $`b\in B-(Y+Z)`$ with
$`a\in p_1(b)\cap q_2(b)`$. Indeed, intersect the $`P`$-fundamental
cocircuit of $`a`$ at $`F_1`$ with the $`Q`$-fundamental cocircuit of $`a`$
at $`F_2`$. The latter is a $`P`$-circuit. They have a second common
element besides $`a`$, and it must be in $`B-(Y+Z)`$ since $`X,W`$ are
disjoint. This gives the required $`b`$. Fix one such pair $`a,b`$.

Since $`|U_b\cap V_b|\le4\Delta<|S|/3`$, at least one of $`U_b,V_b`$
has size less than $`2|S|/3`$. Interchanging $`P,Q`$ and states 1,2
if necessary, assume it is $`V_b`$. Put $`S'=S-V_b`$. This removes
at least $`a`$ while keeping more than $`|S|/3`$ rows. We now construct
a new configuration on $`S'`$ with $`\Phi`$ increased.

If $`a\in q_0(b)`$, append $`a\leftrightarrow b`$ to the paths reaching
states 1 and 3. This is possible at both states by the support
equalities. The result is again an allowed configuration with
$`d`$ increased by one.

* In $`P`$, the equal spans for states 0 and 2 are enlarged by the same
  rows $`S-S'`$. For states 1 and 3, add $`b`$ and the same rows
  $`(S-S')-a`$ to each old span.
* In $`Q`$, the old equalities hold with $`S'`$ in place of $`S`$ by
  adding $`S-S'`$. For each of states 1 and 3 the old and new bases
  with $`S'`$ omitted span the same flat. Indeed the old support of
  $`b`$ avoids $`S'`$ in both, so containment holds, and ranks agree.

The new $`J`$ contracts by $`b`$ to the old $`J`$, since deleting $`b`$
before dualizing recovers the old restriction. Its rank on $`S'`$ is
therefore at most $`r_J(S)+1`$. The matroid $`K`$ is unchanged. The
factor $`9`$ from increasing $`d`$ more than compensates for shrinking
$`S`$ and the possible increase by one in the exponent of $`3`$.

If $`a\notin q_0(b)`$, leave all four states unchanged. Shrinking the
row set preserves the equalities of spans by adding the same rows
on both sides. We claim $`r_K(S')<r_K(S)`$. The fundamental circuit
of $`b`$ in $`Q`$ at $`F_2`$ spans $`a`$ by its other elements since
$`a\in q_2(b)`$. Its fundamental circuit at $`F_0`$ spans $`b`$ without
$`a`$. Thus $`a`$ is spanned by the union of these circuits with $`a,b`$
removed. Adding back $`a`$ gives a set in $`A+Z`$ containing a
$`Q`$-circuit through $`a`$ meeting $`S`$ only inside $`V_b`$. This circuit
is a $`K`$-cocircuit, so $`S'`$ lies in a flat of $`K`$ missing $`a`$.
This proves the strict rank drop. Again $`\Phi`$ increases.

Either operation strictly shrinks $`S`$ while preserving its positive
lower bound. This contradiction proves the theorem.

## Finding the exchanges

The proof gives a deterministic algorithm. Keep a path for each of the
four states, starting with the empty paths. If any path reaches length
$`k`$, return its first $`k`$ steps. Otherwise test the partner bound for
all unused columns at those states, restricting rows to $`S`$. In the
absence of a violation, choose $`a,b`$ as above by testing supports,
and execute one of the two updates. The potential argument ensures
that this loop cannot run out of rows. It takes at most $`|D|`$ updates.

A violation gives the family in the lemma, with a stored path for
each row. Construct the graphs by testing replacement in $`P,Q`$.
A large degree supplies the next family and its paths. Otherwise,
recover each nonempty graph's two partitions by testing the two
individual matroids separately. Form all arcs and test
ordered pairs for a directed two-cycle. Only if none exists, test
ordered triples for a directed three-cycle. The chosen cycle, if
found, either yields a path of length at least $`k`$
or gives the next family of paths. If there is no such cycle, the
clique procedure in the proof makes just one recursive call at each
level and returns the desired clique. In every case return the first
$`k`$ steps of any stored path that reaches length $`k`$.

There are at most $`k`$ family expansions. All tests reduce to basis
queries on the union of the input bases or their complements, each
using an independence query in the given matroid. The prescribed
parallel occurrences are handled by rejecting a set containing two
copies of the same original element. The graphs and stored paths have
polynomial size, and all cycle searches take polynomial time in the rank. Since $`k\le r`$,
the thresholds and the binomial coefficients also have polynomial
bit length. This proves the algorithmic assertion.
