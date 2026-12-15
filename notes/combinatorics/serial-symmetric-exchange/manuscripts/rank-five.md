# A short proof for rank five

**Theorem.** Every pair of bases of a rank-five matroid has the
[full two-block orderings](../README.md#the-open-problem).

The conclusion already follows from the computer-assisted
[SI-ordering result, Proposition 4.3 and the following paragraph](../references.md#prescribed-and-composite-exchanges).
Here it follows from the [prescribed triple theorem](prescribed-three.md)
by counting pairs of rows. The argument uses no enumeration.

Use the disjoint occurrence restriction $`M`$ on bases $`A,B`$. Call their
elements rows and columns, respectively. A simultaneous exchange of
equal-sized sets $`I,J`$ of rows and columns is feasible if $`A-I+J`$ is
a basis of both $`M`$ and $`M^*`$. Feasibility is preserved by replacing
$`I,J`$ by their two complements. For a column $`b`$ write $`P_b,Q_b`$ for
the supports of $`b`$ on $`A`$ in $`M,M^*`$ respectively. In particular the
symmetric mates of $`b`$ are $`P_b\cap Q_b`$, a nonempty set. Put
```math
 S_b=P_b-Q_b,\qquad T_b=Q_b-P_b.
```
In a projection to any two rows $`i,j`$ by contracting the other three
in each matroid, the supports are just restricted to $`\{i,j\}`$. Indeed
they test replacement of single basis elements.

Suppose there is no full path. For every pair $`i,j`$ of rows take a
serial exchange of the other three, leaving two columns $`b,c`$ unused.
By complementation, exchanging $`\{i,j\}`$ with $`\{b,c\}`$ is feasible.
But no symmetric mate of either of these columns is among $`i,j`$.
Otherwise we can take that exchange as the final step. More explicitly,
the complement of this one-step state is feasible and lies one step
above the three-step state already reached.

Now $`b,c`$ form a basis in both rank-two projections. Each column has
disjoint nonempty supports there, so each projects onto one row in
the first matroid and the opposite row in the second. Independence
makes the two choices opposite between the columns as well.
Consequently every **ordered** pair of distinct rows lies in some
$`S_b\times T_b`$. But
```math
 20\le\sum_{b\in B}|S_b||T_b|\le 5\cdot4=20
```
since $`|S_b|+|T_b|\le4`$. All ordered pairs occur exactly once,
$`|S_b|=|T_b|=2`$ and every column has exactly one symmetric mate.
Every row has at least one mate, so the mates form a matching. Index
the columns by their mates.

For $`i\ne j`$ put $`\sigma_{ij}=1`$ if row $`i`$ belongs to $`S_j`$, and
$`\sigma_{ij}=-1`$ if it belongs to $`T_j`$. Each row has two plus signs,
since each plus sign covers two of the four ordered pairs starting
at that row. For any two rows $`i,j`$, among the three columns indexed
outside $`\{i,j\}`$ one has signs $`(1,-1)`$, one $`(-1,1)`$ and the last
has equal signs. Thus the two row sums on those three columns agree.
Since their total row sums also agree, $`\sigma_{ij}=\sigma_{ji}`$.

The plus signs give a simple 2-regular graph on five vertices, necessarily
a cycle. Label the vertices cyclically $`0,1,2,3,4`$. For consecutive
rows $`i,i+1`$ the columns $`i,i-1`$ form a feasible pair. In the two-row
projection of $`M`$ their respective supports are $`\{i,i+1\},\{i\}`$.
In the projection of $`M^*`$ they are $`\{i\},\{i+1\}`$. These supports
force bases in both projections, and we can begin by exchanging row
$`i`$ with its mate.

Apply this construction for $`i=0`$ and $`i=2`$. The two resulting
two-step paths use disjoint rows and disjoint columns. Follow the first
path, exchange the one row and one column used in neither path, and
then follow the complement of the second path in reverse. This gives
the full five exchanges, a contradiction.
