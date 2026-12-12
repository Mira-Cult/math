# Multiple symmetric exchange with required and forbidden labels

Let $`A,B`$ be disjoint bases of a finite matroid $`M`$ on their union,
of rank $`n`$. Write
```math
 P_i=\{b\in B:A-i+b\text{ is a basis}\},\qquad
 Q_i=\{b\in B:B-b+i\text{ is a basis}\}.
```
Thus $`Q_i`$ spans $`i`$ in $`M`$ and $`P_i`$ spans $`i`$ in $`M^*`$.

**Theorem.** Prescribe a set $`V\subseteq B`$ to move, and write
$`C=B-V`$. Choose disjoint $`D,F\subseteq A`$ of required and forbidden
labels, respectively. On $`D+F`$ draw an arc $`j\to i`$, allowing loops,
if
```math
 Q_j\cap P_i\cap T_i\ne\varnothing,\qquad
 T_i=\begin{cases}C&i\in D,\\ V&i\in F.\end{cases}
```
If the graph is acyclic, there exists $`D\subseteq Z\subseteq A-F`$
such that $`A-Z+V,B-V+Z`$ are both bases. Such a $`Z`$ is computable
in polynomial time by independence queries. One can also interchange
$`P,Q`$ throughout.

In particular, a single label $`f`$ can be avoided in a simultaneous
exchange of $`V`$ whenever none of its symmetric mates lies in $`V`$.
The acyclicity condition for forbidden labels alone passes to every
subset of $`V`$, giving an exchange avoiding them for each such subset.
This does not itself yield nested choices. For comparison see
[OS, Theorem 1.6](../references.md#serial-prefixes). The
[ordered support criterion](almost-three.md) uses a related
digraph for the problem of full serial exchange.

## Exact cut criterion

For every partition $`I+J=A-(D+F)`$ put $`N=(M/I)\setminus J`$.
The necessary and sufficient condition is
```math
 \lambda_N(C+D)\ge |D|+|F|,\qquad
 \lambda_N(C+D)=r_N(C+D)+r_N(V+F)-r_N(B+D+F).
```

Indeed take the two matroids $`M/C,M^*/C`$ on the remaining ground
set and consider common bases in $`A-F`$ containing $`D`$.
Writing $`p,q`$ for their ranks on subsets of $`A`$, matroid intersection
gives the condition
```math
 p(I+D)+q(J+D)\ge |V|+|D|
```
for every indicated partition. To see why the criterion handles $`D`$,
taking $`I`$ or $`J`$ empty first shows that $`D`$ is independent in both.
Contract $`D`$ in both, then apply the common independence criterion
on $`A-(D+F)`$ with target $`|V|-|D|`$. The dual rank formula gives
```math
 p(I+D)+q(J+D)=|V|+\lambda_N(C+D)-|F|,
```
as claimed.

## Acyclic certificate

Fix $`I,J`$. In $`N`$ the same sets $`Q_i`$ still span their corresponding
labels, and in $`N^*=(M^*/J)\setminus I`$ the same holds for $`P_i`$.
Grow two sets $`X\subseteq C+D`$, $`Y\subseteq V+F`$, starting empty.
The quantity
```math
 r_N(X)+r_N(Y)-r_N(X+Y)
```
cannot decrease when adding labels to either set, by submodularity.

Process $`i\in D+F`$ in reverse topological order. First include every
label of $`Q_i`$ on the appropriate side. Now include $`i`$ on its side.
This last insertion increases the displayed quantity by one. In fact
$`i`$ is spanned by $`X+Y`$, while the labels already on its own side
miss $`P_i`$, by the order and absence of loops. Since $`P_i`$ spans $`i`$
in the dual, there is a cocircuit of $`N`$ containing $`i`$ and otherwise
contained in $`P_i`$. Its complementary hyperplane proves that $`i`$ is
independent of the current labels on its own side.

Completing the two sets yields the cut criterion. Dualizing gives
the version with $`P,Q`$ interchanged.

## Common independence criterion and construction

For completeness, let $`L_1,L_2`$ be two matroids on $`E`$ of ranks
$`r_1,r_2`$ on subsets. A common independent set of size $`s`$ exists
if and only if $`r_1(U)+r_2(E-U)\ge s`$ for all $`U\subseteq E`$.
Necessity follows by partitioning the set. For sufficiency maintain
a common independent set $`H`$, initially empty. For $`i\in H`$,
$`x\notin H`$ put $`i\to x`$ if $`H-i+x`$ is independent in $`L_1`$ and
$`x\to i`$ if it is independent in $`L_2`$. Seek a shortest path from
an outside label addable to $`H`$ in $`L_1`$ to one addable in $`L_2`$.

If there is no path, let $`R`$ be the reachable set from all starting
labels. Each label outside $`R\cup H`$ is spanned by $`H-R`$ in $`L_1`$ by
its fundamental circuit. Likewise each label in $`R-H`$ is spanned by
$`H\cap R`$ in $`L_2`$. Hence $`U=E-R`$ certifies that $`|H|`$ is maximal.
For a shortest path $`x_0,i_1,x_1,\ldots,i_t,x_t`$ replace all $`i_j`$
by all $`x_j`$. In $`L_1`$, for $`j\ge1`$ the fundamental circuit of $`x_j`$
at $`H`$ includes $`i_j`$ but none of $`i_1,\ldots,i_{j-1}`$, by shortestness.
These circuits are available unchanged when making the replacements
$`i_j\mapsto x_j`$ in increasing order. Each replacement preserves the
span and independence. Finally add $`x_0`$. In $`L_2`$ the reversed path
gives the same argument. Each successful augmentation gains one label
and all tests can be performed in polynomial time.
