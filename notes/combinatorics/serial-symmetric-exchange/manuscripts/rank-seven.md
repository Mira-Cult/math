# Serial symmetric exchange through rank seven

**Theorem.** Given bases $`A,B`$ of a finite matroid with $`|A-B|\le 7`$,
there is a [full exchange](../README.md#the-open-problem). This includes
all matroids of rank or corank at most seven.

Indeed $`|A-B|=|B-A|`$ is bounded by both the rank and the corank.
Contract common elements and insert swaps of their paired copies separately.
The [rank-six theorem](rank-six.md) leaves disjoint bases of size seven.
Restrict $`M`$ to $`A\sqcup B`$. We use the
[full cut property through rank six](rank-six-triple.md) in the following form.
Given two disjoint bases of rank six and a prescribed subset of at most
three elements of one of them, a full exchange can move that subset first,
in some order.

Write $`P_i,Q_i\subseteq B`$ for the [two supports](rank-six.md#constraints-on-the-array)
of a row $`i\in A`$ in $`M,M^*`$, respectively. The mates of $`i`$ are the members
of $`P_i\cap Q_i`$. Each row has a mate and $`|P_i\cap Q_j|\ne1`$ for $`i\ne j`$
by orthogonality. The whole argument is invariant under interchanging the
two matrices or transposing both. Indeed duality interchanges the matrices,
and interchanging the bases gives the transposes with the matrices interchanged.

## Moving a fundamental circuit first

Fix a row $`f`$ with $`C=Q_f`$ of size $`k\le4`$, and choose any mate $`c`$.
The fundamental circuit of $`f`$ in $`B+f`$ is $`C+f`$. In $`N=M/f\setminus c`$
use the bases $`A-f,B-c`$ and a full exchange moving $`C-c`$ first. Write
$`X`$ for its first $`k-1`$ rows, $`Z=A-X-f`$ and $`V=B-C`$.

Exchanging $`X+f`$ for $`C`$ simultaneously is feasible. Indeed
$`Z+(C-c)+f`$ and $`V+X+f`$ are bases in $`M`$ by the cut, and $`C`$ spans $`f`$,
so $`Z+C`$ is a basis too. If this simultaneous exchange can be reached
serially, the remaining steps in $`N`$ finish the problem. At all these
steps the first basis contains $`C-c`$ in $`N`$, and we can adjoin $`c`$ to
it in $`M`$ by the same spanning argument. The second basis lifts by
adjoining $`f`$.

On $`X+f+C`$ take the two rank-$`k`$ matroids
```math
 L=(M/Z)|(X+f+C),\qquad K=(M^*/Z)|(X+f+C).
```
Thus $`K^*=(M/V)|(X+f+C)`$. Both $`X+f`$ and $`C`$ are bases of $`L,K`$, and
the intermediate first sets after omitting $`Z`$ must be common bases.
The set $`C+f`$ is a circuit of $`L`$ and $`K^*`$, since it is spanned by
$`C`$ in each and every $`C-b+f`$ is a basis. For $`L`$ the last assertion
follows because the original circuit $`C+f`$ is contained in the basis
$`Z+C`$ augmented by $`f`$. For $`K^*`$ use $`V+C=B`$.

The cases $`k=1,2`$ are immediate by taking $`f`$ for $`c`$ first. Suppose
$`k=3`$, write $`C=\{c,d,e\}`$ and let the first step in $`N`$ exchange
$`x`$ for $`d`$. Put $`X=\{x,y\}`$. In $`L/y`$ the pair $`f,d`$ is a basis,
and in $`K/y`$ the pair $`c,d`$ is a basis, by this step of the cut.
If $`c,d`$ works in both, use $`f,c`$ and then $`x,d`$. Otherwise $`c,d`$ are
parallel in $`L/y`$ since $`c`$ is a mate. Then $`d`$ too is a mate, and
$`e`$ pairs with either of them in $`L/y`$ since $`C`$ spans. In $`K/y`$,
$`e`$ is a nonloop since $`e\in Q_f`$, so it pairs with one of $`c,d`$.
Exchange $`f`$ for that one and then $`x`$ for $`e`$. The third step in
either case is automatic.

Consequently in a counterexample every support in every row and column
has size at least four.

## Four columns

Let $`k=4`$. On $`X+C`$ form the four rank-three matroids
```math
 T=L/f,\qquad R=(L\setminus f)^*,\qquad
 S=K^*/f,\qquad D=K/f.
```
In each, $`X`$ is a basis and $`C`$ spans. In $`T,S`$ every triple of $`C`$
is a basis by the circuit property. The cocircuits of $`R`$ and $`T`$
cannot have a singleton intersection, since they are circuits of
$`L\setminus f`$ and cocircuits of $`L/f`$, respectively. The same holds
for $`D,S`$ using $`K^*`$. Also
```math
 P_f\cap C=\{b\in C:C-b\text{ is a basis in }R\}.
```
For rows in $`X`$ the supports restricted to $`C`$ are those at $`X`$ in
$`T,D`$. In particular these four matroids determine the entire subarray.

Two necessary tests use serial exchanges. For the first, the steps of
the cut give orders $`i,j,k`$ of $`X`$ and $`u,v,w`$ of $`C-c`$ such that
```math
 \{j,k,u\},\{k,u,v\}\text{ are bases of }T,
 \qquad
 \{i,v,w\},\{i,j,w\}\text{ are bases of }S.
```
Indeed adjoin $`f`$ to each of the evolving bases in $`N`$, keeping
$`Z`$ on the first side and $`V`$ on the second.

For the second, start at $`X`$ and replace rows by columns one by one,
maintaining a common basis. Do this separately for $`T,D`$ and for $`R,S`$.
Suppose we reach $`I`$ in $`T,D`$ and $`J`$ in $`R,S`$ with $`I,J`$ disjoint
and $`X\subseteq I\cup J`$. The four steps are then possible. Before $`f`$
moves, take the steps giving $`I`$, adjoining $`f`$ to each common basis.
Now $`I`$ and $`J`$ omit exactly one column of $`C`$. Exchange $`f`$ for this
column. The first current set in $`X+f+C`$ becomes the complement of $`J`$,
a common basis of $`L,K`$. Finish by reversing the steps giving $`J`$ on
the complementary side.

### The finite test

The [program](../code/rank_seven_lift.py) lists the rank-three matroids
on $`X+C`$ with $`X`$ a basis and $`C`$ spanning. Assign each element of
$`C`$ to the loops or to a parallel class, allowing new classes, then
choose the lines on at least three nonloop classes. No such line contains
all three classes of $`X`$, and two distinct lines share at most one
class. A triple is a basis exactly when it uses three distinct nonloop
classes on no selected line. This covers every possible matroid in the
test. The cocircuits are the nonempty sets of possible completions of
pairs to bases.

The list has 16,482 members and 245 representatives up to permutations
of $`X`$ and $`C`$ separately. There are 5,380 labeled members with every
triple in $`C`$ a basis. Take representatives only for $`R`$. Choose $`T,S`$
from this last list, imposing the cocircuit condition on $`R,T`$ and
requiring a cut as above for some $`c\in P_f\cap C`$. Discard choices
allowing $`R,S`$ to reach a triple of $`C`$, since $`I=X`$ would work.
This leaves 114 triples $`(R,T,S)`$. Adding $`D`$ subject to the other
cocircuit condition gives 5,661 quadruples. Of these 19 pass the
requirement that no $`I,J`$ as above exist.

In every surviving case there are exactly two mates for $`f`$. Therefore
**every support of size four, in a row or a column, has exactly two
mates**. Write `P`, `Q`, `*`, `.` for membership only in the first support,
only in the second, in both, in neither. The program groups the arrays
on $`f+X,C`$ up to permutations of $`X`$ and of $`C`$. Number the columns so
the two mates are first. Record which mate $`c`$ gives the cut, allowing
all relabelings yielding the displayed array.

| Row $`f`$ | Other three rows | Possible $`c`$ | Next test |
|---|---|---|---|
| `**QQ` | `*P..` `QPPQ` `PPQP` | 1 | Degrees |
| `**QQ` | `PPQ.` `PPPQ` `PQQP` | 2 | Second cut |
| `**QQ` | `PPQ.` `*P.P` `QQPP` | 1, 2 | Degrees |
| `**QQ` | `PPQ.` `**.P` `QQPP` | 1, 2 | Survives |
| `**QQ` | `*PQ.` `PPPQ` `QPQP` | 1 | Second cut |
| `**QQ` | `P.PQ` `QPPQ` `PPQP` | 1 | Second cut |
| `**QQ` | `PQPQ` `PPPQ` `PPQP` | 2 | Survives |

Here are the last two elementary tests in the program.

* If $`|Q_i\cap C|=1`$, then $`Q_i`$ includes all of $`V`$ and has size
  four. Hence $`|P_i\cap V|=2-|P_i\cap Q_i\cap C|`$. Check $`|P_i|\ge4`$
  and $`|P_i\cap Q_j|\ne1`$ against the other such rows $`j`$. This excludes
  the two cases marked **Degrees**.
* The other mate must also give a cut, possibly using a different
  three rows, on these same four columns. If a column on the displayed
  four rows has a singleton in either support, then that support contains
  all three rows of $`Z`$. Thus each row in the pattern for the other
  cut either coincides with a displayed row or contains every bit
  forced in this way, possibly with further entries. Trying the remaining patterns, including both orders of
  the mates and both orders of the nonmates, removes those marked
  **Second cut**.

### Eliminating the last two arrays

First suppose the last pattern occurs. Take $`b`$ to be its row
`PPPQ`, and $`j`$ its fourth column. Then $`Q_b=V+j`$ with both mates
in $`V`$. Let $`P^j,Q^j`$ denote the two column supports at $`j`$.
The first consists of the row `PPQP` and all of $`Z`$, so it has size
four. Its two mates lie in $`Z`$. Hence exactly two of the three rows
of $`Z`$ belong to $`Q^j`$.

Apply the two-pattern conclusion to row $`b`$ with the columns $`Q_b`$.
The old rows `PQPQ` and `PPQP` each have at least three second-support
entries on $`Q_b`$, so neither can be among the three other rows.
Among the remaining candidates, $`f`$ and $`Z`$, only $`f`$ omits $`j`$ in
its first support, and its second support on $`Q_b`$ is precisely $`j`$.
In each of the two patterns, a nonmate column has at least one
omission from the first support among the three other rows. The only
possibility with exactly one omission and that row having second
support precisely this column is the third column of the last pattern.
But then both other rows must omit $`j`$ from their second support.
Only one row of $`Z`$ can do so.

This leaves the pattern with rows `PPQ.`, `**.P`, `QQPP` after $`f`$.
Take $`b`$ to be the first of these and $`j`$ the third column. Again
$`Q_b=V+j`$ with both mates in $`V`$, and $`P^j`$ is the last row and $`Z`$.
The middle row $`a`$ has at least two second-support entries on $`V`$.
If it has just two, $`|Q_a|=4`$ and both mates are in $`C`$, so
$`P_a\cap V`$ is a singleton by $`|P_a|\ge4`$. This gives
$`|P_a\cap Q_b|=1`$, impossible. Therefore $`a`$ cannot be used in the
pattern at $`b`$, since it has at least three second-support entries
on $`Q_b`$. As before, only $`f`$ among the other candidates omits $`j`$
in its first support, with second support exactly $`j`$ on $`Q_b`$.
The remaining pattern has no such nonmate column.

## Supports of size at least five

Now assume every support has size at least five. Call a column triple
$`J`$ clean if its subarray on every row triple avoids the
[1,854 patterns](rank-six.md#the-local-test-on-three-rows) permitting
a feasible but nonserial exchange. A row anchors $`J`$ if at least two
cells there are mates and each cell occurs in some support.

It suffices to find a column triple $`J`$ with the following properties.

1. Either $`J`$ is clean or it has two anchors.
2. Every column triple disjoint from $`J`$ is clean.

Indeed the [change of row triple argument](four.md#changes-of-the-row-triple)
gives a serial exchange on $`J`$ admitting a fourth step. To apply that
argument locally, assume no serial exchange on $`J`$ has a fourth step.
The required initial support bound $`n-2=5`$ holds by hypothesis, and all
pivots changing a row are safe when $`J`$ is clean. In the two-anchor
case the argument applies verbatim. Each case contradicts that assumption.
After the fourth step the three remaining columns form a feasible triple
exchange with the three remaining rows from the initial state, by
complementation. It is serial by the second property, so reverse the
complements of its three steps to finish.

The [dense test](../code/rank_seven_dense.cpp) verifies existence of $`J`$
as follows. In each matrix the bipartite graph of missing entries has
maximum degree two. Enlarge it to a maximal such graph by adding edges.
In a maximal graph any row and column of degree less than two are
adjacent. The sums of degree deficits on both sides agree, so either
all degrees are two or there is exactly one deficient vertex on each
side and they form an isolated edge. The other components are cycles.
Thus, up to relabeling rows and columns, the first graph has one of
eight shapes, given by the row counts of the components:
```math
 7,\quad 5+2,\quad 4+3,\quad 3+2+2,\quad
 6+1,\quad 4+2+1,\quad 3+3+1,\quad 2+2+2+1.
```
For each first graph the program tries all 6,440,490 labeled choices
of the second graph, assigning two distinct neighbors per row with
column capacities two, except for the optional isolated edge.

A row anchoring in the reduced supports still anchors in the original
supports. For cleanliness the program rejects a three-by-three array
as possibly bad whenever **adding** some support entries could produce
one of the 1,854 patterns, including adding none. This is implemented
by closing the pattern list downwards. Thus every accepted witness
works for the original matrices. The test leaves zero pairs without
a witness in each of the eight shapes, completing the proof.
