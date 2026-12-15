# Prescribed first sets from complementary projections

Let $`M`$ be a finite matroid on two disjoint bases $`A,B`$ indexed
by $`I=L+R`$. Put $`C=B_L+A_R`$, let $`c_i`$ denote the label of index
$`i`$ in $`C`$, and write $`d_i`$ for its mate in the opposite set $`Z`$.
Use the involution $`\sigma`$ interchanging the two labels of each
index. Assume the following.

1. $`C`$ is a basis. At $`C`$, the fundamental support of $`d_i`$
   among the $`C`$ labels of its own class is exactly $`c_i`$,
   for each index $`i`$ of either class $`L,R`$.
2. Write $`M_L=(M/C_R)|(C_L+Z_R)`$ and
   $`M_R=(M/C_L)|(C_R+Z_L)`$. Require that every basis of
   $`\sigma(M_R^*)`$ is a basis of $`M_L`$.

**Theorem.** Every prescribed set of rows can be exchanged first,
in a suitable order, as part of a [full serial symmetric exchange](../README.md#the-open-problem).
For a prescribed set of columns the analogous conclusion holds
with the inclusion in hypothesis 2 reversed. With the indexing
and partition given, polynomially many independence queries
suffice. In particular this holds under hypothesis 1 when
$`\sigma M=M^*`$.

## Proof

Consider two matroids $`N,\widehat N`$ each satisfying hypothesis 1,
with the following inclusions of sets of bases.
```math
 \mathcal B(N_L)\supseteq\mathcal B(\widehat N_L),\qquad
 \mathcal B(N_R)\subseteq\mathcal B(\widehat N_R).
```
We seek orders that put the prescribed rows first and make every
intermediate first set a basis in both $`N`$ and $`\sigma\widehat N`$.
For the theorem take $`N=M`$, $`\widehat N=\sigma M^*`$. At $`C`$ the
fundamental supports in $`\widehat N`$ are obtained by transposing
the incidences in $`M`$, by duality. Also $`\widehat N_L=\sigma(M_R^*)`$,
and likewise with $`L,R`$ reversed. The second inclusion now follows
from the first by dualizing. Thus our hypotheses give just
the required conditions. They hold as well under the last
assumption in the theorem, when $`N=\widehat N`$. For the column assertion
interchange $`A,B`$ and $`L,R`$, keeping $`C`$ fixed. Hypothesis 2
after this interchange is precisely its reverse before the
interchange, by duality.

The sets $`A,B`$ are automatically bases in either test. Indeed
any subset of the exchanges $`c_i\mapsto d_i`$ within one class
can be made from $`C`$ in any order, since each fundamental circuit
avoids the other departing labels.

For $`i,j`$ in opposite classes draw $`i\to j`$ when $`c_i`$ is in
the support of $`d_j`$ at $`C`$ in both matroids. By the inclusions,
for $`i\in L`$ one need test only $`\widehat N`$, and for $`i\in R`$
only $`N`$. For any such
arc we can use $`a_i,b_j`$ first and $`a_j,b_i`$ last. To see this
take in each of $`N,\widehat N`$ the minor
```math
 N'=(N/\{c_j,d_j\})\backslash\{c_i,d_i\}
```
and analogously $`\widehat N'`$. At $`C`$ first replace $`c_i`$
with $`d_j`$. Both labels at $`j`$ are now present, so contracting
them gives the basis $`C'=C-\{c_i,c_j\}`$ in the minor.

It satisfies the same support condition. Indeed the circuit
of $`d_k`$, for $`k\ne i`$ in the class of $`i`$, missed $`c_i`$,
so did not change at the replacement. For $`k\ne j`$ in the
class of $`j`$, the support of $`d_j`$ missed $`c_k`$. Thus the
hyperplane spanned by the basis omitting $`c_k`$ did not change,
so no support entry at $`c_k`$ changed. Contraction of basis
labels and deletion of nonbasis labels simply restrict the
support tests.

For $`i\in L,j\in R`$ the new projections are
```math
 N'_{L-i}=(N_L/d_j)\backslash c_i,\qquad
 N'_{R-j}=(N_R/c_j)\backslash d_i.
```
The first follows directly by contracting all of $`C_R`$.
For the second, over $`(C_L-c_i)+c_j`$ one may contract $`d_j`$
in place of $`c_i`$, since extending by either gives the same
span by the old circuit of $`d_j`$. The formulas with classes
reversed hold for $`i\in R,j\in L`$. They also hold in
$`\widehat N`$, so the inclusions persist.
Indeed we contract a common independent element, and deletion
leaves the same rank in both matroids since the projected bases
on the surviving indices are still available.

Both pairs contracted and deleted are $`\sigma`$-invariant.
Thus every common basis of $`N',\sigma\widehat N'`$ lifts to
one in the original tests by adjoining both labels at $`j`$.
In particular the two smaller endpoint bases lift to $`A-a_i+b_j`$
and $`B-b_i+a_j`$, proving the reduction.

Without a prescription, use any arc and induct, or when there
is none simply swap each index with itself. Indeed $`d_i`$ is
parallel to $`c_i`$ for all $`i\in L`$ in $`N`$, and for all $`i\in R`$
in $`\widehat N`$. In each matroid the within-class replacements
for the other class can be made in any subset as before.

Now take a nonempty proper prescription $`S\subset I`$.
Whenever $`i\to j`$ has $`i\in S,j\notin S`$, use the reduction
and recurse with prescription $`S-i`$.

Otherwise put $`T=I-S`$. Form two smaller problems on $`S`$ and on
$`T`$, in each matroid contracting the omitted $`c_i`$ and deleting
the omitted $`d_i`$. These preserve hypothesis 1 by restricting
fundamental circuits. The $`L`$-projections are obtained by
contracting the omitted $`c_i`$ with $`i\in L`$ and deleting the
omitted $`d_j`$ with $`j\in R`$, and likewise for $`R`$. Thus the
inclusions again hold. Take unprescribed solutions to the two
smaller problems, first $`S`$ and then $`T`$.

Here is why they lift. In $`N`$ no $`d_j`$ indexed by $`T`$ has support
meeting $`C_{R\cap S}`$. For $`j\in L`$ this is the no-arc assumption,
and for $`j\in R`$ it is hypothesis 1. Hence $`A_T`$ spans the same
flat as $`C_T`$, since its exchanges within $`L\cap T`$ use only
circuits in $`C_T+Z_T`$. This lifts the first problem in $`N`$,
with $`A_T`$ fixed. To lift the second, all labels indexed by $`T`$
lie in the flat spanned by $`C-C_{R\cap S}`$. Either $`C_{R\cap S}`$
or $`Z_{R\cap S}`$ completes any basis of that flat to a basis,
by the within-class exchanges. Thus in a basis containing $`C_S`$
and otherwise using labels of $`T`$, one may replace $`C_S`$ by
$`B_S`$. This proves the lift with $`B_S`$ fixed. The same argument
in $`\widehat N`$ interchanges $`L,R`$ and $`A,B`$, giving exactly the
two required lifts in $`\sigma\widehat N`$. This completes the
proof. Each reduction or split decreases the number of indices,
with disjoint index sets at a split. All basis and support tests
on the minors take polynomially many independence queries.

## Matrix examples

Over any field take a matrix $`D`$ with rows indexed by $`L`$ and
columns by $`R`$. Present the two bases by $`[I\mid H]`$ where
```math
 H=\begin{pmatrix}I&D\\ D^T&D^TD-I\end{pmatrix}.
```
The matrix $`H`$ is symmetric, so interchanging the two copies of
each index takes the matroid to its dual, represented by
$`[-H^T\mid I]`$. Subtracting $`D^T`$ times the top rows from
the bottom rows gives standard coordinate vectors at $`C`$,
and the other labels have coordinates
```math
 \begin{pmatrix}I&D\\ -D^T&-I\end{pmatrix}
```
in that basis. Thus the support hypothesis holds. Arbitrary
represented matroids occur as minors of these examples, since
contracting the original identity columns indexed by $`R`$ and
retaining the identity columns indexed by $`L`$ and the last
$`|R|`$ columns leaves $`[I\mid D]`$.

A further example uses arbitrary rectangular $`D,E`$ of
complementary shapes, with the matrix of the second basis equal to
$`P`$ below. The projected matroids in hypothesis 2 are represented
by $`[I\mid D]`$ and $`[I\mid E^T]`$ after identifying indices.
Indeed, at $`C`$ the other coordinates have the same block form as
above with $`E`$ in place of $`D^T`$. Thus it suffices that each
nonsingular minor in $`E^T`$ is nonsingular in $`D`$, for example
if all square minors in $`D`$ are nonzero.

The proof before imposing duality also gives a paired-minor result.
For arbitrary rectangular $`D,E`$ of complementary shapes set
```math
 P=\begin{pmatrix}I&D\\ E&ED-I\end{pmatrix},
 \qquad Q=P^{-1}=\begin{pmatrix}I-DE&D\\ E&-I\end{pmatrix}.
```
Any prescribed row set can go first in orders making all leading
square minors of $`P,Q`$ simultaneously nonsingular. Indeed for $`N`$
represented by $`[I\mid P]`$ the same subtraction now uses $`E`$,
so hypothesis 1 holds and taking $`\widehat N=N`$ gives both
projection inclusions. The second test $`\sigma N`$ is represented by
$`[I\mid Q]`$. This statement on leading minors does not require
$`\sigma N`$ to be the dual of $`N`$.

## Every first exchange can block both a row and a column

In every even rank at least six there is a pair as in the theorem
for which **every** first exchange leaves some unused row and some
unused column with no available second exchange. Thus a choice of
first pair made before learning which unused label is required next
cannot always succeed. This holds over every field.

Let $`m\ge3`$.
Use a cycle of length $`2m`$ with alternating vertex classes
$`L=\{l_i\}`$ and $`R=\{r_i\}`$ indexed by $`\mathbb Z/m`$. Vertex $`r_i`$
is adjacent to $`l_i,l_{i+1}`$. Let $`D`$ be its $`L`$-by-$`R`$ adjacency
matrix. Index both bases by the cycle vertices, presenting the pair
as $`[I\mid H]`$ where
```math
 H=\begin{pmatrix}I&D\\ D^T&D^TD-I\end{pmatrix},
 \qquad
 K=\begin{pmatrix}I-DD^T&D\\ D^T&-I\end{pmatrix}.
```
These symmetric matrices satisfy $`HK=I`$ by multiplication.
Row set $`S`$ and column set $`T`$ of equal size can be exchanged
simultaneously if and only if $`H[S,T]`$ and $`K[S,T]`$ are nonsingular,
by testing the two bases in their original coordinates.

Possible first pairs are precisely a vertex with itself or with
one of its two neighbors. For an edge $`ij`$ with $`i\in L,j\in R`$,
write $`i'`$ for the other neighbor of $`i`$, and $`j'`$ for the other
neighbor of $`j`$. The two rows $`i,j`$ can be exchanged only with
columns $`i',j'`$. Indeed, restricted to these rows the columns in
the two tests are
```math
\begin{array}{c|rrrr}
 & i& j& i'& j'\\\hline
 H_i&1&1&1&0\\
 H_j&1&1&1&1\\
 K_i&-1&1&1&-1\\
 K_j&1&-1&0&1
\end{array}
```
and every other column is zero in one test. This uses $`m\ge3`$
so the cycle has no four-cycle. Only $`i',j'`$ give independent
columns in both tests, in every characteristic.

Thus after a first pair at neighboring vertices, the row indexed
by the column's vertex cannot go next. After a pair at the same
vertex, neither neighboring row can go next. The matrices are
symmetric, so the analogous assertions hold for columns.
