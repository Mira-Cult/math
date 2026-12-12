# A finite rank test for prescribed serial symmetric exchange

For a positive integer $`k`$, a matroid has the **$`k`$-serial exchange
property** if, for every two bases $`A,B`$ and every prescribed set
$`X\subseteq A`$ of size $`k`$, there is a serial symmetric exchange whose
first $`k`$ rows are exactly $`X`$ in some order. The partners are distinct
elements of $`B`$. Both resulting sets must be bases after every step up
to step $`k`$. There is no requirement on a continuation beyond step $`k`$.
This is [KZ, Conjecture 3.2](../references.md#prescribed-and-composite-exchanges)
at size $`k`$, with the whole basis allowed as in McGuinness's definition
below. Taking $`k`$ equal to the rank gives
[Gabow's two-block problem](../README.md#the-open-problem).

**Theorem.** Put
```math
 a(k)=2\left[\binom{2k}{k}-1\right].
```
If all finite matroids of ranks $`k`$ through $`a(k)`$ have the $`k`$-serial
exchange property, then every finite matroid of rank at least $`k`$ does.
For matroids representable over any one fixed field, it suffices to
check ranks $`k`$ through $`k^2`$ within that class.

Both bounds send any negative instance to a negative instance. In the
independence-oracle model we can also decide a given instance and find
a successful chain when one exists in time $`f(k)`$ times a polynomial in
the input size. Preserving both answers for a given instance costs at
most $`k`$ extra ranks in either bound.

This gives an explicit cutoff for
[McGuinness, Problem 2.4](../references.md#prescribed-and-composite-exchanges).
His Theorem 1.5 gives a reduction preserving both answers and the
representation field, with bound $`(k+2)q^{2k}`$ over $`\mathrm{GF}(q)`$.
The cutoff proof is independent of the [answer for each prescribed
size](prescribed-four.md#precisely-which-prescribed-sizes-are-guaranteed).
The full-rank question of Gabow remains open.

## Projection to two matroids

Use the prescribed labeled parallel copies for shared elements and
restrict to the disjoint union of $`A,B`$. An occurrence of a common
element can move only in exchange with its other copy, since otherwise
a basis would contain both. This also handles a prescription containing
common occurrences.

Write $`+`$ for disjoint union and set
```math
 P=M/(A-X),\qquad Q=M^*/(A-X).
```
Both have rank $`k`$ on $`X+B`$ with $`X`$ a basis. For $`U\subseteq X`$ and
$`V\subseteq B`$ of equal size, exchanging $`U,V`$ preserves both bases
exactly when $`X-U+V`$ is a basis of both $`P,Q`$. This applies to every
prefix separately.

No cocircuit of $`P`$ meets a cocircuit of $`Q`$ in a singleton. Indeed
cocircuits of a contraction are cocircuits of the original matroid.
Here they give a cocircuit and a circuit of $`M`$, and the complement of
a cocircuit is a flat. We call this condition on $`P,Q`$ orthogonality.

## Selecting columns

Consider $`d`$ rank-$`k`$ matroids on the same ground set, allowing
repetitions, and a set of candidate elements $`L`$. We can select a
bounded subset of $`L`$ meeting every nonempty set
```math
 L\setminus(F_1\cup\cdots\cup F_d)
```
where $`F_j`$ is a proper flat of matroid $`j`$.

Build a tree of independent sets $`R_1,\ldots,R_d`$ in the respective
matroids, all empty at the root. At each node select one element $`b`$ of
$`L`$ outside the union of the respective closures of the $`R_j`$, if
possible. If none exists, stop this branch. Otherwise, for each $`j`$
with $`|R_j|<k-1`$, create a child adding $`b`$ to $`R_j`$ only. Retain the
elements selected across all nodes.

To verify the rule, fix the flats with a nonempty target set and follow
a branch maintaining $`R_j\subseteq F_j`$ for each $`j`$. A selection is
always possible on that branch. If the selected $`b`$ misses the target,
it lies in some $`F_j`$. Since $`b`$ is outside the closure of $`R_j`$ and
$`F_j`$ has rank at most $`k-1`$, that child exists. The depth is at most
$`d(k-1)`$, so the target is hit. For $`d=2`$ the number of selections is
at most
```math
 \sum_{i=0}^{k-1}\sum_{j=0}^{k-1}\binom{i+j}{i}
 =\binom{2k}{k}-1.
```
Indeed a path to a node with sizes $`i,j`$ specifies a word with those
two letter counts. The sum follows from Pascal's identity.

Apply the rule for $`P,Q`$ twice, first to $`B`$ and then to the unselected
part of $`B`$. Let $`B'`$ be the union of the selections. For every
intersection of a $`P`$-cocircuit and a $`Q`$-cocircuit, at least two of
its elements from $`B`$ are retained, or all of them if fewer than two.
This uses the rule on the two complementary hyperplanes.

The restrictions $`P',Q'`$ to $`E=X+B'`$ remain orthogonal. Every
restricted cocircuit is the trace of an original cocircuit, because
closing a restricted hyperplane in the corresponding original matroid
gives a hyperplane, as $`X`$ is retained. No original intersection can
shrink to size one, since all its elements in $`X`$ stay and the two
selections preserve its elements in $`B`$ up to multiplicity two. The
same proof works if further columns are retained.

## Recovering a single matroid

Put $`C=(Q')^*`$, of rank $`m=|B'|`$. Every hyperplane of $`P'`$ is a flat
of $`C`$, because no circuit of $`C`$ meets its complement in exactly one
element. Thus every flat of $`P'`$ is a flat of $`C`$, by intersection.
Consequently for $`S\subseteq T\subseteq E`$,
```math
 r_C(T)-r_C(S)\ \ge\ r_{P'}(T)-r_{P'}(S).
```
Indeed an element increasing rank in $`P'`$ lies outside a $`C`$-flat
containing the previous set. Add the elements singly. In particular
$`m\ge k`$.

Adjoin a fresh set $`R`$ of size $`m-k`$. For $`S\subseteq E`$, $`D\subseteq R`$
define
```math
 r_N(S+D)=\min\{r_C(S)+|D|,\ r_{P'}(S)+m-k\}.
```
These are matroid ranks. The function is integer-valued, nonnegative,
nondecreasing and bounded by size. For submodularity only the case of
different minimizing terms on the two input sets needs checking. Take
the first term for the intersection and the second for the union, and
use
```math
 r_C(S)-r_C(S\cap T)
 \ \ge\ r_{P'}(S)-r_{P'}(S\cap T)
 \ \ge\ r_{P'}(S\cup T)-r_{P'}(T).
```
The contribution from the new elements in the intersection is at most
that from the first input set.

Since $`0\le r_C(S)-r_{P'}(S)\le m-k`$, we have $`N\setminus R=C`$,
$`N/R=P'`$ and $`N^*/R=Q'`$. In particular $`X+R`$ and $`B'`$ are disjoint
bases of $`N`$. A serial exchange of $`X`$ in this smaller instance gives
one in the original instance with exactly the same ordered labels.
This proves the first rank test. For fixed $`k`$ it is effective, since
one can enumerate finite rank functions on the unions of the two bases
in the bounded ranks.

## Preserving successful row orders

Use the selection rule once more on $`B`$, with $`k`$ copies each of $`P`$
and $`Q`$. These additional columns suffice to preserve every successful
ordering of $`X`$.

Indeed, in a successful chain let $`b`$ be a column used at step $`i`$
outside this additional selection. For each prefix from $`i`$ through
$`k`$ take the closure of its common basis minus $`b`$ in each of $`P,Q`$.
These are proper flats. Repeat entries to pad each list to $`k`$ flats.
The column $`b`$ avoids them all, so some selected column avoids them all
and replaces $`b`$ at every affected prefix. It differs from all other
columns in the chain since they occur in the final basis. Repetition
gives a chain entirely within the additional selection, without changing
the row order. The converse follows by restriction.

The selection tree for $`d=2k`$ has at most
$`\sum_{i=0}^{d(k-1)}d^i`$ nodes. Each node uses polynomially many rank
queries and ordinary operations in the input size. Dual and contraction
ranks are computable from the independence oracle by greedy rank
evaluation and the dual rank formula. Enumerating row orders and
ordered choices of distinct selected columns thus decides the instance
and constructs a chain when possible within the asserted running time.

To preserve just the answer, augment the first two selections with one
successful chain's columns when available. The reconstruction above
then gives rank at most $`a(k)+k`$. Preserving every successful row order
instead is possible by retaining the whole additional selection.

## Keeping a representation over the same field

Suppose $`M`$ is represented in basis coordinates by $`[I_n\mid H]`$,
where $`n=|A|`$, the rows of $`X`$ come first, and $`H`$ is invertible since
$`B`$ is a basis. Write $`U,V`$ for the first $`k`$ rows of $`H,H^{-T}`$,
respectively. Then $`P,Q`$ are represented by $`[I_k\mid U]`$ and
$`[I_k\mid V]`$ up to column signs, and $`UV^T=I_k`$. Let $`u_b,v_b`$
be their respective columns for $`b\in B`$.

Express
```math
 I_k=\sum_{b\in B'} \lambda_b u_b v_b^T
```
by taking a basis of the span of the given outer products and
omitting zero coefficients. Thus $`k\le m=|B'|\le k^2`$. Let $`U',V'`$
retain these columns, multiplying $`v_b`$ by $`\lambda_b`$. Since
$`U'(V')^T=I_k`$, complete $`U'`$ to an invertible $`m`$-by-$`m`$ matrix $`H'`$
by adding as rows the transposes of a basis of the nullspace of $`V'`$.
Then $`H'(V')^T`$ is the first $`k`$ columns of $`I_m`$, so $`V'`$ consists
of the first $`k`$ rows of $`(H')^{-T}`$. Thus $`[I_m\mid H']`$ realizes
exactly the two restrictions after the indicated contractions. Every
chain for this smaller instance lifts directly, proving the second
rank test. To retain a known successful chain, leave its $`k`$ summands
unchanged and compress only the remaining sum. This gives rank at most
$`k^2+k`$ while preserving the answer.
