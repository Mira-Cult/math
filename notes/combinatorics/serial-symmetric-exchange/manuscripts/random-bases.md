# Full serial exchange for random vector-space bases

This manuscript addresses [Gabow's two-block problem](../README.md#the-open-problem)
in a random model.

**Theorem.** Fix a prime power $`q`$ and a positive integer $`h`$. Let
$`A_1,\ldots,A_h`$ be independent uniform matrices in $`\mathrm{GL}_n(q)`$.
With probability tending to one as $`n\to\infty`$, **one common column order**
makes every leading and every trailing square minor nonzero in all $`h`$
matrices, keeping each row order fixed. A deterministic polynomial-time
algorithm finds such an order with probability tending to one.

For $`h=1`$, fix the first ordered basis of $`\mathbb F_q^n`$, then draw a
uniform ordered second basis. The matrix $`A`$ of its coordinates in the
first basis is uniform in $`\mathrm{GL}_n(q)`$. For equal-sized row and column
sets $`I,J`$, the exchanged bases in $`[\mathrm{Id}\mid A]`$ are both bases
exactly when $`A[I,J]`$ and $`A[I^c,J^c]`$ are invertible, by expanding along
the retained identity columns. Thus the theorem gives all prefixes of the chosen order
simultaneously, retaining labelled occurrences even when vectors
coincide. It also applies to two independent uniform ordered bases by
conditioning on the first. The result allows a prescribed first order.
It does not claim that a single draw works for every first order.

McGuinness [MR, Theorem 1.5, p. 3](../references.md#random-bases) states a random
subset result for $`q>2`$ and $`k\le\ln n`$ in the vector-space model. Our
result covers the full length and includes $`q=2`$. Problem 4.1 in the same
preprint asks about bases sampled within arbitrary binary matroids for
fixed $`k`$. The law of their matrix of coordinates can be far from uniform.
The theorem above leaves that generality open.

## A variance estimate for random ordered bases

We first work with any fixed number $`s`$ of independent uniform ordered
bases of $`\mathbb F_q^m`$, written as rows of matrices. Write $`X_i`$ for the
tuple of their $`i`$th rows, allowing in addition an independent uniform
label from a finite set, chosen independently for each $`i`$. For a real
function $`f`$ of this array put
```math
D_i=\mathbb E\operatorname{Var}(f\mid X_j,\ j\ne i),\quad
N_d=\frac{q^d-1}{q-1},\quad \rho_d=\frac{1}{N_d-1}\quad(d\ge2).
```
We claim
```math
\operatorname{Var}(f)\le C_m\sum_{i=1}^m D_i,
\qquad C_m=\prod_{d=2}^m(1-\rho_d)^{-1}.
```
These constants are bounded by a finite $`C`$ depending only on $`q`$,
since $`\rho_2\le1/2`$ and $`\sum_{d\ge2}\rho_d<\infty`$.

Two distinct rows of a single ordered basis have uniformly distributed
distinct lines among the $`N_m`$ one-dimensional subspaces. Given these
lines the nonzero representatives are independently uniform. Thus
conditional expectation from one row to another kills functions of mean
zero on each line. On centered functions of the line it multiplies by
$`-\rho_m`$, by sampling without replacement. For row tuples including the
extra label, the operator is the tensor product of $`s`$ copies with the
projection to constants in the label coordinate. Its norm on centered
functions is at most $`\rho_m`$, since every nonconstant tensor of
eigenfunctions has at least one centered factor.

Set $`g_i=\mathbb E[f-\mathbb Ef\mid X_i]`$. The bound
$`|\mathbb E g_i g_j|\le\rho_m\|g_i\|_2\|g_j\|_2`$ for $`i\ne j`$ gives, with
$`S=\sum_i\|g_i\|_2^2`$,
```math
\left\|\sum_i g_i\right\|_2^2\le (1+(m-1)\rho_m)S,
\qquad
S=\mathbb E\left[(f-\mathbb Ef)\sum_i g_i\right]
\le\sqrt{\operatorname{Var}(f)}\left\|\sum_i g_i\right\|_2.
```
Hence $`S\le (1+(m-1)\rho_m)\operatorname{Var}(f)`$.

Given $`X_i`$, project each basis modulo its fixed row. The remaining rows
form $`s`$ independent uniform ordered bases in dimension $`m-1`$, with extra
independent labels specifying the scalar lifts. Indeed each projected
basis has exactly $`q^{m-1}`$ equiprobable lifts in its space. This description
is bijective on each remaining row tuple once sections of the quotient
maps are fixed. Applying induction to the conditional law (with the
enlarged labels), averaging over $`i`$, and using total variance gives
```math
\operatorname{Var}(f)
\le C_{m-1}\frac{m-1}{m}\sum_j D_j
  +\frac{1+(m-1)\rho_m}{m}\operatorname{Var}(f).
```
This proves the estimate, starting from equality for $`m=1`$.

## Simultaneous leading minors of independent matrices

Let $`p_m`$ be the probability that $`s`$ independent uniform members of
$`\mathrm{GL}_m(q)`$ admit a common column order making all their leading
minors invertible. The row orders stay fixed. We prove that $`p_m\to1`$.

Take matrices of size $`n=m+1`$. Choose the first column nonzero in every
first row, if possible. The probability $`\delta_n`$ that there is no such
common pivot satisfies
```math
\delta_n\le
\frac{(1-(1-1/q)^s)^n}{(1-q^{-n})^s},
```
by conditioning independent uniform rows to be nonzero. Given the first
rows and a common pivot selected using them alone, the Schur complements
are independent uniform members of $`\mathrm{GL}_m(q)`$. Indeed with fixed
first row and nonzero pivot, the column below the pivot and an arbitrary
invertible Schur complement determine a completion bijectively.
The determinant identity for a Schur complement shows that any solution
for the residual matrices extends to one for the original matrices by
prepending the pivot column. Thus this first choice gives success
probability at least $`(1-\delta_n)p_m`$.

On the event that the first two columns both work as pivots, try the
second as well. This event has probability at least $`a=(1-1/q)^{2s}`$.
For one matrix written as
```math
\begin{pmatrix} x&y&z\\ u&v&W\end{pmatrix},
```
the two Schur complements, with remaining columns kept in their natural
order, are
```math
M=[v-u y/x,\ W-u z/x],\qquad MT,
```
where $`T`$ is the identity except for its first row $`(-x/y,-z/y)`$.
Conditional on both pivots working, $`T`$ is uniform on the subgroup of
invertible matrices equal to the identity off their first row and is
independent of $`M`$. Indeed $`x,y`$ are independent uniform nonzero scalars
and $`z`$ is an independent uniform row, while the distribution of $`M`$
does not depend on any of them. The $`s`$ matrices give independent copies
of this coupling.

Regard the success indicator $`f`$ of the residual problem as a function
of the inverses of the residual matrices. Passing from $`M^{-1}`$ to
$`T^{-1}M^{-1}`$ resamples precisely the first row given all the other rows.
The first row is replaced by a uniform linear combination of all rows
with nonzero first coefficient, hence a uniform vector outside the span
of the others. The conditional probability of failure for the first
choice followed by success for the second, given that both pivots work,
is therefore $`D_1`$. In fact, given the unchanged row tuples, the two
success indicators are independent Bernoulli variables with the same
conditional mean. The indicator is invariant under simultaneous column
permutations of the residual matrices, hence under simultaneous row
permutations of their inverses. Thus $`D_i=D_1`$ for all $`i`$. By the
variance estimate, $`D_1\ge p_m(1-p_m)/(mC)`$. We obtain
```math
p_{m+1}\ge (1-\delta_{m+1})p_m+
          \frac{a\,p_m(1-p_m)}{mC}.
```
Since $`p_1=1`$, $`\delta_n<1`$ for each $`n`$, and $`\sum_n\delta_n<\infty`$,
we have $`\inf_m p_m\ge\prod_{n\ge2}(1-\delta_n)>0`$. Also
$`p_m+\sum_{n=2}^m\delta_n`$ is nondecreasing and bounded, so $`p_m`$
converges. Summing the recurrence proves
$`\sum_m p_m(1-p_m)/m<\infty`$. A limit strictly between zero and one
would contradict harmonic divergence, so $`p_m\to1`$.

For a deterministic polynomial-time algorithm, greedily use the first
common pivot until the residual size is $`t=\lceil\log_2 m\rceil`$ for
$`m\ge2`$. The probability of getting stuck before then is at most
$`\sum_{j>t}\delta_j=o(1)`$. Conditional on survival the residual matrices
are independent uniform invertible matrices. At size $`t`$, use a subset
table starting with the empty column set. Mark a nonempty subset $`J`$ if
some one-column deletion is marked and each matrix has invertible minor
on the first $`|J|`$ rows and columns $`J`$. The whole set is marked exactly
when a solution exists, and recording predecessors recovers an order.
The table uses at most $`2m`$ subsets and succeeds with probability $`p_t`$
on the conditional residual law. This proves success with probability
tending to one, with no search over an exponential number of orders.

## A common cut for the leading and trailing conditions

Write $`c_d=\prod_{i=1}^d(1-q^{-i})`$ and $`c=\lim c_d>0`$.
A square matrix of size $`d`$ with independent uniform entries is invertible
with probability $`c_d`$, by exposing its columns in order. We first draw
$`A_1,\ldots,A_h`$ with independent uniform entries, then condition on their
invertibility, an event of probability $`c_n^h\ge c^h`$.

Put $`k=\lfloor n/2\rfloor`$, $`l=n-k`$. For a $`k`$-subset $`J`$ of columns
put these columns first and split the rows after $`k`$, writing each matrix as
```math
A=\begin{pmatrix}P&R\\ S&Q\end{pmatrix}.
```
Test $`\lfloor\sqrt n/3\rfloor+1`$ sets $`J`$ consisting of $`k`$ consecutive
columns, starting at $`1+j\lceil\sqrt n\rceil`$ for
$`0\le j\le\lfloor\sqrt n/3\rfloor`$. For large $`n`$ these all fit.
Call a set admissible if $`P,Q`$ are both invertible in every matrix.
The fraction of admissible sets tends in probability to $`c^{2h}`$.
Indeed the expected fraction is $`(c_k c_l)^h`$. For distinct tested sets
$`J,J'`$ set $`b=|J\setminus J'|\ge\lceil\sqrt n\rceil`$. The two $`P`$ blocks
of a single matrix share $`k-b`$ columns. The probability these common
columns are independent is $`c_k/c_b`$. Conditional on this, the two private
$`b`$-column completions are independent, each succeeding with probability
$`c_b`$. Thus the joint probability for the two $`P`$ blocks is $`c_k c_b`$.
For the $`Q`$ blocks it is $`c_l c_b`$, independently since their rows are
disjoint from the $`P`$ rows. Hence joint admissibility has probability
$`(c_k c_l c_b^2)^h\to c^{4h}`$ uniformly for distinct sets. The diagonal
terms contribute $`o(1)`$ to the second moment of the fraction, proving
concentration.

## Passing to the inverse transpose

For one fixed tested set, condition on admissibility in the independent
entries model. In each matrix $`P,Q`$ are independent uniform invertible
matrices, independent of $`R,S`$. The law of $`Z=RQ^{-1}S`$ does not depend
on $`P,Q`$ and is invariant under left and right multiplication by arbitrary
invertible $`k`$ by $`k`$ matrices. Its rank deficiency is tight uniformly in
$`n`$. Each rectangular block has rank at least $`k-d`$ with probability at
least $`1-O_q(q^{-d})`$ for $`0\le d\le k`$, by considering the first $`k-d`$
columns of a $`k`$ by $`k`$ submatrix and using $`c_k/c_d`$. On these events
the product rank inequality gives
$`\operatorname{rank} Z\ge 2(k-d)-l\ge k-2d-1`$. Likewise
$`SP^{-1}R`$ of size $`l`$ has the same invariance in its size and rank
at least $`k-2d\ge l-2d-1`$ on the same events.

Consequently the law of $`(P,Z)`$ transfers events of probability $`o(1)`$
under $`(P,W)`$, where $`W`$ is an independent uniform square matrix of
size $`k`$ with independent entries. Indeed for any fixed deficiency $`d`$,
the latter matrix has probability at least $`c q^{-d^2}`$ of that deficiency,
by taking its first $`k-d`$ columns independent and the remainder in
their span. Given any rank of positive probability, both matrix laws
are uniform on the corresponding rank stratum by the left and right
invariance. Thus the probability ratio is bounded on any fixed number
of top-rank strata, and the remaining mass can be made arbitrarily small
by tightness. The same reasoning works for the product of $`h`$ such
laws, using the finite tuple of deficiencies, and for the $`l`$ by $`l`$
counterpart.

When $`A`$ is invertible, $`B=A^{-T}`$ has upper left block $`(P-Z)^{-T}`$.
Replacing $`Z`$ in each matrix by an independent $`W`$ as above gives
$`P-W`$ uniform with independent entries, independent of $`P`$. On conditioning
all $`P-W`$ to be invertible, the $`2h`$ matrices consisting of each $`P`$ and
each $`(P-W)^{-T}`$ are independent uniform invertible matrices. By the
leading-minor algorithm, the chance that all $`P-W`$ are invertible but the
algorithm fails is $`o(1)`$. Transfer gives the same conclusion with $`Z`$.
Repeat for $`Q`$ and $`(Q-SP^{-1}R)^{-T}`$, the lower right block of $`B`$,
reading the rows of all these blocks in reverse order.

After conditioning on the original $`h`$ matrices being invertible, the
expected fraction of tested sets that are admissible but fail either
algorithm tends to zero, since conditioning costs at most $`1/c^h`$.
The earlier concentration statement transfers under the same conditioning.
Hence with probability tending to one at least one tested set works for
both algorithms. Put its columns in the first algorithm's order and
append the other columns in the reverse of the second algorithm's order.
Simultaneous leading minors of $`A,B`$ on the first block and simultaneous
trailing minors on the second certify every cut, since $`A[I,J]`$ is
invertible exactly when $`B[I^c,J^c]`$ is invertible. Indeed after
putting the selected rows and columns first, an invertible first
block makes the opposite inverse block the inverse of its Schur
complement. Applying this also to $`B`$ gives the converse. The same
column permutation applies to $`A`$ and $`B`$ since permutation matrices
are orthogonal. Trying all tested
sets costs polynomial time for fixed $`h,q`$, as claimed.
