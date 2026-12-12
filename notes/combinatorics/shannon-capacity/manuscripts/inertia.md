# Exact asymptotic inertia and fitting rank under coordinate permutations

We determine the best exponential rates of two symmetric matrix
bounds. Both exceed the [Lovász bound](../references.md#schatten-bounds)
on the seven-cycle. The exact capacity remains open.

Fix an odd $`q=2k+1\ge5`$ and a positive integer $`n`$. Use matrices
on words in $`(\mathbb Z/q)^n`$ that commute with every permutation of
the $`n`$ coordinates and vanish at distinct nonadjacent pairs of
$`C_q^{\boxtimes n}`$. Consider the following two minima.

* For Hermitian matrices $`F`$ with zero diagonal, minimize the number
  of nonnegative eigenvalues, counting multiplicities. Taking $`-F`$
  gives the same minimum for nonpositive eigenvalues.
* For complex matrices $`M`$ with nonzero diagonal entries, minimize
  the rank. Hermiticity is unnecessary in this case.

Each minimum bounds $`\alpha(C_q^{\boxtimes n})`$ from above. For
$`F`$, the coordinate span of an independent set is totally isotropic,
so it meets the strictly negative spectral space trivially. For $`M`$
the corresponding principal submatrix is invertible and diagonal.

Write $`b_q=q/2^{(q-1)/q}`$. Each minimum lies between
```math
  \binom{n+q^2-1}{q^2-1}^{-1} b_q^{q\lfloor n/q\rfloor}
  \quad\text{and}\quad q b_q^n.                              \tag{1}
```
Thus for fixed $`q`$ the limiting $`n`$th root in both cases is
$`b_q>q/2`$. In particular it equals $`7/2^{6/7}`$ for the seven-cycle.
The lower bound in (1) uses coordinate permutation symmetry. There
is no assumption that averaging arbitrary certificates preserves rank
or inertia. For the [unrestricted inertia bound](weighted-inertia.md)
the limiting base is $`q/2`$.

## A witness on a block of length $`q`$

Identify words with standard basis elements of
$`(\mathbb C^q)^{\otimes n}`$. In a block of $`q`$ coordinates, words
using each symbol once are bijections $`x`$ from the positions to the
residues. Set
```math
 A_j=\{j,j+2,\ldots,j+2k-2\}\quad(j\in\mathbb Z/q).
```
These are independent sets of the cycle. The unique edge disjoint
from $`A_j`$ is $`\{j-2,j-1\}`$, so all $`A_j`$ are distinct.
For each $`k`$-element set $`B`$ of positions and each $`j`$, define
```math
 w_{B,j}(x)=\operatorname{sgn}(x)
   (\mathbf1_{x(B)=A_j}-\mathbf1_{x(B)=A_{j+2}}),
```
taking the value zero for words with a repeated symbol. Use any fixed
ordering of positions and residues to define the sign. This vector
changes sign under every transposition within $`B`$ or within its
$`(k+1)`$-element complement.

The nonzero positive semidefinite matrix
$`K=\sum_{B,j} w_{B,j}w_{B,j}^*`$ vanishes at all distinct adjacent
pairs of block words. To see this, consider distinct bijections $`x,y`$
whose values in each position are equal or consecutive. The permutation
$`g=y x^{-1}`$ sends each residue to itself or a neighbor. It is either
a rotation by $`\pm1`$ or a nonempty product of disjoint edge
transpositions, since a permutation cycle of length at least three
must traverse the full cycle graph.

As $`B`$ varies, $`x(B)`$ runs over all $`k`$-subsets exactly once.
Thus $`K_{x,y}`$, up to the common sign, is
```math
 2\#\{j:gA_j=A_j\}
   -\#\{j:gA_j=A_{j+2}\}
   -\#\{j:gA_{j+2}=A_j\}.                                   \tag{2}
```
Rotations by $`\pm1`$ make all counts zero, since $`q\ge5`$.
A matching of at least two edges cannot fix $`A_j`$. Each edge
meeting $`A_j`$ swaps a member with a nonmember, and only one edge
misses $`A_j`$. Nor can the matching send it to $`A_{j+2}`$.
These sets differ by replacing $`j`$ with $`j-1`$, requiring the
transposition of those two symbols. The sole edge disjoint from
$`A_j`$ shares $`j-1`$ with this transposition. The reverse direction
is identical by involutivity. For a single edge transposition there
is exactly one $`j`$ with the edge disjoint from $`A_j`$, and exactly
one $`j`$ with the edge equal to $`\{j,j-1\}`$. Thus each count is
one and (2) again vanishes.

Set $`m=\lfloor n/q\rfloor`$. Use $`K^{\otimes m}`$ on disjoint
blocks and the identity on the remaining coordinates to form $`L`$.
It vanishes at every distinct adjacent pair in the strong power.
Expand it as a sum of outer products of vectors $`w`$ built from the
above vectors and standard basis elements in the remaining positions.

For an inertia certificate, $`\operatorname{Tr}(F L)=0`$. Some nonzero
$`w`$ must have nonzero projection onto the nonnegative spectral space
of $`F`$, since otherwise all $`w^* F w`$ would be strictly negative.
For a fitting matrix, first divide each row by its diagonal entry,
which preserves both rank and coordinate permutation symmetry. Now
$`\operatorname{Tr}(M L)=\operatorname{Tr} L>0`$, so some
$`M w\ne0`$. In each case the space of interest, either the
nonnegative spectral space of $`F`$ or the range of $`M`$, is invariant
under coordinate permutations. It contains a unit vector $`v`$
alternating on two disjoint groups of $`k`$ and $`k+1`$ positions in
each block. Indeed the spectral projection in the first case and
$`M`$ in the second commute with every coordinate permutation, so the
nonzero image of $`w`$ retains its sign changes.

## Dimension forced by alternating vectors

Let $`P`$ project orthogonally onto that invariant space and let
$`r=\operatorname{rank} P`$. For every positive semidefinite trace-one
matrix $`\sigma`$ of size $`q`$, with eigenvalues
$`s_1\ge\cdots\ge s_q`$,
```math
 \langle v,\sigma^{\otimes n}v\rangle
 \le \left(s_1^2\cdots s_k^2 s_{k+1}\right)^m
 \le (2^{q-1}/q^q)^m.                                      \tag{3}
```
In the product eigenbasis any term using an eigenvector twice in
one alternating group has zero coefficient. Multiplying the largest
$`k`$ and the largest $`k+1`$ eigenvalues in each block therefore gives
the first bound. The second follows by the arithmetic–geometric mean
inequality on two copies each of $`s_1/2,\ldots,s_k/2`$, and one
of $`s_{k+1}`$.

We give the elementary permutation symmetry estimate
```math
 \frac{P}{r}\le\binom{n+q^2-1}{q^2-1}
               \mathbb E\,\sigma^{\otimes n}                  \tag{4}
```
for a suitable distribution of trace-one positive matrices. The vector
with entries $`P_{xy}/\sqrt r`$, regrouped into $`n`$ pairs of
positions, is a unit vector in the symmetric subspace of
$`(\mathbb C^{d})^{\otimes n}`$ with $`d=q^2`$, since $`P`$ commutes
with every coordinate permutation. Its outer product is at most the
orthogonal projection onto this subspace, which equals
$`\binom{n+d-1}{d-1}\mathbb E(zz^*)^{\otimes n}`$ for a uniform unit
vector $`z`$ in $`\mathbb C^d`$. To verify the identity, in the
orthonormal basis of normalized symmetrized words of counts
$`a_1+\cdots+a_d=n`$, phase symmetry makes the expectation diagonal.
The diagonal entries are
```math
 \frac{n!}{\prod a_i!}\mathbb E\prod_i |z_i|^{2a_i}
 =\frac{n!\,(d-1)!}{(n+d-1)!}.
```
This moment follows by normalizing a vector of independent standard
complex Gaussians. Its squared moduli are independent exponentials
with moments $`a_i!`$, and the squared radius, independent of
direction, has $`n`$th moment $`(n+d-1)!/(d-1)!`$ by the multinomial
expansion. Taking the partial trace over the second factor of every
pair gives (4), with $`\sigma`$ the corresponding partial trace of
$`zz^*`$, since $`PP^*=P`$.

Evaluating (4) on $`v`$ and using (3) proves the lower bound in (1).

## A matching construction

Assign each word to a least frequent symbol $`s`$, breaking ties by
the order of the symbols. For each $`s`$, partition the alphabet into
```math
 \{s\},\quad \{s+1,s+2\},\quad \ldots,\quad \{s+2k-1,s+2k\}.
```
Group the assigned words by the sequence of their alphabet classes.
Each nonempty group is a clique of the strong power. The singleton
class occurs at most $`n/q`$ times in the sequence. Under the product
distribution with probabilities $`(1,2,\ldots,2)/q`$, each such
sequence therefore has probability at least
$`(2^{(q-1)/q}/q)^n`$. There are at most $`b_q^n`$ groups for this
$`s`$.

Take $`M`$ to be one within each group and zero elsewhere, and
$`F=M-I`$. Coordinate permutations preserve this equivalence relation,
so both matrices commute with them. Each group contributes one unit
of rank to $`M`$ and one nonnegative eigenvalue to $`F`$, including
groups of size one. Summing over the $`q`$ choices of $`s`$ proves
the upper bound in (1).
