# A categorical lower bound from complementary representations

Use the [distinguishability convention](categorical.md) and
write $`T(H)=H_{\mathbb F}(\overline H)`$ over a fixed field.
For a nonempty graph $`K`$, take a list of $`q\ge1`$ vertices
$`k_1,\ldots,k_q`$ allowing repetitions, and a $`q\times q`$
matrix $`C`$ with diagonal one and
```math
   C_{ab}=0\qquad(a\ne b,\ \{k_a,k_b\}\notin E(K)).
```
In particular copies of the same vertex have zero cross entries.
Define
```math
                  s(K)=\sup_{q,k,C}\frac{q}{\operatorname{rank}C}.
```
A clique gives $`s(K)\ge\omega(K)`$ by the all-ones matrix.
The supremum is finite, since all copies of any one vertex
give an identity block. Factoring a matrix through its rank
identifies this with the maximum ratio in the supremum sense
of total block size to ambient dimension in representations
on the complementary graph. The quantity is unchanged under
finite-degree field extensions. Indeed replace each entry
by its multiplication matrix, multiplying the list length
and the rank by the degree, and keep the repeated labels.
Consequently it is also unchanged under purely transcendental
extensions. All entries used are rational functions of finitely
many variables. Specialize them into the algebraic closure,
avoiding the poles and preserving a maximal nonzero minor.
The resulting finitely many entries lie in a finite-degree
extension of the original field.

**Theorem.** For any two nonempty graphs,
```math
                  T(H\times K)\ge\min\{T(H),s(K)\}.             \tag{1}
```
In particular $`s(K)\le T(K)`$ by taking $`H`$ to be a large
clique and using projection. The minimum law follows whenever
either $`s`$-value is at least the smaller $`T`$-value.
This includes every complete factor. The proof uses no transitivity
hypothesis. The minimum law for arbitrary pairs remains open.

## Compressing a block matrix

Suppose $`W=(W_{ab})`$ has $`q`$ by $`q`$ blocks of size $`d`$,
diagonal blocks $`I_d`$, and zeros as required above for $`C`$.
Take positive integers $`r,\ell`$ with $`\ell/r\ge s(K)`$.
Let $`X_a,Y_a`$ be independent matrices of respective sizes
$`\ell b\times rb`$ and $`rb\times\ell b`$, and write
```math
  D_X=\bigoplus_a(I_d\otimes X_a),\qquad
  D_Y=\bigoplus_a(I_d\otimes Y_a).                              \tag{2}
```
We claim the matrix
```math
                       D_Y(W\otimes I_{\ell b})D_X              \tag{3}
```
generically has corank bounded independently of $`b`$.
The constant may depend on $`W,\ell,r`$.

For any direct sums $`U=\bigoplus_a U_a,\ V=\bigoplus_a V_a`$
of subspaces of the $`d`$-dimensional block spaces, one has
```math
       \operatorname{rank}(W|_U\bmod V)
                          \ge (r/\ell)(\dim U-\dim V).           \tag{4}
```
Indeed the block $`a`$ on the diagonal of the restricted and
projected map has rank $`q_a=\dim(U_a\bmod V_a)`$. In each
block keep $`q_a`$ paired columns and rows, normalizing to the
identity there. This gives a matrix in the definition of
$`s(K)`$ with $`\sum_a q_a`$ copies, using $`q_a`$ copies of
$`k_a`$. Its rank is at least $`\sum_a q_a/s(K)`$ if the
sum is positive. This also gives (4) when the sum is zero.
The same argument works over every purely transcendental
extension as noted above.

We use a direct transcendence-degree argument. It plays a role
similar to the matrix blowups in noncommutative rank, see
[Ivanyos, Qiao and Subrahmanyam, arXiv:1512.03531v6](https://arxiv.org/pdf/1512.03531v6),
§1, p. 2 and Theorem 1.5 on p. 7.

Work over the rational function field of the $`M=2q\ell r b^2`$
entries in the independent matrices $`X_a,Y_a`$. If the
corank in (3) is $`h`$, take a generic kernel vector $`\theta`$
by giving a kernel basis $`h`$ new independent coefficients.
The joint transcendence degree of the matrices and $`\theta`$
is $`M+h`$, since the coefficients can be recovered.

For each $`a`$ let $`U_a`$ be the column span of the $`d\times rb`$
array of the $`a`$-th block of $`\theta`$, and let $`V_a`$ be
the column span of the $`d\times\ell b`$ array of the $`a`$-th
block of
```math
                         (W\otimes I_{\ell b})D_X\theta.
```
As above put $`U=\bigoplus U_a,\ V=\bigoplus V_a`$.
We count transcendence degrees in three steps.

* Bases of all $`U_a,V_a`$ cost at most $`2qd^2`$ parameters.
  Given them, $`\theta`$ costs at most $`rb\dim U`$.
* With these data fixed, as the $`X_a`$ vary, $`D_X\theta`$
  ranges over $`U\otimes\mathbb F^{\ell b}`$, using the field
  of the fixed data. Indeed each new column in slot $`a`$
  is an arbitrary combination of the columns defining $`U_a`$.
  Requiring the subsequent image under $`W\otimes I_{\ell b}`$
  to lie in $`V\otimes\mathbb F^{\ell b}`$ imposes
  $`\ell b\operatorname{rank}(W|_U\bmod V)`$ independent linear
  equations on the $`X_a`$. By (4) this saves at least
  $`rb(\dim U-\dim V)`$ parameters. Ranks can be computed
  in the joint purely transcendental field.
* Given also the $`X_a`$, the final product by $`D_Y`$ must
  vanish. This gives $`rb\dim V`$ independent linear equations
  on the $`Y_a`$, by the same column-span argument.

Thus $`M+h\le 2qd^2+M`$, proving the uniform rank estimate.

## The product representation

Fix $`C`$ as in the definition of $`s(K)`$ and write
$`C_{ab}=v_a u_b`$ with columns $`u_b`$ and rows $`v_a`$ in
ambient dimension $`c=\operatorname{rank} C`$.
Take a block representation $`U_{ia},P_{ia}`$ of $`H\times K`$
in dimension $`N`$, of block size $`d`$, writing the blocks
at $`(i,k_a)`$ with repetitions. Fix an auxiliary representation
of $`H`$ of block size $`r`$ in dimension $`\ell`$ with
$`\ell/r\ge s(K)`$. By repetition and padding we can later
take this ratio arbitrarily close to $`\max\{T(H),s(K)\}`$.

Repeat the auxiliary representation $`b`$ times, and use an
independently conjugated copy $`A_{ia},B_{ia}`$ for each $`a`$,
the same change of basis across all $`i`$ for each copy.
At $`i`$, concatenate the column maps and stack the row maps
```math
            U_{ia}\otimes u_a\otimes A_{ia},\qquad
            P_{ia}\otimes v_a\otimes B_{ia}
                         \quad(1\le a\le q).
```
All cross products at adjacent $`i,j`$ vanish. For equal slots
use the auxiliary representation. For distinct slots with
adjacent labels in $`K`$ use the product representation. In
every other case use the zero in $`C`$.

For a fixed $`i`$, the own pairing is (3) at
$`X_a=A_{ia},\ Y_a=B_{ia}`$, with blocks
$`W_{ab}=C_{ab}P_{ia}U_{ib}`$.
These satisfy the required diagonal and zero conditions.
The generic rank bound for (3) still holds under the constraints
$`Y_a X_a=I`$. Indeed first impose invertibility of all
$`Y_a X_a`$ as well as the rank bound, simultaneous open
conditions. Then normalize each $`Y_a`$ by left multiplication,
preserving rank. Every such paired choice can be realized by
conjugation at this fixed $`i`$, by extending the columns to
a basis with a basis of the row kernel.

Thus the rank bound at each vertex is a nonempty open condition
on the conjugating matrices. All hold simultaneously over a
finite-degree field extension, by multiplying the nonzero
minor numerators and the conjugating determinants and choosing
a nonvanishing evaluation in the algebraic closure. Keep and
normalize nonsingular minors of a common size at least
$`qdrb-2qd^2`$, and restrict scalars. We have proved,
letting $`b\to\infty`$,
```math
                   T(H)\le \frac{N c\ell}{q d r}.
```
Now take $`\ell/r\to\max\{T(H),s(K)\}`$ and
$`q/c\to s(K)`$, all fixed choices preceding the limit in $`b`$.
Rearranging and taking the infimum over $`N/d`$ gives (1).


## Strictness at a common clique size

The preceding result supplies the lower bound $`m`$ if both
graphs contain $`m`$-cliques and both values are greater than
$`m`$. We can go strictly above $`m`$ when such cliques meet
the supports of appropriate optimizing distributions.

Call a probability vector $`\pi`$ on $`H`$ optimal if
```math
                    T(H)\sum_i\pi_i e_i\le N                    \tag{5}
```
in every family of column and row spaces in ambient dimension
$`N`$ with zero pairings on edges of $`H`$, where $`e_i`$ is
the pairing rank at $`i`$. Such a vector exists. The closure
of the normalized vectors $`(e_i/N)_i`$ is convex by direct
sums and repetitions. It misses the open orthant of vectors
strictly above $`1/T(H)`$ at every vertex. Otherwise one
could keep a perfectly paired block of the minimum rank at
each vertex, contradicting the definition of $`T(H)`$.
Separate and normalize as in the [local argument](categorical.md#a-local-constant).
In particular (5) is weaker than (L) at $`T(H)`$, since it
does not charge for the two kernels. It is preserved under
finite-degree extensions by restriction of scalars.

**Theorem.** Let $`I,J`$ be cliques of the same size $`m\ge3`$
in $`H,K`$ respectively. Suppose $`T(H),T(K)>m`$.
Choose optimal vectors $`\pi,\sigma`$ and put
```math
       c_H=\pi(I)(T(H)-m),\qquad c_K=\sigma(J)(T(K)-m).
```
If both constants are positive, then
```math
          T(H\times K)\ \ge\
                 m+\frac{1}{17+1/c_H+1/c_K}.                    \tag{6}
```
In particular it suffices that deleting the indicated clique
strictly decreases the value in each factor. Indeed an optimal
vector vanishing on that clique would still give (5) on the
induced remainder, by taking zero spaces at deleted vertices.

One example uses $`H=\overline{C_7}`$, where
$`T(H)=7/2`$ by [Bukh and Cox](../references.md#ordered-matrices).
The uniform vector is optimal by symmetry. Each triangle gives
$`c_H=3/14`$. The other factor can be the
[64-vertex obstruction](frame-obstruction.md), whose local
constant is only three. Every matrix vertex there belongs
to a triangle by the construction. An optimal distribution
cannot be supported on the one remaining vertex, so some
triangle has positive mass. Thus the product has value
strictly greater than three over every field.

### Overlaps in a grid

Take a block representation of $`H\times K`$ with dimension
$`N=md+\eta`$ and block size $`d`$. Write $`X_{ia}`$ for
the product of its column map and normalized row map at
$`(i,a)`$, an idempotent of rank $`d`$. Adjacent product
vertices give idempotents annihilating one another in both
orders.

On the grid $`I\times J`$, each transversal gives mutually
annihilating idempotents with sum of rank $`md`$, so the
difference between that sum and the identity has rank
$`\eta\ge0`$. Swapping two positions shows that
```math
              (X_{ia}-X_{ja})-(X_{ib}-X_{jb})
```
has rank at most $`2\eta`$ for distinct rows $`i,j`$ and
distinct columns $`a,b`$. With a third row $`k`$,
```math
             X_{ia}X_{ib}=(X_{ia}-X_{ja})(X_{ib}-X_{kb}).
```
Interchanging $`a,b`$ changes each factor by rank at most
$`2\eta`$. Hence $`X_{ia}X_{ib}-X_{ib}X_{ia}`$ has rank
at most $`4\eta`$, and the same holds for two entries of
a column.

For any such pair of idempotents $`X,Y`$ let $`P=XY`$ and
$`E=P-YX`$. The common column space
$`\operatorname{im}X\cap\operatorname{im}Y`$ and the
intersection of their row spaces pair in rank at least
```math
                  \operatorname{rank}P-8\eta .                  \tag{7}
```
Indeed take columns $`Pz`$ for $`Ez=0`$ and rows $`uP`$
for $`uE=0`$, which are in the indicated intersections.
Since $`P^2z=XYYXz=XYXz=Pz`$ whenever $`Pz=YXz`$,
the pairing reduces to $`uPz`$. Restricting rows and columns
each costs at most $`4\eta`$ in rank.

For $`i\in I`$ let $`u_i`$ be the largest pairing rank of
these intersections over pairs of columns of row $`i`$.
Define $`v_a`$ analogously for $`a\in J`$. Choose a transversal
through $`(i,b),(j,a)`$ with $`a\ne b,\ i\ne j`$.
Multiplying its sum on the left by $`X_{ia}`$ shows that
$`X_{ia}X_{ib}+X_{ia}X_{ja}`$ differs from $`X_{ia}`$ by
rank at most $`\eta`$. Thus by (7)
```math
                      u_i+v_a\ge d-17\eta
                         \qquad(i\in I,\ a\in J).                \tag{8}
```

### Adding columns at the common intersections

Use all rows of $`H`$ and the $`m`$ columns in $`J`$. For each
$`i\in I`$ keep a perfectly paired part of size $`u_i`$ in
the intersections just chosen. These column and row spaces
have zero pairings with the corresponding spaces at **every**
color in any neighboring row of $`H`$. Indeed they are
contained in two different colors, one of which differs
from the color to be tested.

Take an auxiliary representation of $`H`$ of block size $`r`$
and ambient dimension $`\ell`$, where $`\ell/r\ge T(H)>m`$.
As in the proof of (1), conjugate a copy independently for
each of the $`m`$ colors. At each vertex $`i`$ concatenate
the columns and stack the rows of its $`m`$ product blocks
tensored with their respective auxiliary blocks. Here we use
the clique case of (1), with all entries of $`C`$ equal to one.
For each $`i\in I`$ also include the extra pair of size $`u_i`$
tensored with the entire auxiliary space and its dual.
Every edge pairing is still zero, including between the
new blocks.

For a fixed $`i`$, specialize the $`m`$ auxiliary pairs to
disjoint $`r`$-dimensional coordinate spaces, with their
coordinate rows. This gives pairing rank at least $`mdr`$,
plus $`u_i(\ell-mr)`$ at $`i\in I`$ by using the remaining
auxiliary coordinates. As before these separate rank lower
bounds hold simultaneously by the nonzero determinant
argument. Applying (5) in dimension $`N\ell`$ gives
```math
        N\ell\ge T(H)\left(mdr+(\ell-mr)\sum_{i\in I}\pi_i u_i\right).
```
Let $`\ell/r\to T(H)`$. We obtain
```math
                      \eta\ge c_H \min_{i\in I} u_i .
```
Likewise $`\eta\ge c_K\min_{a\in J} v_a`$. Insert the two
minimizers in (8) to get $`d\le(17+1/c_H+1/c_K)\eta`$.
Taking the infimum of $`N/d`$ proves (6).
