# Conditional letter laws and the Lovász face at the seven-cycle endpoint

We continue the [information argument](type-information.md).
If a code approaches the upper exponent on a
[seven-cycle contact type](type-endpoint.md#contact-types),
the law of a typical letter is asymptotically fixed even
after revealing the tight-edge labels on a large set of other
positions. More generally every fixed block has to lie close
to a particular face of the theta body after rescaling its
probabilities. We determine the exact affine hull of this face
at every block length. Starting at length two, one can vary
every direction compatible with the one-letter conditions.
Thus uniqueness for one letter does not extend to the joint
law, even for the indicators of the two endpoints.

## Conditional restrictions on codes

Use the split alphabet, labels, positive probability vector
$`\lambda`$, endpoint frequency $`\beta`$ and random codewords
$`X`$ in [(1) of the information argument](type-information.md#statements).
Write $`\ell_i=L(X_i)`$ and $`w_a=\lambda_{L(a)}`$.
Let $`\mathcal K`$ be the [theta body](schrijver.md#application-to-the-weighted-programs)
and let $`D`$ be the split graph. Among $`y\in\mathcal K(D^k)`$
with $`w^{\otimes k}\cdot y=1`$, take those maximizing the
expected number of letters in $`\{0,2\}`$ under the distribution
$`w^{\otimes k}y`$, with entrywise multiplication and strong powers.
Call the set of **distributions** so obtained $`\mathcal P_k`$.

For $`k=1`$ this is the singleton $`\{\pi\}`$,
```math
       \pi_a=w_a x^*_{\bar a},\qquad
       x^*=(1,8,1,6,3,3,6)/9,
```
where $`\bar a`$ forgets the twin label. Indeed the four
label cliques have to be tight, since each clique sum is
at most one and their weighted average is one.
The cross edges $`0\,1_V`$ and $`2\,1_U`$ imply the two twins
have equal coordinates and $`y_0=y_2`$. Restrict to either copy
of the unsplit graph and apply the
[one-letter calculation](type-endpoint.md#equivalent-first-derivative).
Conversely duplicating the vector at letter one in a theta
representation gives feasibility for both twins.

For every $`k`$, each member of $`\mathcal P_k`$ has independent
labels of law $`\lambda`$, and its distribution on any one
coordinate conditional on all the *other* labels is $`\pi`$.
Indeed every rectangle of label cliques has sum one in $`y`$
by the same averaging argument. Summing a theta-body vector
over such a rectangle off one coordinate gives a one-letter
theta-body vector. To see this, project the unit handle onto
each vertex direction and sum the projections over the rectangle
for each remaining letter. The terms in the sum are orthogonal.
The sum has inner product with the handle equal to its squared
norm. Normalize it or, for a zero sum, use a fresh orthogonal
direction. For two adjacent letters the sums are orthogonal
by the strong-product edge condition.
Thus every conditional endpoint probability is at most
$`\beta=(w_0+w_2)/9`$, and the product law realizes all the
maxima simultaneously. Positivity of $`\lambda`$ and uniqueness
in one coordinate give the assertion.

**Theorem.** Assume the two limits in (1) of the information
argument. For every fixed $`k`$, take any collection of disjoint
ordered blocks $`B`$ of $`k`$ coordinates, let $`J`$ be their
union and reveal all the labels on $`J^c`$. Then
```math
  \frac1n\sum_B \mathbb E\,
       \operatorname{dist}_1\big(
          \mathcal L(X_B\mid \ell_{J^c}),\mathcal P_k\big)
                    \longrightarrow0 .                            \tag{A}
```
This is uniform over the choices of the collection, which may
vary with $`n`$ but is fixed before drawing the word. In
particular for **every** set $`J`$,
```math
                 \frac1n\sum_{i\in J} I(X_i;\ell_{J^c})
                          \longrightarrow0 .                      \tag{B}
```
In (B) the normalization is by the whole length, so the
conclusion is informative when a positive fraction of letters
remain unrevealed. In that case one may additionally reveal
the current label and still get
$`\sum_{i\in J}I(X_i;\ell_{J^c}\mid\ell_i)=o(n)`$, by the chain
rule.

### Proof

For a law $`q`$ on $`k`$-letter blocks put
```math
    R(q)=H(q)+\max_{y\in\mathcal K(D^k)}\sum_a q_a\log y_a,
       \qquad
    E(q)=-\sum_a q_a\log w^{\otimes k}_a-R(q).
```
Use natural logarithms and omit zero entries of $`q`$.
The nonnegative, lower semicontinuous function $`E`$
vanishes exactly when $`q=w^{\otimes k}y`$ for a feasible
$`y`$ of weighted sum one. This is the entropy inequality
since every label rectangle is a clique. On its zero set the
expected endpoint count is at most $`k\beta`$, with equality
precisely on $`\mathcal P_k`$.

For a code law on a product of blocks, its joint entropy is
at most the sum of $`R(q_B)`$ over the block marginals.
Indeed take maximizing $`y`$'s in the formula for $`R`$.
For each block the vertex weights $`q_a/y_a`$ on the support,
zero elsewhere, have weighted theta one by the tangent condition
in the [type argument](schrijver.md#uniform-comparison-on-empirical-types).
Their product weight sums to at most one on the code by the
[weighted product bound](schrijver.md#application-to-the-weighted-programs).
The entropy inequality gives the assertion.

Given any fixed outside labels of positive probability the words
inside $`J`$ form a code, since any outside letters matching the
labels are confusable. Its entropy equals the entropy of its
labels by independence of the code. Thus for the conditional
block laws $`q_B`$,
```math
   \sum_B\mathbb E E(q_B)\le
       \mathbb E D_{\rm KL}\big(\mathcal L(\ell_J\mid\ell_{J^c})
                                \Vert\lambda^{\otimes |J|}\big)
                  \le o(n).
```
The last inequality is the chain rule for relative entropy.
Include also the positions off $`J`$, each as an unconditional
singleton. Their sum of deficits is $`o(n)`$ too, by applying
the unconditional entropy bound to all $`n`$ singletons.

Choose a uniform position and use the random block law
containing it, with those unconditional singletons outside.
Any subsequential weak limit on these compact simplices
is supported on the corresponding zero sets, by lower
semicontinuity. Its expected endpoint count divided by block
size averages to $`\beta`$ by hypothesis, and each such ratio
is at most $`\beta`$ on the zero sets. Hence the limit is
supported on $`\mathcal P_k`$ and $`\mathcal P_1`$, respectively.
This proves (A) by continuity of distance. At $`k=1`$
we obtain (B) by continuity of entropy, since both the
conditional and unconditional laws are close on average to
the same $`\pi`$.

For unsplit codes with the independent random lift in the
[information argument](type-information.md#statements), we can
use the corresponding unsplit optimal face in (A). Indeed
conditional on the outside labels the random lift inside is
still independent for each occurrence of $`1`$. Thus after
dividing by the split weights, restricting to one twin in
every coordinate gives exactly the unsplit probabilities divided
by the products of the incident weights $`d_i`$. Along any
convergent subsequence of such conditional laws whose split
limit lies in $`\mathcal P_k`$, this restriction therefore
gives an unsplit theta point of weighted sum one and expected
endpoint count $`k\beta`$. We next describe all affine constraints
on that unsplit face.

## The two-letter face

In this part let $`D`$ denote a matrix defined below. We work on
the original seven-cycle, without splitting a letter.
Use [the seven-cycle face](type-tests.md#the-angle-constraint) and
[the contact weights](type-endpoint.md#contact-types). Put
```math
 x^*=(1,8,1,6,3,3,6)/9,\qquad
 V=\{(a,-a,a,b,-b,-g,g):a,b,g\in\mathbb R\}.
```
Let $`d_i`$ be the sum of the probabilities on incident edges
of $`01,12,34,56`$, using positive probabilities. On the face
$`Y\in\mathcal K(C_7^{\boxtimes 2})`$ with
$`\langle d\otimes d,Y\rangle=1`$, consider the maximizers of
the expected number of letters in $`\{0,2\}`$ under the law
$`\Pr(i,j)=d_i d_j Y_{ij}`$.

**Proposition.** All maximizers lie in
```math
                       x^*\otimes x^*+V\otimes V,                \tag{1}
```
and they contain a relative neighborhood of $`x^*\otimes x^*`$
in this nine-dimensional affine space.

Indeed equality on the face forces each two-edge rectangle
to have sum one. Summing a theta-body vector over one fixed
clique in one coordinate gives a theta-body vector on the
other coordinate. Use the sums of the mutually orthogonal
projected handle vectors, normalizing the nonzero sums
and using fresh orthogonal directions for zero sums. Every
such one-coordinate sum for a tight edge in the other
coordinate therefore lies on the one-letter face. The
endpoint maximum there is $`(d_0+d_2)/9`$, attained only
at $`x^*`$ by the [one-letter calculation](type-endpoint.md#equivalent-first-derivative), including
boundary points by mixing with $`x^*`$. Thus each coordinate
expectation is at most this number, and $`x^*\otimes x^*`$
gives equality. Every maximizing $`Y`$ has sum $`x^*`$ over
each tight edge in either coordinate by positivity of the
probabilities. This is precisely (1), since $`V`$ is the
orthogonal complement of the four edge indicators.
Conversely membership in (1) implies the required sums.
It remains to prove local theta feasibility.

### A Gram matrix with a small kernel

Identify the two endpoints $`0,2`$ as one letter, retaining
all edges. Number the resulting six letters in order
```math
              (0/2,1,3,4,6,5).
```
Any theta representation of the resulting graph power pulls
back to the seven-cycle power, because edges in each coordinate
map to edges. In this order the tight pairs are
$`A=(1,2),B=(3,4),C=(5,6)`$, now indexed starting at one.
The remaining edges are $`13,15,46`$. Put
```math
 \begin{aligned}
 x&=(1,8,6,3,6,3)/9,& z&=(a,-a,b,-b,g,-g),\\
 \eta&=(2\sqrt2,-1/(2\sqrt2),1/\sqrt2,-\sqrt2,1/\sqrt2,-\sqrt2).
 \end{aligned}
```
On a tight pair $`K`$, $`\sum_{i\in K}x_i=1`$ and
$`\sum_{i\in K}x_i\eta_i=0`$. On the three remaining edges
$`\eta_i\eta_{i'}=2`$.

Let $`U`$ be the three by three matrix with diagonal one and
off-diagonal entries $`-1/2`$, and let $`D=U-I`$.
Take a unit handle $`h`$, and three families of unit vectors
$`r_{KL},s_{KL},t_{KL}`$ indexed by ordered pairs of tight pairs.
Take the four spaces mutually orthogonal, with the following
Gram matrices on the three families:
```math
             U\otimes I,\qquad I\otimes U,\qquad
                              I-D\otimes D .
```
The last matrix is positive semidefinite of rank eight since
the eigenvalues of $`D`$ are $`-1,1/2,1/2`$.
For $`i\in K,j\in L`$ form
```math
 q_{ij}=x_i x_j
    (h+\eta_i r_{KL}+\eta_j s_{KL}+\eta_i\eta_j t_{KL}).
```
They sum to $`h`$ over each $`K\times L`$.
Their Gram matrix $`Q`$ vanishes on edges of the graph power.
For two different words in the same rectangle the inner
product after dividing by the prefactors is
$`(1+\eta_i\eta_{i'})(1+\eta_j\eta_{j'})=0`$.
If only the first pair index changes across an edge it is
$`1-\eta_i\eta_{i'}/2=0`$, and likewise for the second.
If both change it is
$`1-\eta_i\eta_{i'}\eta_j\eta_{j'}/4=0`$.

Write $`e_K`$ for the indicator vector of a tight pair and set
$`c=(0,-3,2,0,2,0)`$. The kernel of $`Q`$ is spanned by
```math
   e_K\otimes e_L-e_A\otimes e_A,\qquad
   c\otimes e_L,\quad e_K\otimes c,\qquad c\otimes c.             \tag{2}
```
For the relations involving $`c`$, use
$`\sum_i c_i x_i=0`$ and the fact that
$`\sum_{i\in K}c_i x_i\eta_i=2\sqrt2/3`$ is independent of $`K`$.
The sums of $`r_{KL}`$ over $`K`$, of $`s_{KL}`$ over $`L`$,
and of $`t_{KL}`$ over both indices vanish.
These are fifteen independent relations after dropping the
zero first difference, since $`e_A,e_B,e_C,c`$ are independent.
They suffice because the four vectors in each rectangle span
$`h,r_{KL},s_{KL},t_{KL}`$ by the two distinct $`\eta`$'s in
each pair. Hence the rank is $`1+6+6+8=21`$.

### A bilinear variation

Write $`E=\operatorname{span}\{e_A,e_B,e_C\}`$ and
$`W=E+\mathbb R c`$. For each $`z`$ as displayed above we
will use a symmetric matrix $`F`$ with diagonal $`z`$ and zeros
on edges, and a matrix $`D'`$ vanishing both on edges and on
the diagonal. Assume
```math
    Fe_K=z,\qquad D'e_K=0,\qquad (F-D')c\in E^\perp.            \tag{3}
```
Write $`P`$ for orthogonal projection onto $`W`$, and set
```math
             H=F-D'-D'^\top,\qquad R=HP,\qquad A'=F-D'.
```
We have $`HW\subseteq E^\perp`$, since $`z\perp E`$
and (3) holds. Thus $`R^\top E=0`$.
Use subscripts 1 and 2 for two independent choices of the data.
Form the symmetric matrix
```math
 \begin{aligned}
        T&=D'_1\otimes D'_2+D'_1\otimes R_2^\top
                                +R_1^\top\otimes D'_2,\\
        \Delta&=H_1\otimes H_2+T+T^\top .
 \end{aligned}                                                   \tag{4}
```
It has diagonal $`z_1\otimes z_2`$ and vanishes on every
graph edge. Indeed $`H_i`$ vanishes on edges, and each summand
of $`T`$ has a factor vanishing on edges and on the diagonal.
On
```math
                        W\otimes E+E\otimes W
```
the term $`T`$ vanishes, and the rest agrees with
$`A'_1\otimes A'_2`$, since $`R_i`$ agrees with $`H_i`$ on
$`W`$ and $`H_i+D_i'^\top=A'_i`$.

Here is how to choose the matrices. Take $`F`$ with diagonal
$`z`$, and blocks from pairs $`A,B,C`$ to subsequent pairs
given in order by
```math
  F_{AB}=\begin{pmatrix}0&a\\ b&-a-b\end{pmatrix},\quad
  F_{AC}=\begin{pmatrix}0&a\\ g&-a-g\end{pmatrix},\quad
  F_{BC}=\begin{pmatrix}b+g&-g\\ -b&0\end{pmatrix}.
```
The other off-diagonal entries within tight pairs are zero.
Then $`Fe_K=z`$, and $`(Fc)_1=0`$.
For **any** vector $`w`$ with $`w_1=0`$ we can arrange
$`D'e_K=0,\ D'c=w`$. Give row one zero, and in rows two
through six respectively use a multiple of the difference
of the two coordinates in
```math
                            B,\ C,\ A,\ B,\ A.
```
These choices avoid both the row vertex and its neighbors,
and $`c`$ takes different values on the two coordinates.
Normally take $`w=Fc`$, giving $`A'c=0`$.

#### Removing the last kernel direction

First use (4) with identical choices on both sides,
$`F=0,\ w=(0,0,1,-1,0,0)`$. These satisfy (3).
The resulting $`\Delta_0`$ has zero diagonal and annihilates
all vectors in (2) except possibly $`c\otimes c`$. Let
$`s=c^\top D'c=c^\top w=2`$. Then
$`c^\top Hc=c^\top Rc=-2s`$, so
```math
      (c\otimes c)^\top\Delta_0(c\otimes c)
                 =4s^2+2(s^2-4s^2)=-2s^2<0 .
```
Consequently $`Q'=Q-\delta\Delta_0`$ is positive semidefinite
for sufficiently small $`\delta>0`$, with kernel exactly the
first fourteen relations in (2). Indeed quotient out their
span and split the remaining space into the last null direction
and the positive definite range of $`Q`$. The diagonal entry
on the null direction grows by a positive multiple of $`\delta`$
and its off-diagonal Schur correction is $`O(\delta^2)`$.

#### Realizing the neighborhood

Now use the normal choices $`w_i=F_i c`$ with arbitrary $`z_1,z_2`$.
Equation (4) annihilates the remaining kernel of $`Q'`$.
Therefore adding any sufficiently small linear combination of
the nine such variations from pairs of basis vectors preserves
positive semidefiniteness. The rectangle sums of the Gram vectors
still agree by the first relations in (2). They have unit norm
by the diagonal sums and orthogonality within each rectangle.
Their common sum is therefore a handle. Each vector has inner
product with that handle equal to its squared norm, so normalizing
the vectors proves (1) after pulling back to the seven-cycle.

## Every number of letters

For any $`k\ge2`$, take the analogous face of value one
against $`d^{\otimes k}`$ in $`\mathcal K(C_7^{\boxtimes k})`$.
Maximize the expected number of endpoints under the induced
probability law. Let $`\mathcal U_k`$ be the sum of tensor
subspaces obtained by putting $`V`$ in any two positions
and $`\mathbb R^7`$ in all the others.

**Theorem.** The affine hull of the maximizers is
```math
                  (x^*)^{\otimes k}+\mathcal U_k,
       \qquad \dim\mathcal U_k=7^k-4^k-3k4^{k-1}.                 \tag{5}
```
The product point is in their relative interior.

As before, summing over tight edges in all but one position
must give $`x^*`$ in the remaining position. After subtracting
the product point these are exactly the conditions of having
zero component in every tensor subspace with at most one
factor $`V`$ and the rest $`V^\perp`$. Indeed the four tight
edge indicators span $`V^\perp`$. This proves inclusion and
the dimension count by expanding $`(V\oplus V^\perp)^{\otimes k}`$.
Conversely these linear conditions suffice for optimality
whenever the point belongs to the theta body.

To see that every direction in (5) occurs locally, fix two
positions. For every word $`w`$ in the remaining positions,
independently choose a vector $`Y^{(w)}`$ in the relative
neighborhood from (1). Then the vector with entries
```math
                   Y^{(w)}_{ij}\prod_{a=1}^{k-2}x^*_{w_a}
```
belongs to the theta body. Indeed realize all the pair vectors
by unit vectors $`u^{(w)}_{ij}`$ with a common handle, possible
by embedding and rotating their spaces. Let $`v_w`$ be a product
representation of the remaining positions. Use
$`u^{(w)}_{ij}\otimes v_w`$ and the product handle. Distinct
confusable $`w`$'s already give orthogonality in the second
factor, and for identical $`w`$ use the first factor.
Since all $`x^*_i>0`$, varying one $`Y^{(w)}`$ at a time gives
two-sided variations spanning the prescribed subspace with
$`V`$ in the two selected positions. Varying the positions
and taking the convex hull proves relative interior.

In particular even the two endpoint indicators may be correlated,
using $`a\ne0`$ in both factors of a two-letter variation.
Tensoring copies of a fixed nonproduct optimizer gives linear
relative entropy from the iid law and linear mutual information
between the odd and even positions. These results concern the
theta body alone and do not assert existence of independent
codes with such statistics.

### Split letters

The corresponding affine description holds for the
distributions $`\mathcal P_k`$ on the split alphabet.
Replace $`x^*`$ by its lift with the same value $`8/9`$
at both twins. Replace $`V`$ by its three-dimensional lift
with the same value at both twins, and $`\mathbb R^7`$
by $`\mathbb R^8`$. Apply (5) with these replacements
and finally multiply entrywise by $`w^{\otimes k}`$ to pass
from theta coordinates to distributions. The resulting affine
space has dimension
```math
                   8^k-5^k-3k5^{k-1},
```
and the product law $`\pi^{\otimes k}`$ is in the relative
interior of the maximizers.

Indeed $`w`$ is also a convex combination of the four
label-clique indicators and the two cross-edge indicators for
$`0\,1_V`$ and $`2\,1_U`$, with every coefficient positive.
Move the same small mass from each of $`U,V`$ to each of the
two cross edges. All products of these six indicators must
therefore be tight. The one-coordinate sums against arbitrary
such products on the other coordinates are the lifted $`x^*`$
by the same endpoint maximization. The six indicators span the
orthogonal complement of the lifted $`V`$, giving the upper
inclusion as before. For the reverse statement duplicate both
twins in the two-coordinate representation, then vary it
independently at every fixed word of the other split coordinates.
The common-handle construction above proves relative interior.
