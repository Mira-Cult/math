# Completely positive tests on strong powers

The
[constant-factor comparison](schrijver.md) gives the rate of
the Schrijver program. We now strengthen this program by imposing
complete positivity on matrices obtained by inspecting some
coordinates. On odd cycles even a positive fraction of the
coordinates can leave the full Lovász value attainable.
For general graphs we characterize when some positive fraction
preserves its exponential rate.

## Statement

Let $`G`$ be a nonempty finite simple graph, $`q=|V(G)|`$, and
write $`G^n`$ for its strong power. Distinct words are adjacent
when every pair of corresponding letters is equal or adjacent.
Write $`\lambda=\vartheta(G)`$ for the maximum sum of entries of
a real positive semidefinite matrix of trace one with zeros on
the edges. The Schrijver number $`\vartheta'(G)`$ imposes entrywise
nonnegativity as well.

A matrix is completely positive if it is a finite sum of
$`vv^\top`$ with $`v\ge0`$ entrywise. This cone is preserved
by tensor products and congruences by nonnegative matrices.
Its trace-one section is the convex hull of a compact set,
hence compact. In particular the cone is closed. By separation
a symmetric matrix is completely positive exactly when it pairs
nonnegatively with every copositive matrix, meaning a symmetric
matrix whose quadratic form is nonnegative on nonnegative vectors.
We use the trace inner product.

On $`G^n`$ start with the Schrijver program and impose any of
the following three additional requirements on the matrix $`X`$,
with $`0\le t\le n`$.

* In the first test, retain any $`s\le t`$ coordinates. Write a word
  as $`(x,z)`$ with $`x`$ on the retained coordinates. For every
  nonnegative vector $`u`$ on the remaining words require
  ```math
        \left[\sum_{z,w} u(z)X_{(x,z),(y,w)}u(w)\right]_{x,y}
                  \quad\text{completely positive}.
  ```
  Denote the optimum by $`P_t(G,n)`$.
* In the second test allow a separate vector $`u_x\ge0`$
  for each retained word, using $`u_x(z)u_y(w)`$ in the display.
  Denote this optimum by $`P^*_t(G,n)`$.
* In the third test require $`AXA^\top`$ completely positive
  for every nonnegative matrix $`A`$ indexed by input words
  in its columns, subject to the following condition. For each
  $`A_{i,v}>0`$, there must be a set $`S`$ of at most $`t`$
  coordinates such that no word occurring in any other row
  agrees with $`v`$ on $`S`$. The pair $`(S,v|_S)`$ will be
  called a certificate for this entry. Even within one row the
  set $`S`$ can depend on the input word. Write $`P^a_t(G,n)`$
  for this optimum.

All the optima are attained by compactness. The inclusions give
```math
    \alpha(G^n)\le P^a_t(G,n)\le P^*_t(G,n)\le P_t(G,n)
                  \le\vartheta'(G^n)\le\lambda^n .
```
An independent set gives the normalized outer product of its
indicator. Conversely a completely positive feasible matrix is
a sum of outer products of nonnegative vectors supported on
independent sets, so its objective is at most $`\alpha(G^n)`$
by Cauchy–Schwarz, as in [de Klerk and Pasechnik,
Theorem 2.2](../references.md#completely-positive-tests). Thus all three optima equal the independence
number at $`t=n`$, and at $`t=0`$ they equal $`\vartheta'(G^n)`$.

Let $`V`$ be the union of the positive diagonal supports of all
one-letter theta optimizers. Averaging finitely many optimizers
gives one with this support. Put $`H=G[V]`$ and let $`\kappa`$
be its fractional clique cover number, the minimum sum of
nonnegative clique weights that cover every vertex to weight at
least one. Let $`\Theta`$ denote Shannon capacity.

**Theorem.** There are constants $`K\ge1`$ and a positive integer
$`k`$, depending only on $`G`$, such that for every $`n\ge1`$
and $`0\le t\le n`$,
```math
 \begin{aligned}
    P^*_t(G,n)&\ge K^{-(t+1)}\lambda^n,\\
    P^a_t(G,n)&\ge K^{-(t+1)}
      \left(\sum_{i=0}^t\binom ni q^i\right)^{-2k}\lambda^n .
 \end{aligned}
\tag{1}
```
In particular $`\vartheta'(G^n)\ge K^{-1}\lambda^n`$, and
for $`t=o(n)`$ even the third test has exponential rate
$`\lambda`$.

Always $`\kappa\ge\lambda`$. We give three implications for tests
on a linear number of coordinates.

1. If $`\kappa>\lambda`$, there exist $`c,\delta>0`$ such that
   $`P^a_{\lfloor\delta n\rfloor}(G,n)\ge c\lambda^n`$ for
   every $`n\ge1`$.
2. If $`\kappa=\lambda`$ and $`\Theta(H)<\lambda`$, then for
   every $`0<\delta\le1`$,
   $`\limsup_n P_{\lfloor\delta n\rfloor}(G,n)^{1/n}<\lambda`$.
3. If $`\Theta(H)=\lambda`$, even the independence numbers
   have exponential rate $`\lambda`$.

There is also an exact conclusion for the first test. Suppose a
theta optimizer is entrywise nonnegative. On its positive diagonal
support write it as
$`\operatorname{diag}(a)B\operatorname{diag}(a)`$
with $`a>0`$ and $`B`$ of unit diagonal. If
```math
       \lambda\sum_{i\in S}a_i^2<1
                \quad\text{for every } S\text{ with } B[S]=I,
                                                                    \tag{2}
```
then $`P_{\lfloor\delta n\rfloor}(G,n)=\lambda^n`$
for some $`\delta>0`$ and all sufficiently large $`n`$.

Furthermore, if an entrywise nonnegative optimizer has support
of fractional clique cover number strictly larger than $`\lambda`$,
the third test also admits exponentially small relative loss
for some fixed positive fraction, as in (12) below.

For the rate in (1) use
$`\sum_{i=0}^t\binom ni q^i\le(e n q/t)^t`$
when $`1\le t\le n/2`$. The last implication above follows from
supermultiplicativity of independence numbers.
The remaining assertions are proved below.

## Theta and the one-letter matrices

For positive vertex weights $`w`$, the weighted theta program
maximizes $`\langle bb^\top,X\rangle`$ in the original theta
program, where $`b_i=\sqrt{w_i}`$. If its optimum is $`\nu`$,
there is a symmetric $`Y\succeq bb^\top`$ with constant
diagonal $`\nu`$ and zeros on distinct nonadjacent pairs.
See the [weighted dual argument](schrijver.md#application-to-the-weighted-programs).
Pairing any feasible matrix on $`G^n`$ with $`Y^{\otimes n}`$
gives its trace times $`\nu^n`$, hence the corresponding
upper bound for product weights. This includes the ordinary
bound $`\lambda^n`$ used above.

Restrict an optimizer with positive diagonal support $`V`$
to this support, since the omitted rows are zero. Factor it as
$`\operatorname{diag}(a)B\operatorname{diag}(a)`$, with
$`a>0`$ a unit vector and $`B`$ of unit diagonal. We allow
either sign off the diagonal. Varying $`a`$ over all real
unit vectors preserves feasibility, so $`Ba=\lambda a`$ and
```math
 R=\lambda aa^\top,\qquad C=B-R\succeq0,\qquad L=B-I .
```
For $`p_i=a_i^2`$ we have $`\lambda p(S)\le1`$ on every
clique $`S`$ of $`H`$, by $`B[S]=I\succeq R[S]`$. Thus
$`\kappa\ge\lambda`$. If $`\lambda=1`$, $`G`$ is complete
and the assertions are immediate. Assume $`\lambda>1`$.

We will need a uniform inequality for the case
$`\kappa>\lambda`$. Call a clique tight when
$`\lambda p(S)=1`$. Set $`q_S(i)=\lambda p_i\mathbf1_{i\in S}`$
for every tight clique. Then $`p`$ lies outside the convex hull
of these probability distributions. Otherwise a representation
$`p=\sum_S t_S q_S`$ would give a clique cover with weights
$`\lambda t_S`$. By separation choose a real function $`g`$ on
$`V`$ with $`\mathbb E_p g>0`$ and
$`\mathbb E_{q_S}g<0`$ for every tight clique, subtracting
a constant as needed. If there are no tight cliques take $`g=1`$.
Fix $`0<\beta<\mathbb E_p g`$ and set
```math
        \mathcal A_n=\{v:\sum_i g(v_i)\ge\beta n\}.
```
Its product probability is at least
$`(\mathbb E_p g-\beta)/(\max g-\beta)>0`$ by averaging.
For (1), without any clique assumption, use
$`\mathcal A_n=V^n`$.

Let $`W\ge|L|`$ entrywise be symmetric, zero on the diagonal
and on edges, strictly positive on distinct nonadjacent pairs.
Here absolute values are entrywise. For
$`T(x)=(1-x)I+xR`$, when $`\kappa>\lambda`$ we have, uniformly
for $`x\in[0,1]`$ and all nonnegative vectors $`v`$,
```math
       v^\top(C+W)v\ge\eta\sum_i g(i)v_i (T(x)v)_i               \tag{3}
```
for some $`\eta>0`$. Indeed if the left side vanishes on a
nonnegative unit vector, its support is a clique $`S`$, and
$`v^\top Cv=0`$ forces $`S`$ tight and $`v_i^2=q_S(i)`$
by Cauchy–Schwarz. On $`S`$ we have $`(T(x)v)_i=v_i`$, so the
sum on the right is negative. Compactness gives (3) by taking
the positive minimum of the left side on the nonnegative
unit sphere where that sum is nonnegative, if this set is
nonempty.

## The matrix construction

For $`0<x<1`$ the matrix $`T(x)`$ is interior to the cone of
completely positive matrices in the space of symmetric matrices.
Indeed any sufficiently small symmetric perturbation can be
written as a small positive semidefinite matrix plus a small
negative multiple of the identity. A positive rank-one matrix
$`zz^\top`$, $`z>0`$, remains completely positive upon adding
any sufficiently small positive semidefinite matrix $`Z`$.
To see this, take independent uniform signs $`\epsilon`$
in dimension $`d`$. Then $`\xi=Z^{1/2}\epsilon`$ has covariance
$`Z`$ and $`|\xi_i|\le\sqrt{d Z_{ii}}`$. Averaging the outer
product of $`z+\xi`$ proves the claim whenever
$`z_i^2\ge dZ_{ii}`$ for all $`i`$.

Fix a finite subdivision $`0=x_0<x_1<\cdots<x_k<x_{k+1}=1`$
with $`k\ge2`$. Put $`h_j=x_{j+1}-x_j`$, $`T_j=T(x_j)`$, and
```math
       \Phi_j=T_j+h_j L=T_{j+1}+h_j C,\qquad
       \Psi_j=T_j+c_j h_j W,
```
where $`c_j=1`$ for $`j<k`$ and $`0<c_k\le1`$.
We choose these parameters with the following properties.

* $`\Psi_0`$ is strictly diagonally dominant.
* For $`1\le j\le k`$, $`\Psi_j`$ is interior to the completely
  positive cone, and so is $`\Phi_j`$ for $`1\le j<k`$.
  The matrix $`\Phi_k-R/2`$ is completely positive.
* We have $`(\Psi_j a)_i/a_i<\lambda`$ for every $`j,i`$.
  Also $`a^\top\Phi_j a<\lambda`$ for $`j<k`$.

Indeed take $`x_1>0`$ sufficiently small for the first property
and the strict inequality on $`\Psi_0`$. Take $`x_k<1`$
sufficiently close to one for
$`\Phi_k-R/2=R/2+(1-x_k)C`$ by the random sign argument.
Since $`T_k`$ is interior and $`a^\top T_k a<\lambda`$,
take $`c_k>0`$ sufficiently small. Finally subdivide
$`[x_1,x_k]`$ finely enough for all the intermediate conditions
by compactness and interiority, since
$`(T(x)a)_i/a_i=1+x(\lambda-1)<\lambda`$ for $`x<1`$.
For $`\Phi_j`$ use
$`a^\top\Phi_j a=a^\top T_{j+1}a`$.
The final row bounds will be used in the
[interpolation argument](interpolation.md#exponents-near-one).
We can take $`x_1`$ and $`1-x_k`$ arbitrarily small.
When using (3) we also take $`1-x_k`$ small enough that
the probability distributions
$`P_i(j)=(\Phi_k)_{ij}a_j/(\lambda a_i)`$ satisfy
$`\mathbb E_{P_i}g>\beta`$ for every $`i`$, since they tend to $`p`$.

There are simultaneous decompositions
```math
        \Phi_0=\sum_i v_i v_i^\top,\qquad
        \Psi_0=\sum_i |v_i||v_i|^\top .
```
For each pair of letters $`p<q`$ take the two vectors
$`\sqrt{((\Psi_0)_{pq}\pm(\Phi_0)_{pq})/2}\,(e_p\pm e_q)`$
and complete the diagonal using strict diagonal dominance.
In particular for some $`\sigma>0`$ one may include a diagonal
term $`\sigma e_i e_i^\top`$ for every letter. Reduce $`\sigma`$
so that $`0<\sigma\le1`$ and $`\Psi_j-\sigma I`$ is completely
positive for all $`j\ge1`$.

Abbreviate $`U^{\otimes n}`$ by $`U^{[n]}`$. Form
```math
 F_0=\tfrac12(\Phi_0^{[n]}+\Psi_0^{[n]}),\qquad
 F_j=\Phi_j^{[n]}+c_j^{-1}\Psi_j^{[n]}
                        -(1+c_j^{-1})T_j^{[n]}\quad(j\ge1).
```
The initial matrix $`F_0`$ is completely positive by the paired
decomposition after tensoring, since
$`vv^\top+|v||v|^\top=2v_+v_+^\top+2v_-v_-^\top`$.
All the $`F_j`$ are entrywise nonnegative with zeros on strong
power edges. For $`j\ge1`$, divide each entry by the corresponding
positive entry of $`T_j^{[n]}`$. With
$`z_i=h_jL_{u_i v_i}/(T_j)_{u_i v_i}\ge-1`$, the result is
at least
```math
      \prod_i(1+z_i)-1
      +c_j^{-1}\left(\prod_i(1+c_j|z_i|)-1\right)\ge0 ,
```
using $`\prod_i(1+z_i)\ge1-\sum_i|z_i|`$.
On the diagonal and on graph edges both products from
$`\Phi_j`$ and $`\Psi_j`$ have ratio one.

Choose $`0<\rho\le1`$. Put
```math
      r_0=1/2,\qquad r_j=\rho r_{j-1}/(1+c_j^{-1})\quad(j\ge1),
      \qquad M=F_0+\sum_{j=1}^k r_j F_j .                       \tag{4}
```
This has unit diagonal. Since $`\Phi_j\succeq T_{j+1}`$, the
positive semidefinite contributions telescope to give
$`M\succeq r_k R^{[n]}`$. Restrict to $`\mathcal A_n`$,
scale on both sides by the diagonal with entries
$`a^{\otimes n}`$, extend by zero and normalize the trace.
This gives objective at least
$`r_k\lambda^n p^{\otimes n}(\mathcal A_n)`$.
Tests with separate row weights or certificates are preserved
by diagonal congruence, restriction and zero extension. It
remains to check them on the restriction of $`M`$.

## Scalar estimates

Fix an assignment on $`s\le t`$ coordinates and a nonzero
nonnegative vector $`u`$ on the remaining $`m=n-s`$ coordinates,
supported on completions in $`\mathcal A_n`$. Set
```math
 A_j(u)=u^\top\Phi_j^{[m]}u,\quad
 D_j(u)=u^\top\Psi_j^{[m]}u,\quad b_j(u)=u^\top T_j^{[m]}u.
```
Use the scalar one for a zero-fold tensor power.
For $`1\le j\le k`$, positive semidefinite order and
$`\Psi_{j-1}\ge|\Phi_{j-1}|`$ entrywise give
```math
                 b_j(u)\le A_{j-1}(u)\le D_{j-1}(u).             \tag{5}
```

When $`\kappa>\lambda`$, for all sufficiently small fixed
$`\delta>0`$ and $`t\le\delta n`$, there is a fixed
$`\gamma>0`$ with
```math
            b_j(u)\le e^{-\gamma n}
                       \max\{D_{j-1}(u),D_j(u)\}.               \tag{6}
```
Let $`P,Q`$ be the quadratic forms on $`u`$ of the sums over
all $`m`$ replacements of one factor of $`T_j^{[m]}`$ by
$`C,W`$, respectively. Apply (3) in each position by expanding
the other factors into nonnegative rank-one matrices. This gives
```math
 P+Q\ge\eta\sum_{z,w}u(z)(T_j^{[m]})_{zw}u(w)\sum_i g(z_i)
                     \ge (\eta\beta n/2)b_j(u)
```
since every completion in the support satisfies
$`\sum_i g(z_i)\ge\beta n-s\max g\ge\beta n/2`$.

The eigenvalues $`y`$ of $`T_j^{-1/2}CT_j^{-1/2}`$ are
nonnegative and uniformly bounded over the finite list of
positive definite $`T_j`$, $`1\le j\le k`$.
Choose $`\tau>0`$ with $`1+h_{j-1}y\ge e^{\tau y}`$
on this range. In the product eigenbasis, use the squared
coefficients of $`(T_j^{1/2})^{[m]}u`$, divided by
$`b_j(u)`$, as probabilities. Then $`A_{j-1}(u)/b_j(u)`$
averages products of $`1+h_{j-1}y`$, while $`P/b_j(u)`$
averages the sums of the $`y`$'s. Jensen's inequality gives
```math
              A_{j-1}(u)/b_j(u)\ge \exp(\tau P/b_j(u)).
```
Likewise $`D_j(u)/b_j(u)\ge\exp(\tau Q/b_j(u))`$ on reducing
$`\tau`$ if needed. Here use the probabilities
$`u(z)(T_j^{[m]})_{zw}u(w)/b_j(u)`$, and for $`y`$ use
the bounded nonnegative ratios $`W_{ab}/(T_j)_{ab}`$
with multiplier $`c_j h_j`$. These inequalities imply (6).

Define $`d(u)=\max_{0\le i\le k}r_iD_i(u)>0`$.
In both applications we have
```math
             r_j(1+c_j^{-1}) b_j(u)\le\varepsilon d(u)
                      \qquad(1\le j\le k).                     \tag{7}
```
For (1) take $`\varepsilon=\rho`$ by (5).
For the clique cover gap take $`\rho=1`$ and
$`\varepsilon=\max_{1\le j\le k}(1+c_j^{-1})e^{-\gamma n}`$
by (6).

## Completely positive images

We use a simple fact about removing a small nonnegative matrix
from a completely positive one. Suppose $`U`$ is completely
positive, $`N`$ is symmetric with
$`0\le N_{ij}\le\xi\sqrt{\ell_i\ell_j}`$ for some
$`\ell_i\ge0`$, and $`U-N`$ is nonnegative off the diagonal.
Then
```math
                    U-N+\xi\left(\sum_i\ell_i\right)I
                    \quad\text{is completely positive}.        \tag{8}
```
Indeed test against a copositive matrix $`Q`$, assumed to have
strictly positive diagonal by adding arbitrarily small multiples
of the identity. One may truncate $`Q_{ij}`$ from above at
$`\sqrt{Q_{ii}Q_{jj}}`$, which decreases the pairing. This
preserves copositivity. To see it, scale to unit diagonal, then
truncate all entries from above at one. For a nonnegative vector
with two positive coordinates forming a truncated pair, the
quadratic form is affine when those coordinates vary with
their sum fixed. Eliminating one of them need not increase its
value. Iterate until the remaining support has no truncated
pairs, where the original quadratic form is nonnegative.
For the truncated test,
```math
       \langle Q,N\rangle\le
          \xi\left(\sum_i\sqrt{\ell_i Q_{ii}}\right)^2
                  \le\xi\left(\sum_i\ell_i\right)\operatorname{Tr} Q .
```
Since $`\langle Q,U\rangle\ge0`$, this proves (8).

The all-zero test matrix is immediate. Take a nonzero test matrix $`A`$ for the third optimum, supported on
columns in $`\mathcal A_n`$, and omit zero rows. Assign one
certificate to each positive entry and group the entries of
each row by their certificates. A certificate belongs to
only one row. For row $`i`$ let $`\ell_i`$ count its nonempty
groups, and put $`D=\sum_i\ell_i`$. Then
```math
                 D\le \sum_{j=0}^t\binom nj q^j.
```
For the second test there is just one certificate per nonzero
row, namely its word on the common retained coordinates,
and $`D\le q^t`$. Every group is a fixed assignment together with
a vector $`u`$ as in (7). Rescale each row by a positive constant
so that $`\sum_{u\text{ in row }i}d(u)=1`$. This suffices by
invariance under nonnegative diagonal congruence.

Write $`AMA^\top=U_0-N`$, where $`U_0`$ is the image of
$`F_0`$ and all the positive terms in (4), and $`N`$ that
of the subtractions. Thus $`U_0`$ is completely positive,
$`N`$ is entrywise nonnegative and $`U_0-N`$ is entrywise
nonnegative. For each group $`u`$, its quadratic form on
the matrix of subtractions is at most $`k\varepsilon d(u)`$
by (7). Indeed the additional diagonal factors of $`T_j`$ on
the assigned positions are at most one since $`R_{ii}\le1`$.
Cauchy–Schwarz on the full positive semidefinite matrix of
subtractions, and then on each row's groups, gives
```math
       N_{ij}\le k\varepsilon
             \sum_{u\text{ in row }i}\sqrt{d(u)}
             \sum_{v\text{ in row }j}\sqrt{d(v)}
            \le k\varepsilon\sqrt{\ell_i\ell_j}.
```

We claim that
```math
                    U_0-\frac{\sigma^t}{D} I
                     \quad\text{is completely positive}.       \tag{9}
```
Fix one group $`u`$ in row $`i`$, with certificate on
$`s\le t`$ coordinates, and take a maximizing index in
$`d(u)=r_j D_j(u)`$. For $`j>0`$ select from
$`r_j c_j^{-1}\Psi_j^{[n]}`$ the term with $`\sigma I`$
on the certificate coordinates and $`\Psi_j`$ on the others,
leaving a completely positive remainder. Restrict the selected
identities to the one assignment of the certificate.
After applying $`A`$, this term is supported on the single
diagonal entry $`(i,i)`$, with value at least
$`\sigma^s r_j D_j(u)`$. Other entries in row $`i`$
matching that assignment only increase the contribution.
For $`j=0`$ select the same diagonal terms in the paired
decomposition of $`F_0`$. This gives at least
$`\sigma^s D_0(u)/2`$, since the remaining signed product
has a nonnegative quadratic form, and all other paired terms
are completely positive. Thus for this group one can remove
$`\sigma^t d(u)`$ from the indicated diagonal entry.
Averaging the resulting decompositions over the $`D`$ groups
proves (9).

Apply (8) to $`U=U_0-\sigma^t I/D`$, with
$`\xi=k\varepsilon`$. This proves complete positivity of
$`AMA^\top`$ whenever
```math
                          k\varepsilon D^2\le\sigma^t.           \tag{10}
```
For (1) take $`\rho=\sigma^t/(k D_{\max}^2)`$ using the
respective bounds $`D_{\max}`$ for the two tests. Since
$`r_k`$ is a positive constant times $`\rho^k`$, this gives
(1). For $`\kappa>\lambda`$, the exponential bound in (7)
gives (10) for $`t=\lfloor\delta n\rfloor`$, $`\delta>0`$
sufficiently small and $`n`$ sufficiently large, by the binomial
estimate. The product probability of $`\mathcal A_n`$ is bounded
below and $`r_k`$ is fixed. Reducing $`c`$ for the finitely many
remaining lengths proves the first case of the theorem.

## When the fractional clique cover bound is attained

Assume $`\kappa=\lambda`$ and $`\Theta(H)<\lambda`$.
Take an optimal fractional clique cover of $`H`$ with weights $`w_S`$.
Since $`\lambda p(S)\le1`$ on every clique and $`p>0`$
on $`V`$, summing these inequalities shows every vertex of $`H`$
is covered to weight exactly one. Hence
```math
    Y=\lambda\sum_S w_S\mathbf1_S\mathbf1_S^\top
               \succeq J
```
by Cauchy–Schwarz, where $`J`$ is the all-ones matrix.
Here $`Y`$ is completely positive, has diagonal $`\lambda`$
and vanishes on distinct nonadjacent pairs. For a feasible
matrix on $`H^l`$ in the first test with $`s\le l`$ retained
coordinates, contracting against $`Y^{[l-s]}`$ on the others
gives a completely positive matrix on $`H^s`$ with zeros on
the edges. Indeed expand the contracted matrix into nonnegative
rank-one matrices for the test. The resulting trace equals
$`\lambda^{l-s}`$ times the initial trace by the zero conditions.
The sum of entries only increases, since $`Y^{[l-s]}\succeq
J^{[l-s]}`$. Thus the initial sum of entries is at most
```math
                \lambda^{l-s}\alpha(H^s)
                      \quad\text{times its trace}.              \tag{11}
```

To transfer this to $`G`$, first consider words with at least
$`\zeta n`$ letters outside $`V`$, for any fixed $`\zeta>0`$.
Give the outside letters weight $`e^\epsilon`$ and the others
weight one. The corresponding one-letter weighted theta value is
$`\lambda+o(\epsilon)`$ as $`\epsilon\downarrow0`$.
Indeed the objective on the compact feasible set has the form
$`f_0(X)+\epsilon f_1(X)+O(\epsilon^2)`$ uniformly. Every
optimizer at zero has zero rows outside $`V`$, so $`f_1`$
vanishes there. Any accumulation point of optimizers for
$`\epsilon\downarrow0`$ is optimal at zero. Substitution in
the expansion proves the claim, using also a fixed optimizer at
zero for the lower bound. By the product bound for weighted theta
and entrywise nonnegativity, the sum of entries of the principal
submatrix on these words is at most
```math
             e^{-\epsilon\zeta n}(\lambda+o(\epsilon))^n
```
for any feasible trace-one matrix on $`G^n`$. This has rate
strictly below $`\lambda`$ for fixed sufficiently small
$`\epsilon>0`$.

Fix $`0<\delta\le1`$, take $`s=\lfloor\min(\delta,1/2)n\rfloor`$
and choose $`0<\zeta<1/2`$. Partition the remaining words by the
positions and values of their $`r<\zeta n`$ outside letters.
Each principal block inherits the first test on $`H^{n-r}`$
with $`s`$ retained letters, by fixing the outside letters in
the contracting vector. By (11) the sum of entries in each
such block is at most its trace times
$`\lambda^n(\Theta(H)/\lambda)^s`$.
There are at most $`\sum_{r<\zeta n}\binom nr q^r`$
blocks. For a positive semidefinite matrix, the square root
of the sum of entries on a union of blocks is at most the
sum of the corresponding square roots, by the triangle
inequality for Gram vectors. Cauchy–Schwarz therefore bounds
the sum on these remaining words by
```math
    \left(\sum_{r<\zeta n}\binom nr q^r\right)
            \lambda^n(\Theta(H)/\lambda)^s ,
```
since the traces sum to at most one. Choose $`\zeta`$
sufficiently small for this rate to be below $`\lambda`$.
One last triangle inequality, including the first block of
words, proves the second case.

The same argument gives $`\Theta(G)=\lambda`$ if and only if
$`\Theta(H)=\lambda`$, without the clique cover assumption.
Indeed apply the outside-letter estimate to an independent
set's normalized outer product. Within each other block use
the bound by its trace times $`\alpha(H^{n-r})`$, which is
at most its trace times
$`\lambda^n(\Theta(H)/\lambda)^{\lfloor n/2\rfloor}`$.
The reverse implication uses $`H\subseteq G`$.

## Exact theta value for a nonnegative optimizer

Suppose now an entrywise nonnegative optimizer satisfies (2).
Use its support, which may be smaller than $`V`$, and restrict
no words on that support. Take $`W=L\ge0`$ entrywise, allowing
extra zeros on nonedges. Condition (2) implies (3) for
$`g=1`$. Indeed if $`v^\top L v=0`$ for a nonnegative unit
vector, then $`B`$ restricts to the identity on its support, so
$`v^\top Cv>0`$ by (2). Use the same matrices and subdivision.
In this case $`\Phi_0=\Psi_0`$ and (6) applies with
$`\beta=1/2`$. Replace (4) by
```math
        M=\Phi_0^{[n]}+
              \sum_{j=1}^k\bigl(\Phi_j^{[n]}-T_j^{[n]}\bigr).
```
This has unit diagonal and the required zeros. It is entrywise
nonnegative since $`L\ge0`$ entrywise, and
$`M\succeq R^{[n]}`$ by telescoping. After diagonal scaling
the objective equals $`\lambda^n`$ by the ordinary theta bound.

For the first test retain $`1\le s\le\delta n`$ coordinates
and contract against $`uu^\top`$ as before. This suffices before diagonal scaling because
the support is a Cartesian power. The omitted factors of the
product scaling are absorbed in the same vector $`u`$, and
the retained factors act by nonnegative diagonal congruence.
Suppress the argument
$`u`$ in the scalar quantities. We must prove complete positivity
of
```math
       \sum_{j=0}^k A_j\Phi_j^{[s]}
             -\sum_{j=1}^k b_j T_j^{[s]}.
```
By (5) and entrywise comparison,
$`b_j\le\min(A_{j-1},A_j)`$. Since $`D_j\le A_j`$ for all
$`j`$, (6) gives $`b_j\le e^{-\gamma n}A`$, where
$`A=\max_{0\le j\le k} A_j`$.

If the maximum is at an index $`1\le i<k`$, interiority gives
a fixed $`K_1\ge1`$ such that $`K_1\Phi_i-T_j`$ is completely
positive for every $`j\ge1`$. Tensor telescoping gives complete
positivity of $`K_1^s\Phi_i^{[s]}-T_j^{[s]}`$.
Thus $`A\Phi_i^{[s]}`$ suffices for all subtractions when
$`k K_1^s e^{-\gamma n}\le1`$.

If the maximum is at zero, reserve $`A\sigma^s I`$ from
$`A\Phi_0^{[s]}`$. For each $`j\ge1`$ the term
$`b_j(\Phi_j^{[s]}-T_j^{[s]})`$ is entrywise nonnegative with
row sums bounded by $`K_2^s e^{-\gamma n}A`$ for a fixed
$`K_2`$. The sum of these terms with the diagonal reserve is
therefore completely positive when
$`k K_2^s e^{-\gamma n}\le\sigma^s`$. Indeed every symmetric
nonnegative diagonally dominant matrix is completely positive
by the two-coordinate decomposition used for $`\Psi_0`$.

If the maximum is at $`k`$, form the positive semidefinite
matrix
```math
             Z=\sum_{j=1}^k b_j
                    (\Phi_{j-1}^{[s]}-T_j^{[s]})
```
and leave the unused terms $`(A_{j-1}-b_j)\Phi_{j-1}^{[s]}`$
unchanged. By the choice of $`x_k`$, the matrix
$`A\Phi_k^{[s]}-2^{-s}A R^{[s]}`$ is completely positive.
The largest diagonal entry of $`Z`$ is at most
$`kK_3^s e^{-\gamma n}A`$ for a fixed $`K_3`$.
The dimension is at most $`q^s`$ and the smallest diagonal
entry of $`2^{-s}A R^{[s]}`$ is at least $`A K_4^{-s}`$
for a fixed $`K_4`$. The random sign argument therefore proves
complete positivity of $`2^{-s}A R^{[s]}+Z`$ when
$`k(qK_3 K_4)^s e^{-\gamma n}\le1`$.

All these conditions hold for all sufficiently large $`n`$
and $`1\le s\le\delta n`$ when $`\delta>0`$ is sufficiently
small. This proves the exact assertion.

## A stronger conclusion with a nonnegative optimizer

Suppose an entrywise nonnegative optimizer has positive diagonal
support $`V'`$ such that the fractional clique cover number
of $`G[V']`$ is strictly larger than $`\lambda`$. Then there
are $`c,\delta>0`$ such that, for all sufficiently large $`n`$,
```math
            P^a_{\lfloor\delta n\rfloor}(G,n)
                        \ge (1-e^{-c n})\lambda^n.               \tag{12}
```
The same argument as before works on $`V'`$, using its own
$`p,g,\beta,\mathcal A_n`$. Here choose $`W`$ strictly positive
on all distinct nonadjacent pairs, even if $`L`$ has extra
zeros. With the same subdivision form two matrices,
$`M_{\rm a}`$ from (4) with $`\rho=1`$ and
```math
       M_{\rm e}=\Phi_0^{[n]}+
                      \sum_{j=1}^k(\Phi_j^{[n]}-T_j^{[n]}).
```
Independently of (2), $`M_{\rm e}`$ has the required entries
and dominates $`R^{[n]}`$, since $`L`$ is nonnegative.
Use
```math
           (1-\xi)M_{\rm e}+\xi M_{\rm a},\qquad
                              \xi=e^{-\gamma n/2},
```
where $`\gamma`$ is from (6). Restrict, scale and normalize
as for (4).

To verify the tests, normalize the rows as before using $`d(u)`$
from $`M_{\rm a}`$. All positive summands are completely positive.
For $`\Phi_0`$ this follows by nonnegative diagonal dominance
since $`W\ge L`$. The subtraction coefficients increased by at
most a fixed factor $`C_0`$, since $`r_j`$ in (4) is independent
of $`n`$. Inequality (9) provides the diagonal
$`\xi\sigma^t I/D`$ from the $`M_{\rm a}`$ part. Thus (10)
suffices with its left side multiplied by $`C_0/\xi`$.
It still holds for a sufficiently small fixed positive fraction
and all large $`n`$.

The objective is at least
$`(1-\xi)\lambda^n p^{\otimes n}(\mathcal A_n)`$.
Since $`\mathbb E_p g>\beta`$, the quantity
$`\mathbb E_p e^{s(\beta-g)}`$ is strictly less than one for
some $`s>0`$, by differentiating at zero. Its $`n`$-th power
bounds the probability outside $`\mathcal A_n`$, proving (12).

## Examples

### Odd cycles

For the cycle $`C_q`$ of odd order $`q\ge5`$, put
$`z=\cos(\pi/q)`$ and
```math
 B_{ij}=\frac{z+\cos(2\pi ((q-1)/2)(i-j)/q)}{1+z},
 \qquad \lambda=\frac{qz}{1+z}.
```
The cosine difference formula gives positive semidefiniteness,
and the only zeros are the edges. The matrix $`B/q`$ is
Schrijver feasible of value $`\lambda`$. The correlation
$`Q=I+\operatorname{Adj}(C_q)/(2z)`$ has Fourier eigenvalues
$`1+\cos(2\pi j/q)/z`$ and row sum $`q/\lambda`$. Thus
$`\lambda Q\succeq J`$ gives the matching theta dual.

Here $`a_i=1/\sqrt q`$ for all $`i`$. The largest clique has
size two and $`2\lambda/q<1`$, proving (2). Also
$`\kappa=q/2>\lambda`$, by covering with edges of weight
$`1/2`$ and summing the vertex constraints. Thus the first
test still attains the exact Lovász bound at all sufficiently
large lengths with a positive fraction of the coordinates
retained, and even tests with certificates incur at most
exponentially small relative loss. Neither can improve the
asymptotic upper bound on the seven-cycle in this range.

### Two behaviors when Shannon capacity is strictly smaller

Let $`H_0`$ be the complement of the Schläfli graph. This is
the 10-regular graph on 27 vertices with adjacency spectrum
$`10^1,1^{20},(-5)^6`$ in the
[example of Brouwer and Haemers](../references.md#completely-positive-tests).
Writing $`A`$ for its adjacency matrix, $`A-I`$ has rank
seven. Its tensor powers restrict to nonsingular diagonal
matrices on independent sets, so $`\alpha(H_0^n)\le7^n`$.

The spectrum gives positive semidefinite matrices
```math
        B_0=I+(J-I-A)/2,\qquad Q_0=I+A/5
```
with unit diagonal and row sums nine and three respectively.
The matrices $`B_0/27,9Q_0`$ thus certify
$`\vartheta'(H_0)=\vartheta(H_0)=9`$. Also the spectrum gives
$`A^2=5I-4A+5J`$, so every edge belongs to one triangle and
each vertex to five. Taking every triangle with weight $`1/5`$
gives a fractional clique cover of weight nine. Thus on $`H_0`$
even the first test gives a strict rate improvement for **every**
positive fraction of coordinates.

In contrast, let $`G_0=H_0\boxtimes C_5`$. Tensoring the
primal and dual certificates gives
$`\lambda=\vartheta'(G_0)=\vartheta(G_0)=9\sqrt5`$
with $`a`$ uniform. Condition (2) follows because
$`|V(G_0)|/\lambda=3\sqrt5`$ is not an integer. Indeed
$`B[S]=I`$ forces $`|S|\le|V(G_0)|/\lambda`$.
In particular every clique has strict inequality in the
bound by $`\lambda p(S)\le1`$. Finiteness gives a strict
fractional clique cover gap by summing against the cover
weights, so (12) also applies. For an independent set in $`G_0^n`$, restrict the pentagon
coordinates to a translate of $`\{0,1\}^n`$ in
$`(\mathbb Z/5)^n`$. They now form a clique, so the
remaining coordinates are distinct and independent in $`H_0^n`$.
Each word belongs to $`2^n`$ of the $`5^n`$ translates.
Hence
```math
               \alpha(G_0^n)\le(35/2)^n<\lambda^n.
```

This example gives arbitrarily large gaps at a **fixed** positive
fraction. For $`G=G_0^b`$, group the witnesses at length $`bn`$
for $`G_0`$ into $`n`$ blocks. Retaining at most $`\delta n`$
blocks retains at most $`\delta bn`$ individual coordinates.
For certificates the union of the indicated blocks gives the
required individual coordinates. Consequently the same $`\delta`$
works for every $`b`$, while
$`\vartheta(G)/\Theta(G)\ge(18\sqrt5/35)^b`$.
