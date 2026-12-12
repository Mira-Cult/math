# Quadratic interpolation tests on strong powers

An
independent set obeys a family of quadratic inequalities that
interpolate between orthogonality and a bound on the sum of
absolute values. Applied on an entire graph power, these
inequalities can improve the Schrijver bound strictly at every
length. We prove that the loss on odd cycles is at most
exponentially small in relative terms, even with the
[complete positivity tests](contractions.md) on a positive
fraction of the coordinates. We also give results for general
graphs and identify an enlargement that enforces the exact
independence number.

## Interpolation

For a nonempty finite simple graph $`F`$, let $`X`$ be a real
positive semidefinite matrix of trace one with zeros on edges,
and put $`M=\operatorname{Tr}(JX)`$, where $`J`$ is all ones.
Call a Hermitian matrix $`W`$ admissible if it is positive
semidefinite with unit diagonal and its entries on distinct
nonadjacent pairs are real and nonpositive. For $`0\le d\le1`$
take any Hermitian $`K`$ satisfying
```math
    z^*Kz\le \|z\|_1^{2d}(z^*Wz)^{1-d}
                     \quad\text{for all complex vectors }z.     \tag{1}
```
Use counting measure and omit factors with exponent zero.
Our **global tests** require
```math
                       \operatorname{Tr}(KX)\le M^d             \tag{2}
```
for every such triple with $`K`$ positive semidefinite on
$`{\bf1}^\perp`$. This last condition means $`z^*Kz\ge0`$
whenever $`\sum_i z_i=0`$.

An independent set $`C`$ satisfies (2) with
$`X={\bf1}_C{\bf1}_C^\top/|C|`$, since
$`{\bf1}_C^\top W{\bf1}_C\le|C|=M`$. At $`d=0`$, taking
$`K=W=I-\epsilon(e_ie_j^\top+e_je_i^\top)`$ for a distinct
nonadjacent pair and $`0<\epsilon\le1`$ forces $`X_{ij}\ge0`$.
Thus (2) includes entrywise nonnegativity. Conversely this
nonnegativity gives $`\operatorname{Tr}(WX)\le1`$ for all
admissible $`W`$. Write $`L(F)`$ for the maximum under all
global tests. Then
```math
       \alpha(F)\le L(F)\le\vartheta'(F)\le\vartheta(F),
```
with the [Schrijver and Lovász conventions](schrijver.md).

On a strong power $`F=G^n`$, we also consider **rectangular
tests**, a subclass. Split the coordinates into $`S,T`$, put
$`p'=2/(1+d)`$, and take
```math
 K=\sum_i D_i\otimes E_i,\qquad
 W=I_S\otimes W_T,\qquad W_T=\sum_i E_i
```
with $`D_i,E_i`$ Hermitian positive semidefinite,
$`z^*D_i z\le\|z\|_{p'}^2`$ and $`W_T`$ admissible on the
$`T`$-coordinates. The families are finite and the split is
arbitrary. To see (1), split each $`E_i`$ into rank-one terms
$`v_i v_i^*`$, repeating $`D_i`$ accordingly. With
$`u_i(x)=v_i^* z_x`$ on each row $`x`$ of the split, the
triangle inequality in $`\ell^{2/p'}`$ gives
```math
 z^*Kz\le\sum_i\|u_i\|_{p'}^2
 \le \left\|\left(\sqrt{z_x^*W_T z_x}\right)_x\right\|_{p'}^2.
```
The vector inside the norm has squared two-norm $`z^*Wz`$
and one-norm at most $`\|z\|_1`$ by the unit diagonal.
Interpolation gives (1).

## Results

**Theorem.** The following conclusions hold.

1. For any $`F`$ of order $`N`$, writing $`a=\alpha(F)`$ and
   $`t=\vartheta'(F)`$, we have
   ```math
         L(F)\le t\left(1+\frac{(1/a-1/t)^2}{32N^2}\right)^{-2}.
                                                                 \tag{3}
   ```
   In particular $`L(F)=t`$ exactly when $`a=t`$. If $`a<t`$
   strict improvement already follows from positive semidefinite
   $`K`$ in the span of $`I,J`$, at any one fixed $`0<d<1`$,
   together with the Schrijver constraints.
2. For every fixed $`G`$, there is $`c_G>0`$ with
   $`L(G^n)\ge c_G\vartheta(G)^n`$ for every $`n`$. In fact
   the [contraction results](contractions.md#statement) on
   quantitative lower bounds (1), the criterion for a positive
   fraction and the near-equality bound (12) remain true after
   imposing all global tests.
3. Under condition (2) of that theorem for an entrywise nonnegative
   optimizer, for all large
   $`n`$ the first contraction test up to $`\delta n`$ positions
   and all rectangular tests hold simultaneously at
   $`M=\vartheta(G)^n`$. With all global tests instead, one can
   take $`M\ge(1-e^{-c n})\vartheta(G)^n`$. Here $`c,\delta>0`$
   are constants independent of $`n`$.
4. If we add (2) for every $`K\succeq-\epsilon I`$ satisfying
   (1), for any fixed $`\epsilon>0`$, the maximum on every $`F`$
   is exactly $`\alpha(F)`$. For these extra tests it suffices
   to use $`W=I`$ and exponents below one arbitrarily close to
   one. These extra tests need no positivity on $`{\bf1}^\perp`$.

On $`C_7`$ the relative deficit $`1-L(C_7^n)/\vartheta(C_7)^n`$
is strictly positive at every length and bounded above and below
by decaying exponentials for all large $`n`$. We give the details
for odd cycles at the end.

## Strictness at a finite length

Work on $`F`$ and use $`a,t,N`$ as in (3). There is an
admissible $`W_0\succeq J/t`$. Indeed the Schrijver dual
minimizes the common diagonal of a symmetric matrix dominating
$`J`$, with free edges and nonpositive entries on distinct
nonadjacent pairs. Strict primal feasibility follows by
perturbing the normalized identity with small positive entries
on distinct nonadjacent pairs. Dual attainment gives $`W_0`$
by dividing by $`t`$.

Let $`E`$ be the adjacency matrix. For $`x\ge0`$ with
$`\sum_i x_i=1`$ we have $`x^\top(I+E)x\ge1/a`$.
If two adjacent vertices have positive masses, vary them at
fixed sum. The quadratic form is affine in this variation.
Taking the better endpoint and iterating reduces to independent
support, where Cauchy–Schwarz gives the bound.

When $`a=t`$ an independent set attains equality. Otherwise
fix $`0<d<1`$ and put
```math
 s=1-d,\quad c=1/(2N),\quad V=I+cE\succeq I/2,\quad
 \Delta=t/a-1,\quad b=s(1-c)t,\quad \gamma=sc\Delta/2.
```
For sufficiently small $`\delta>0`$, take
```math
 W=(1-\delta)W_0+\delta V,\qquad
 K=t^{-s}\big[(1+\delta(\gamma-b/t))J+\delta bI\big]\succeq0.
```
To verify (1) normalize $`\|z\|_1=1`$ and put
```math
 u=|{\bf1}^*z|^2,\qquad g=t z^*V z,\qquad
 C=(\gamma-b/t)u+b\|z\|_2^2 .
```
Since $`t z^*Wz\ge(1-\delta)u+\delta g`$, it suffices to show
```math
             ((1-\delta)u+\delta g)^s\ge u+\delta C.            \tag{4}
```

At $`u=1`$, $`z`$ is a probability vector times a common phase,
so the simplex bound gives
$`g\ge(1-c)t\|z\|_2^2+ct/a`$. The derivative at zero of the
difference in (4) is $`s(g-1)-C\ge\gamma>0`$. Thus (4)
holds for all small $`\delta>0`$ in a neighborhood of that
compact set by continuity of the derivative and $`u^s\ge u`$.
At $`0<u<1`$ the inequality is strict at $`\delta=0`$.
Near $`u=\delta=0`$ the left side is bounded below by a positive
constant times $`(u+\delta)^s`$, since $`g\ge t/(2N)`$, and
the right side is $`O(u+\delta)`$. Compactness of the unit
sphere in one-norm now gives (4) uniformly for all sufficiently
small $`\delta>0`$.

At objective $`M\le t`$, writing $`v=M/t`$, this test forces
```math
 v^d\ge (1+\delta\gamma)v+\delta(b/t)(1-v)
                  \ge (1+\delta\gamma)v.
```
It follows that $`M\le t(1+\delta\gamma)^{-1/s}<t`$.

At $`d=1/2`$ take $`\delta=\Delta/(4Nt^2)`$. We have
```math
      g\ge(1-c)t\|z\|_2^2+ct/a-ct(1-u),
```
since replacing $`z`$ by $`|z|`$ increases the adjacency form
by at most $`1-u`$. Indeed this is the sum over all ordered
pairs of the nonnegative differences
$`|z_i z_j|-\operatorname{Re}(\overline z_i z_j)`$.
Thus $`g-1-2C\ge 2\gamma-(ct+1)(1-u)`$.
Using $`|C|\le t`$, the difference of the squares in (4)
is at least
```math
 [1-\delta(ct+1)]u(1-u)
 +\delta[(1-u)t/(2N)+2\gamma u]-\delta^2t^2\ge0,
```
where $`2\gamma=\delta t^2\le t/(2N)`$. The resulting bound is (3).

## The candidates for large powers

Work now on $`F=G^n`$ with $`\lambda=\vartheta(G)>1`$. A
singleton handles $`\lambda=1`$. We will use the matrices
in the [contraction construction](contractions.md#the-matrix-construction),
including their choices of subdivision. We give the details needed
to control the extra tests. For a positive semidefinite sum
$`Z=\sum_i v_i v_i^*`$ call $`\sum_i\|v_i\|_1^2`$ the cost of
the displayed decomposition, denoted here by $`B_Z`$. By (1)
and Hölder,
```math
      \operatorname{Tr}(K Z)\le B_Z^d
                               \operatorname{Tr}(W Z)^{1-d}.     \tag{5}
```
A completely positive matrix has a decomposition with cost
equal to its objective, by taking nonnegative vectors. Costs
multiply for product decompositions. They cannot increase under
restriction to a principal submatrix.

In the notation of that construction, $`a`$ is a positive unit
vector on the diagonal support of a one-letter optimizer,
$`Ba=\lambda a`$, $`R=\lambda aa^\top`$, $`C=B-R\succeq0`$,
and $`T_j=(1-x_j)I+x_jR`$. Use $`U^{[m]}=U^{\otimes m}`$.
We have
```math
  \Phi_j=T_{j+1}+h_j C,\qquad
  \Phi_j a=(1+x_{j+1}(\lambda-1))a,\qquad
  \Phi_k=R+h_k C .
```
The matrices $`\Psi_j`$ are the auxiliary matrices there. The
letter $`W`$ here always denotes the global test matrix. Choose
a constant $`1<r<\lambda`$ strictly greater than
$`1+x_k(\lambda-1)`$ and all the ratios
$`(\Psi_j a)_i/a_i`$. This is possible by construction.

To distinguish the unscaled matrix from its objective, denote
that matrix by $`U_n`$. The three choices in the contraction
argument are its (4), the exact matrix in
[the nonnegative case](contractions.md#exact-theta-value-for-a-nonnegative-optimizer)
and the mixture used to prove its (12). They all admit expansions
```math
 U_n=b_k\Phi_k^{[n]}+Z_n+Y_n,\qquad
 Y_n=\sum_{j=0}^{k-1} b_j(\Phi_j^{[n]}-T_{j+1}^{[n]}),           \tag{6}
```
where $`Z_n`$ is completely positive and $`0<b_j\le1`$.
Indeed for the first construction take $`b_j=r_j`$ and
```math
 Z_n=r_0\Psi_0^{[n]}+
     \sum_{j=1}^k\big(r_j c_j^{-1}\Psi_j^{[n]}
                         +(1-\rho)r_{j-1}T_j^{[n]}\big).
```
In the exact matrix take $`b_j=1`$ and $`Z_n=0`$.
Use convex combinations for the mixture. Since $`\Phi_j\succeq
T_{j+1}`$, we have $`Y_n\succeq0`$. Also $`\Phi_k`$ is completely
positive.

As in the contraction argument let $`\mathcal A_n`$ be either
the whole power of the support, or the set
$`\{x:\sum_i g(x_i)\ge\beta n\}`$ used in that proof.
Put $`w=a^{\otimes n}`$ restricted to $`\mathcal A_n`$ and
$`\pi=w^\top w`$, bounded below by a positive constant.
Use a hat for restriction to $`\mathcal A_n`$, and a tilde
for restriction followed by congruence by $`\operatorname{diag}(w)`$
and division by $`\pi`$. Extend by zero as necessary. The
candidate is $`X=\widetilde U_n`$, of objective
```math
                M\ge b_k\pi\lambda^n.                           \tag{7}
```
For the exact matrix $`\pi=1`$ and $`M=\lambda^n`$.

We may assume $`b_k\ge e^{-\epsilon n}`$ for any sufficiently
small fixed $`\epsilon>0`$, by working up to a sufficiently small
fixed fraction of coordinates and with sufficiently large $`n`$.
Indeed $`b_k`$ is bounded below by a positive constant in all
cases except the quantitative bounds in
[the contraction theorem](contractions.md#statement), equation (1).
There its logarithm is bounded below by
$`-O(t+1)-2k\log\sum_{i\le t}\binom ni q^i`$ for $`t`$ retained
coordinates and $`q=|V(G)|`$. The binomial estimate there proves
the assertion. In those bounds an increase of the constant $`K`$
in that theorem handles all larger fractions and all finitely
many initial lengths by a singleton. The same adjustment absorbs
a fixed factor in the lower bounds.

### Small exponents

There is a decomposition of $`\widetilde Y_n`$ of cost
$`O(n r^{n-1})`$. Indeed telescope each difference in (6)
into $`n`$ positive semidefinite tensor products with one
$`\Phi_j-T_{j+1}`$ factor of bounded cost, and all other
factors $`\Phi_j,T_{j+1}`$. Here use one-letter costs after
scaling by $`\operatorname{diag}(a)`$. These ordinary factors
have cost at most $`r`$ by complete positivity and their
eigenvalues on $`a`$, except possibly $`\Phi_0`$. For this factor
the paired decomposition with $`\Psi_0`$ gives cost
$`a^\top\Psi_0 a<r`$. The final restriction cannot increase
cost before division by the bounded-below trace factor $`\pi`$.

The other two terms in (6) are completely positive with combined
scaled objective at most $`M`$. Equation (5) and
$`\operatorname{Tr}(WX)\le1`$ now give, uniformly in the tests,
```math
    \operatorname{Tr}(KX)/M^d\le (1+O(nr^{n-1}/M))^d
                           \le 1+d e^{-c_1 n}                   \tag{8}
```
for some $`c_1>0`$ and all large $`n`$, taking $`\epsilon`$
small enough in (7).

### Exponents near one

We need a second bound with equality at one. It must account for
the restriction to $`\mathcal A_n`$, which can change row sums.
For a symmetric matrix $`D`$ on this set put
```math
     \mathcal D(D)=\operatorname{diag}((Dw)_i/w_i).
```
Let $`A=\widehat{\Phi_k^{[n]}}`$, $`Y=\widehat Y_n`$.
We have
```math
 \|Y\|_{\rm op}+\|\mathcal D(Y)\|_{\rm op}=O(r^n),
 \qquad
 (1-e^{-\tau n})\lambda^n I
        \preceq\mathcal D(A)\preceq\lambda^n I                   \tag{9}
```
for some $`\tau>0`$ and all large $`n`$. For the first estimate
every one-letter factor in $`Y_n`$ has absolute row sum weighted
by $`a`$ at most $`r a_i`$ in row $`i`$, using
$`|\Phi_0|\le\Psi_0`$. The product version bounds the diagonal
and, by similarity with the row-scaled matrix, the spectral
radius of $`Y`$.

For the second estimate, the ratio
$`(Aw)_i/(\lambda^n w_i)`$ is the probability of
$`\mathcal A_n`$ under the product of the row distributions
```math
            P_x(y)=(\Phi_k)_{xy}a_y/(\lambda a_x)
```
at the successive letters of word $`i`$. If we use the restricted
set, the subdivision was chosen so that every $`P_x`$ gives
$`g`$ mean strictly above $`\beta`$. Thus
$`\max_x\mathbb E_{P_x}\exp(s(\beta-g))<1`$ for some small
$`s>0`$, proving (9) by the exponential moment bound.

The matrix $`\mathcal D(A)-A`$ annihilates $`w`$, and on
$`w^\perp`$ is bounded below by $`c_0\lambda^n I`$ for some
$`c_0>0`$. Indeed on $`a^\perp`$ the eigenvalues of
$`\Phi_k=R+h_k C`$ are at most $`h_k\lambda`$, with
$`h_k<1`$, and its eigenvalue on $`a`$ is $`\lambda`$.
Extend a vector perpendicular to $`w`$ by zero and use (9).
Also $`Y-\mathcal D(Y)`$ annihilates $`w`$.
Hence for $`b=C_0(r/\lambda)^n`$ with $`C_0`$ sufficiently
large and $`n`$ large we have
```math
  b<b_k,\qquad
  Y-\mathcal D(Y)\preceq b(\mathcal D(A)-A),\qquad
  E=b\mathcal D(A)+\mathcal D(Y)\succeq0.
```
Consequently
```math
 \widehat U_n\preceq Z+E,\qquad
       Z=(b_k-b)A+\widehat Z_n,\qquad 0\preceq Z\preceq\widehat U_n.
```
Here $`Z`$ is completely positive and $`E`$ is nonnegative
diagonal. The difference in the upper bound annihilates $`w`$,
so after scaling it annihilates the all-ones vector. Its trace
pairing with $`K`$ is therefore nonnegative.

Write $`m_E`$ for the scaled objective of $`E`$, equal to its
scaled trace and $`O(r^n)`$ by (9). The scaled $`Z`$ has
objective $`M-m_E`$ and pairing with $`W`$ at most one. Applying
(5) to both gives
```math
       \operatorname{Tr}(KX)/M^d\le
            \frac{(M-m_E)^d+m_E}{M^d}.                              \tag{10}
```
Fix $`0<D<1`$ with $`r<(\lambda e^{-\epsilon})^D`$.
This right side is convex in $`d`$, equals one at one, and
is at most $`1+e^{-c_2 n}`$ at $`D`$ for some $`c_2>0`$
by (7).

### Mixing with a diagonal matrix

Use (8) up to $`D`$ and interpolate (10) linearly between
$`D`$ and one. We obtain
```math
      \operatorname{Tr}(KX)\le M^d(1+\eta_n d(1-d))
```
with a uniform $`\eta_n>0`$ decaying exponentially.
Take any trace-one nonnegative diagonal matrix $`X_0`$, which
is completely positive and passes the tests by (5).
Set $`u=1/M`$ and $`p=2\eta_n/(1-u)^2`$. For all large $`n`$
this is in $`[0,1]`$ by (7). The second derivative of $`x^d`$
on $`[u,1]`$ is at most $`-d(1-d)`$, giving
```math
 (1-p+pu)^d\ge1-p+pu^d+\tfrac12 d(1-d)p(1-p)(1-u)^2
             =(1-p)(1+\eta_n d(1-d))+pu^d .
```
Thus $`(1-p)X+pX_0`$ satisfies all (2) with its own objective.
It retains all the imposed complete positivity constraints by
convexity. The relative loss is at most $`p`$, exponentially
small. This proves the general lower bounds. The upper bounds
from the contraction theorem still hold on adding tests.
In particular the stronger conclusion (12) of that theorem
remains valid.

## Rectangular tests at the exact Lovász value

Under [the strict condition for a nonnegative optimizer](contractions.md#exact-theta-value-for-a-nonnegative-optimizer)
use the exact matrix, with all $`b_j=1`$, $`\pi=1`$,
$`Z_n=0`$ and $`M=\lambda^n`$. In this section tilde denotes
the same congruence on any number of coordinates with no
restriction or trace division. For a product of positive
semidefinite one-letter factors $`U_i`$ use the bound
```math
 \operatorname{Tr}\left(K\bigotimes_i\widetilde U_i\right)
    \le \operatorname{Tr}\left(W_T\bigotimes_{i\in T}\widetilde U_i\right)
         \prod_{i\in S} B_{\widetilde U_i}^d
                          \operatorname{Tr}(\widetilde U_i)^{1-d}.
                                                               \tag{11}
```
Indeed for each rank-one choice on $`S`$ apply the defining
bound on $`D_i`$ in the rectangular test, multiplicativity of
the $`p'`$-norm and
$`\|z\|_{p'}^2\le\|z\|_1^{2d}\|z\|_2^{2(1-d)}`$.
Sum by Hölder in each decomposition and then use $`\sum_i E_i=W_T`$.

For every product of factors $`\Phi_j,T_{j+1},\Phi_j-T_{j+1}`$
or $`I`$, the pairing with $`W_T`$ in (11) is at most one.
Indeed each of the first three is bounded above in positive
semidefinite order by $`I+x_{j+1}(B-I)`$. This matrix is
entrywise nonnegative with unit diagonal and zeros on graph
edges, so after replacement and scaling we have a Schrijver
candidate. The same comparison bounds each one-letter scaled
trace by one. The terminal trace
$`v=\operatorname{Tr}(\widetilde\Phi_k)`$ is strictly smaller
than one since $`\Phi_k=(1-h_k)R+h_k B`$ and every
$`\lambda a_i^2<1`$ by the strict condition on singletons.

Split $`Y_n`$ in (6) into the telescoped products used for
(8). Apply (11) to the terminal term and each of these products.
After division by $`\lambda^{nd}`$ the sum of bounds is convex
in $`d`$ for fixed split and $`W_T`$, being a nonnegative sum of
exponentials. Ignore zero terms. At zero it equals
$`\operatorname{Tr}((I_S\otimes W_T)X)\le1`$, since we retain
the actual pairing in (11). At $`D`$ the residual terms together
contribute at most $`O(n(r/\lambda)^{nD})`$, since their
ordinary factors have cost at most $`r`$ and each product has
one exceptional factor of bounded cost. The terminal contribution
is at most
```math
        (v^{1-D})^{|S|}\lambda^{-D|T|}
                     \le\max(v^{1-D},\lambda^{-D})^n.
```
Thus the sum at $`D`$ is exponentially small, proving (2) for
$`0\le d\le D`$ when $`n`$ is large.

For $`D\le d\le1`$ use the upper bound before (10).
Now $`\mathcal D(Y)=0`$ and $`\mathcal D(A)=\lambda^n I`$
since there was no restriction. Apply (11) to its two terms
to bound the normalized trace by
```math
         (1-b)\lambda^{-d|T|}v^{(1-d)|S|}
                               +b\lambda^{n(1-d)}.
```
This expression is convex in $`d`$, at most one at one, and
exponentially small at $`D`$ since $`b=O((r/\lambda)^n)`$.
The proof is uniform in the split and all test data.

## Enlarging the class of test matrices

Suppose $`X`$ is not completely positive. Separation from the
[closed cone](contractions.md#statement) gives a real symmetric
matrix $`Q`$ with $`y^\top Qy\ge0`$ for all $`y\ge0`$ and
$`\operatorname{Tr}(QX)<0`$. For any $`\epsilon>0`$, choose
$`\delta>0`$ small enough that $`K=J-\delta Q`$ has nonnegative
entries and $`K\succeq-\epsilon I`$. Then
```math
      z^*Kz\le |z|^\top K|z|\le\|z\|_1^2,\qquad
                    \operatorname{Tr}(KX)>M .
```
Since $`\|z\|_1^2\le N\|z\|_2^2`$, the scaled matrix
$`N^{d-1}K`$ satisfies (1) with $`W=I`$ and still has minimum
eigenvalue at least $`-\epsilon`$ for $`0<d<1`$. It violates
(2) for $`d`$ sufficiently close to one by continuity. Thus
every surviving candidate is completely positive. Its zeros
force each nonnegative vector in its decomposition to have
independent support, giving $`M\le\alpha(F)`$ as claimed.

## Odd cycles

For $`G=C_q`$, $`q\ge5`$ odd, let $`\lambda=\vartheta(C_q)`$.
The [one-letter matrices](contractions.md#odd-cycles) give
$`\vartheta'(C_q^n)=\lambda^n`$ by tensoring, and meet both
nonnegative hypotheses in the contraction argument. Let $`L_n`$
denote either $`L(C_q^n)`$ or its further restriction by all
the certificate tests on at most $`\delta n`$ coordinates, for
some sufficiently small fixed $`\delta>0`$. Then for $`q\ge7`$
there are constants $`a_q,b_q>0`$ with
```math
      e^{-a_q n}\le 1-\frac{L_n}{\lambda^n}
                                \le e^{-b_q n}
```
for all sufficiently large $`n`$. The deficit is positive at
every length. At $`q=5`$ the same conclusions hold along odd
lengths, and the deficit vanishes for even lengths.

Indeed for odd $`q\ge7`$ the degree of
$`x=\cos(\pi/q)`$ is $`\varphi(2q)/2\ge3`$, by the cyclotomic
degree theorem and the quadratic equation of a primitive
$`2q`$-th root over the real field generated by $`x`$. All
the conjugates are real. The same holds for
$`\lambda=qx/(1+x)`$, an invertible rational transformation.
At least one conjugate therefore has a different absolute value,
so every $`\lambda^n`$ is irrational. For $`q=5`$ use
$`\lambda=\sqrt5`$, and repeat the two-letter pentagon code
$`\{(i,2i):i\in\mathbb Z/5\mathbb Z\}`$ at even lengths.

Whenever $`\lambda^n`$ is irrational it is separated from
the integer $`m=\alpha(C_q^n)`$ by at least a decaying
exponential. Choose a positive integer $`b`$ with $`b\lambda`$
an algebraic integer. The field norm of $`b^n(\lambda^n-m)`$
is a nonzero integer, while each conjugate has absolute value
at most $`D_q^n`$ for a fixed constant, since $`m\le\lambda^n`$.
The asserted lower bound on the deficit follows from (3),
and the upper bound follows from the simultaneous construction.
