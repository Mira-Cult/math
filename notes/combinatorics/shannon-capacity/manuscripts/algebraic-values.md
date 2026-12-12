# Algebraic values of the Shannon capacity

For every real algebraic number $`\gamma`$ there is an integer
$`m_0`$ such that, for each integer $`m\ge m_0`$, a connected
regular finite graph $`G`$ has
```math
          \Theta(G)=\gamma+m,\qquad
          \alpha(G^{\boxtimes n})\sim
                    c_G n^{-1/2}(\gamma+m)^n
                    \quad (c_G>0).
```
The construction has strict inequality
$`\alpha(G^{\boxtimes n})<(\gamma+m)^n`$ for every $`n>0`$.
It uses just two fixed 32-vertex graphs, disjoint union and strong
product, with a final operation preserving independence numbers
to ensure connectedness and regularity. We give a simpler
explicit family for the rational case.

For every real algebraic $`\gamma>1`$ the
[power construction](#exact-powers-without-translation)
also realizes $`\gamma^k`$ exactly for **every sufficiently large**
integer $`k`$, with the same strictness and $`n^{-1/2}`$ loss
in finite powers for each fixed $`k`$. The order can be
$`\gamma^k+O(\gamma^{\varepsilon k})`$ for connected graphs
or $`2\gamma^k+O(\gamma^{\varepsilon k})`$ for connected regular
graphs, for any fixed $`0<\varepsilon<1`$. Both leading
constants are optimal. The [surplus bound](#the-cost-in-additional-vertices)
improves both error terms to $`\exp(O_\gamma(\sqrt{k}))`$
when the minimizing argument may vary. We also realize all sufficiently large
integer multiples of every positive real algebraic number.

Nitay Lavi and Igal Sason asked in
[*Advances in the Shannon Capacity of Graphs*, §8, item 1](https://arxiv.org/pdf/2509.24600v3#page=44), also published in [AIMS Mathematics (2026)](https://doi.org/10.3934/math.2026111),
whether a graph can have rational nonintegral capacity.
In particular the construction answers that question affirmatively.
It also applies to
$`\gamma=7\cos(\pi/7)/(1+\cos(\pi/7))`$, the Lovász bound for
the seven-cycle, since this cosine is half the sum of two roots of
unity. This realizes translates and powers of that bound on **other graphs**.
The argument gives no equality between capacity and the Lovász bound
for the seven-cycle itself.

The underlying mechanism is a mixed product in which opposite
factors pair off exactly. The exponential rate of a polynomial
of such factors is the minimum of a one-variable Laurent polynomial.
The loss at finite lengths is controlled by the fluctuations in
the imbalance of the two factors.

All graphs are finite simple confusability graphs. Distinct
nonadjacent vertices are separated. Two vertices of a strong
product are separated if some coordinate separates them.
Write $`\alpha`$ for independence number, $`\Theta(G)=
\lim_n\alpha(G^{\boxtimes n})^{1/n}`$ for Shannon capacity, and
use addition and multiplication for disjoint union and strong
product. Thus a positive integer coefficient means that many
disjoint copies. The unit is a single vertex.

## Complementary pairs

Let $`X`$ be vertex-transitive on $`N\ge1`$ vertices, and
$`Y=\overline X`$. Assume
```math
       \Theta(X)=\alpha(X)=a,\qquad
       \Theta(Y)=\alpha(Y)=b .
```
Then $`ab\le N`$, since a random automorphic image of an independent
set of size $`a`$ in $`X`$ meets a fixed clique of size $`b`$ in
expected size $`ab/N`$, at most one.

**Lemma.** For every $`i,j\ge0`$,
```math
 \alpha(X^iY^j)=N^{\min(i,j)}a^{(i-j)_+}b^{(j-i)_+}
   =\min_{a\le t\le N/b} t^i(N/t)^j.                       \tag{1}
```

Indeed mismatches in a pair of vertices separate in one of
$`X,Y`$, so the diagonal of $`XY`$ is an independent set of
size $`N`$. Pairing as many opposite factors as possible gives
the lower bound. For $`i\ge j`$, restrict each $`Y`$ coordinate
to an independent random automorphic image of a fixed clique
of size $`a`$ in $`Y`$. Each word survives with probability
$`(a/N)^j`$. The surviving words of any code project injectively
to a code in $`X^i`$, since a clique never separates. At most
$`a^i`$ words survive, by the capacity hypothesis. Taking
expectations gives the matching upper bound. Interchanging the
graphs treats $`j\ge i`$.

For every nonzero polynomial $`P`$ with nonnegative integral
coefficients it follows that
```math
        \Theta(P(X,Y))=\min_{a\le t\le N/b}P(t,N/t).          \tag{2}
```
For each power $`n`$, expand $`P^n`$ and substitute (1)
termwise, using distributivity and additivity of $`\alpha`$.
This gives the independence number exactly, and bounds it by
$`P(t,N/t)^n`$ for any one common $`t`$ in the interval.

For the reverse bound suppose $`a<N/b`$ and choose a minimizer
$`t`$, writing $`R=P(t,N/t)`$. Draw $`n`$ independent monomials
$`x^i y^j`$, with probabilities $`P_{ij}t^i(N/t)^j/R`$, where
$`P_{ij}`$ are the coefficients. Let $`S_n`$ be the sum of their
differences $`i-j`$. The exact expansion just given says
```math
 \frac{\alpha(P(X,Y)^n)}{R^n}=
 \mathbb E\!\left[(a/t)^{(S_n)_+}
                  (bt/N)^{(-S_n)_+}\right].                 \tag{3}
```

The mean of one difference is the derivative of
$`\log P(e^s,Ne^{-s})`$ at $`s=\log t`$. At an interior
minimum it is zero. At the left endpoint it is nonnegative and
$`a/t=1`$, and at the right endpoint it is nonpositive and
$`bt/N=1`$. In every case the logarithm of the integrand,
divided by $`n`$, tends to zero in probability by the law of
large numbers. Thus for every $`\epsilon>0`$ the expectation
is at least $`e^{-n\epsilon}(1-o(1))`$. This proves (2).
If $`a=N/b`$, (1) already gives equality at every power.

## The binary pair

We use the binary orthogonality graphs of [Julius A. Zeiss,
arXiv:2610.41977v1, Appendix E.1,
Lemma E.1](https://arxiv.org/pdf/2610.41977v1), passing from his
distinguishability convention to our confusability convention.
His $`U_d`$ is our $`Y`$. Lemma E.1 supplies both capacity
equalities below. Proposition E.2 treats the balanced $`d=8`$
pair via spectral interpolation in a different graph operation.
Here are direct verifications for completeness.

For even $`d\ge6`$ use all odd-weight vectors $`x\in\mathbb F_2^d`$.
Join distinct $`x,y`$ in $`X`$ if $`x\cdot y=1`$, and let
$`Y=\overline X`$. Then
```math
              N=2^{d-1},\qquad a=d,\qquad b=2^{d/2-1}.
```
These graphs are vertex-transitive. For $`x\cdot y=0`$,
the map $`u\mapsto u+(u\cdot v)v`$, with $`v=x+y`$, sends
$`x`$ to $`y`$ and preserves the dot product, since
$`v\cdot v=0`$. For distinct $`x,y`$ with $`x\cdot y=1`$
there is a common orthogonal odd vector, since $`x,y,\mathbf1`$
are then linearly independent. Use two such maps.

The standard basis is independent in $`X`$. The matrix $`x\cdot y`$
over $`\mathbb F_2`$ has rank at most $`d`$, diagonal one, and
zeros at separated pairs. Its tensor powers restrict to identity
matrices on codes, giving $`\alpha(X^n)\le d^n`$.

In $`Y`$ an independent set of size $`b`$ is
```math
 e_d+\operatorname{span}_{\mathbb F_2}
             \{e_{2i-1}+e_{2i}:1\le i\le d/2-1\}.
```
For the upper bound let $`M_{xy}=(-1)^{x\cdot y}`$ over the reals,
$`J`$ the all-ones matrix and $`T`$ the permutation matrix of
$`x\mapsto x+\mathbf1`$. Summing characters over the odd vectors
gives
```math
      MT=TM=-M,\qquad M^2=N(I-T).
```
Indeed the sum of $`(-1)^{w\cdot y}`$ over odd $`y`$ is $`N`$
at $`w=0`$, $`-N`$ at $`w=\mathbf1`$ and zero otherwise,
by pairing vectors differing at two indices where $`w`$ differs.
Consequently
```math
             B=(J+M)/b+I-T\succeq J/b.
```
On the fixed subspace of $`T`$ the difference vanishes, and
on the negative eigenspace $`M^2=2NI=4b^2 I`$.
The diagonal of $`B`$ is one. At separated pairs of $`Y`$
the entries vanish because $`M_{xy}=-1`$ and $`x+\mathbf1`$
is orthogonal to $`x`$. Thus $`B^{\otimes n}\succeq
J^{\otimes n}/b^n`$ restricts to an identity on every code.
Testing the restricted inequality on the all-ones vector gives
$`\alpha(Y^n)\le b^n`$.

## Prescribing a denominator

Take $`d=6`$, so $`(a,b,N)=(6,4,32)`$. For integers
$`q\ge2`$, $`1\le r<q`$, put $`p=6q+1`$ and take
```math
            G= rq X^2 + (32q^2-2rp)X + p^2Y .
```
All coefficients are positive integers. By (2), the capacity
is the minimum on $`[6,8]`$ of
```math
          F(t)=rq t^2+(32q^2-2rp)t+32p^2/t .
```
This function is strictly convex and $`F'(p/q)=0`$, so
```math
  \boxed{\Theta(G)=64pq-rp^2/q
               =384q^2+(64-36r)q-12r-r/q.}
```
Choosing $`r=1`$ yields reduced denominator $`q`$ and gives
$`3159/2`$ at $`q=2`$. More generally all fractional parts
$`(q-r)/q`$ occur, on graphs of order $`O(q^2)`$. Adding
isolated vertices increases the capacity by their number
by (2). Hence every sufficiently large rational of any prescribed
denominator occurs. A nonintegral rational has no positive
integer power in $`\mathbb Z`$, so no finite power of $`G`$
attains capacity.

All these graphs may be made connected by adding one universal
vertex. In every power replace occurrences of that vertex by a
fixed old vertex. This preserves all separations and is therefore
injective on every code, so it preserves every independence
number of a power as well as the capacity.

For a smaller standalone example take $`G=3X^2+14X+75Y`$
on $`5920`$ vertices. Then
```math
        \Theta(G)=\min_{6\le t\le8}(3t^2+14t+2400/t)
                 =1760/3 ,
```
by differentiation at $`t=20/3`$.

### Connected regular realizations

Every nonempty polynomial graph $`P(X,Y)`$ here
admits a connected regular replacement with the same independence
numbers in all powers. Each monomial copy is regular, say of
degree $`d_i`$, because closed neighborhoods multiply in strong
products. Take $`D`$ a common multiple of the integers $`d_i+1`$.
Replace every vertex of the corresponding copy by a clique of
size $`D/(d_i+1)`$, replacing each edge by all edges between
its cliques. Every vertex now has degree $`D-1`$. Join two
copies of this regular graph by adding all edges across copies.
The result is connected and regular. It contains the original
graph as an induced subgraph by taking one vertex of each clique
in the first copy. Conversely, projecting both copies and every
clique to the original vertices preserves separation. Applying
these maps coordinatewise proves the assertion for all powers.

## Prescribing an algebraic number up to translation

By (2) it suffices to construct a Laurent polynomial $`P(t)`$
with nonnegative integral coefficients, having only one
negative power $`t^{-1}`$ with coefficient divisible by $`32`$,
whose minimum on $`[6,8]`$ is $`\gamma+m`$. Replace $`t`$
by $`X`$, $`32/t`$ by $`Y`$, and constants by isolated vertices.
We will arrange $`P'(u)=0`$ at some $`u\in(6,8)`$. With these
coefficient signs, positive $`t^{-1}`$ coefficient ensures
strict convexity on the positive half-line.

Let $`K=\mathbb Q(\gamma)\subset\mathbb R`$ have degree $`n`$.
First choose a generator $`v\in K\cap(6,8)`$ with the following
property. For its monic minimal polynomial $`g`$, the coefficients
of $`g^2`$ are strictly positive in every degree except one,
with the coefficient of $`t^1`$ strictly negative.
Indeed for sufficiently large $`L`$ the polynomial
```math
                 (t-7)^2(t+L)^{2n-2}
```
has exactly these signs. In each degree at least two the
largest power of $`L`$ comes from $`t^2(t+L)^{2n-2}`$.
Thus the signs persist when one root of $`g`$ is sufficiently
close to $`7`$ and the others are sufficiently close to $`-L`$.

Such $`v`$ exists by elementary interpolation. Prescribe
distinct target values near those numbers at the conjugates
of $`\gamma`$, giving real targets at real conjugates and
conjugate targets at conjugate pairs. Interpolate by a
polynomial of degree $`<n`$ with real coefficients, real
by uniqueness. Approximate its coefficients by rationals
closely enough that the values are still distinct and have
the required proximity. Its value $`v`$ at $`\gamma`$ has
$`n`$ distinct conjugates, and hence generates $`K`$.

We next perturb $`v`$ so that some **integral** polynomial
has value $`\gamma`$ and zero derivative there. Write
$`v=\beta/a`$, with $`a`$ a positive integer and $`\beta`$
an algebraic integer generating $`K`$. Let $`h\in\mathbb Z[t]`$
be the monic minimal polynomial of $`\beta`$. Take a sufficiently
large positive integer $`C`$, divisible by $`a`$ and by all
denominators in expressions of $`\gamma`$ and $`1/h'(\beta)`$
as rational polynomials in $`\beta`$. Such expressions exist
as $`h'(\beta)\ne0`$ in $`K`$. Set
```math
       u=v+\frac1{Ca},\qquad
       F(t)=C^n h(at-1/C)\in\mathbb Z[t].
```
Here $`F(u)=0`$. Increasing $`C`$ through multiples as necessary,
$`6<u<8`$ and $`F^2`$ still has the indicated coefficient signs,
since its roots are those of $`g`$ shifted by $`1/(Ca)`$,
with an irrelevant positive scaling of the square.

All nonconstant coefficients of $`F`$ are divisible by $`C`$
and $`F(0)\equiv(-1)^n\pmod C`$, by monicity of $`h`$.
Thus $`F(t)=(-1)^n+C R(t)`$ for an integral polynomial $`R`$.
Evaluating at $`u`$ shows $`1/C\in\mathbb Z[u]`$. Consequently
$`\beta=au-1/C`$, $`\gamma`$, and
```math
          1/F'(u)=1/(a C^n h'(\beta))
```
all belong to $`\mathbb Z[u]`$. Choose integral polynomials
$`B,D`$ with $`B(u)=\gamma`$ and $`D(u)=1/F'(u)`$. Put
```math
             H=B-B'DF .
```
Then $`H\in\mathbb Z[t]`$, $`H(u)=\gamma`$ and $`H'(u)=0`$.

Finally, if $`H\ne0`$, enlarge the degree of $`F^2`$ to at least
$`\deg H+1`$, if necessary, by multiplying repeatedly by
$`M+t`$ with $`M`$ a sufficiently large positive integer
at each step. In the preexisting degrees the signs are
unchanged for large $`M`$, and the new leading coefficient
is positive. Denote the resulting polynomial by $`J`$.
It still has a double zero at $`u`$, and all its coefficients
outside degree one are positive. Thus
```math
           P(t)=H(t)+32k\,J(t)/t+m
```
has the required signs and divisibility for a sufficiently
large positive integer $`k`$ and then all sufficiently large
integers $`m`$. Both correction terms have derivative zero
at $`u`$, and $`P(u)=\gamma+m`$. This proves the assertion.

## Finite powers

Choose $`k`$ large enough that the coefficient of $`t`$ is strictly
positive and $`m_0`$ large enough for the constant term also to be
strictly positive. We use a positive coefficient of $`t^{-1}`$
by construction. In (3), the single-step difference $`D`$ now
has $`0,1,-1`$ in its support, mean zero because $`u`$ is an
interior minimizer and variance $`\sigma^2>0`$. Both bases
$`\rho=6/u`$ and $`\tau=u/8`$ are strictly less than one.
The event of $`n`$ steps equal to $`1`$ has positive probability.
Thus (3) is strictly less than one at each positive length.

In fact for each fixed integer $`s`$,
```math
      \sqrt n\,\Pr(S_n=s)\longrightarrow
                   (2\pi\sigma^2)^{-1/2},
```
with a uniform upper bound over $`n`$ and $`s`$.
To see this, put $`\phi(v)=\mathbb E e^{ivD}`$.
By the support condition, $`|\phi(v)|<1`$ for $`0<|v|\le\pi`$.
Near zero,
$`\phi(v)=1-\sigma^2 v^2/2+O(|v|^3)`$, so
$`|\phi(v)|\le e^{-\eta v^2}`$ throughout $`[-\pi,\pi]`$
for some $`\eta>0`$. Orthogonality of exponentials gives
```math
 \sqrt n\,\Pr(S_n=s)=\frac1{2\pi}
 \int_{-\pi\sqrt n}^{\pi\sqrt n}
 \phi(v/\sqrt n)^n e^{-ivs/\sqrt n}\,dv .
```
Dominated convergence with majorant $`e^{-\eta v^2}`$ proves
the assertions. Summing over $`s`$ with the two summable geometric
tails in (3) gives the stated asymptotic with
```math
 c_G=\frac{1-\rho\tau}{(1-\rho)(1-\tau)\sqrt{2\pi\sigma^2}} .
```
Both the universal vertex and the connected regular replacement
preserve the calculation.

Conversely every capacity obtained by evaluating a nonzero
polynomial with nonnegative integral coefficients on this pair
is algebraic. A boundary minimum in (2) is rational. At an interior
minimum either the Laurent polynomial is constant or its nonzero
derivative has a positive root there. Such a root is algebraic.
Thus, modulo integer translations, even this one family realizes
exactly the real algebraic numbers.

## Exact powers without translation

For every **real algebraic number $`\gamma>1`$**, all sufficiently
large integer powers $`\gamma^k`$ occur exactly as Shannon
capacities of finite connected regular graphs. In particular
$`\gamma=7\cos(\pi/7)/(1+\cos(\pi/7))`$ occurs as the normalized
rate of a block of $`k`$ letters for every sufficiently large
$`k`$. It remains open here whether that number is
itself the capacity of a graph. The construction gives no comparison
with $`C_7^{\boxtimes k}`$.

We use the construction above and (2), again with
$`(a,b,N)=(6,4,32)`$. Write $`n=[\mathbb Q(\gamma):\mathbb Q]`$
and let $`\gamma_0=\gamma,\gamma_1,\ldots,\gamma_{n-1}`$
be the conjugates. Fix $`c>0`$ with $`8^c<\gamma`$ and take
$`L>100n`$ so large that $`L^c>\max_i|\gamma_i|`$. All choices
up to the choice of $`k`$ below are fixed independently of $`k`$.

### Integral lifts of small degree

As in the preceding interpolation argument choose
$`v=\beta/a\in(6,8)`$ generating $`\mathbb Q(\gamma)`$, with
the other conjugates in the disk of radius one about $`-2L`$.
Here the new $`a`$ is a positive integer and $`\beta`$ is an algebraic
integer with monic minimal polynomial $`h`$. Let $`D\ge2`$ be
an integer divisible by $`a`$ such that
$`D\gamma,D/h'(\beta)\in\mathbb Z[\beta]`$.
Choose $`m`$ so large that $`n/m<c`$, and take
```math
 C=D^m,\quad u=v+1/(Ca),\qquad F(t)=C^n h(at-1/C).
```
Increase $`m`$ as needed so $`u_0=u\in(6,8)`$ and its other
conjugates $`u_i`$, indexed by the embeddings sending
$`\gamma`$ to $`\gamma_i`$, have real parts less than $`-L`$.
As before $`F\in\mathbb Z[t]`$, $`F(u)=0`$ and
$`1/C,\beta=au-1/C,1/F'(u)\in\mathbb Z[u]`$.
The first two of these elements have integral polynomial
representatives of degree at most $`n`$, by
$`F(t)=(-1)^n+C R(t)`$.

Now $`(D\gamma)^k`$ is an integral polynomial of degree less
than $`n`$ in $`\beta`$ by reduction modulo the monic polynomial
$`h`$. Also
```math
          D^{-k}=D^{m\lceil k/m\rceil-k}(1/C)^{\lceil k/m\rceil}.
```
Consequently $`\gamma^k`$ has a representative
$`B_k\in\mathbb Z[t]`$ at $`u`$ of degree at most
$`n\lceil k/m\rceil+n(n-1)`$. Fix an integral representative
$`E`$ of $`1/F'(u)`$. The integral polynomial
```math
                  H_k=B_k-B_k' E F
```
has degree at most $`(n/m)k+O(1)`$. At every $`u_i`$, it has
value $`\gamma_i^k`$ and derivative zero. This degree estimate
is why we used a large fixed power $`D^m`$ in the perturbation.

### A positive real interpolant

Put $`r=\lfloor ck\rfloor`$. We construct real Laurent polynomials
in degrees $`-1,\ldots,r+2n-3`$ with the same values and
derivatives as $`H_k`$, and with all coefficients tending
uniformly to $`+\infty`$.

Let
```math
 W(t)=\prod_{i\ne0}(t-u_i)^2,\qquad
 \mu=1-uW'(u)/W(u)=1-\sum_{i\ne0}2u/(u-u_i).
```
Every coefficient of $`W`$ is positive, since each real root
is negative and every nonreal conjugate pair has negative real
part. The formula and $`L>100n`$ imply $`0<\mu\le1`$.
For $`r\ge3`$, choose probabilities $`p_0,\ldots,p_r`$ of mean
$`\mu`$ with each $`p_j\ge\mu/(r(r+1))`$. Start with that amount
at each index, add $`\mu/2`$ at index one and put all remaining
mass at zero. Then
```math
       Q(t)=\frac{uW(t)}{tW(u)}\sum_{j=0}^{r} p_j(t/u)^j
```
has $`Q(u)=1`$, $`Q'(u)=0`$, and double zeros at every $`u_i`$
for $`i\ne0`$. Every coefficient in the indicated range is at
least $`c_0 r^{-2}u^{-r}`$ for a fixed $`c_0>0`$, since each
degree receives at least one positive product. Thus the
coefficients of $`\gamma^k Q`$ tend uniformly to infinity,
by $`\gamma>8^c`$.

For $`i\ne0`$, let $`L_i`$ be the square of the Lagrange basis
polynomial at $`u_i`$ on all $`n`$ nodes. Thus $`L_i(u_i)=1`$
and $`L_i`$ has double zeros at all other nodes. Define
```math
 T_i(t)=(t/u_i)^{r-2} L_i(t)
       \left[1-\big((r-2)/u_i+L_i'(u_i)\big)(t-u_i)\right].
```
This has degree at most $`r+2n-3`$, value one and derivative zero
at $`u_i`$, and double zeros at all the other nodes. Every
coefficient of $`\gamma_i^k T_i`$ is
$`O(r|\gamma_i|^k |u_i|^{2-r})=o(1)`$, since
$`|u_i|^c>L^c>|\gamma_i|`$. Therefore
```math
            S(t)=\gamma^k Q(t)+\sum_{i\ne0}\gamma_i^k T_i(t)
```
has all the required values and derivatives. It is real since
the terms for nonreal nodes come in conjugate pairs. Its
coefficients in every indicated degree grow uniformly to infinity.

### Rounding

Since $`n/m<c`$, the polynomial $`H_k`$ is within the degree
bound for large $`k`$. The ordinary polynomial $`t(S-H_k)`$
vanishes to order at least two at every root of $`F`$. Write
$`t(S-H_k)=F^2 U`$ with $`U`$ real of degree at most $`r-2`$.
Round its coefficients to the nearest multiples of $`32`$, giving
$`U_0`$. Then
```math
                 P_k(t)=H_k(t)+F(t)^2 U_0(t)/t
```
has integral coefficients, with coefficient at $`t^{-1}`$
divisible by $`32`$. Each coefficient differs from that of $`S`$
by at most $`16\sum_j |[t^j]F^2|`$, independent of $`k`$.
All the indicated coefficients are therefore positive for large
$`k`$. In particular $`P_k`$ is strictly convex for $`t>0`$.
Since $`P_k(u)=\gamma^k`$ and $`P_k'(u)=0`$, its minimum on
$`[6,8]`$ is $`\gamma^k`$. Substituting $`X`$ for $`t`$ and $`Y`$
for $`32/t`$ in the sense of (2), and applying the connected
regular replacement, proves the claim. Positivity in degrees
$`-1,0,1`$ gives the same inverse square-root loss in finite
powers as in the translation theorem.

### Further consequences of the same interpolation

The same argument gives $`l\gamma`$ itself as a graph capacity
for every sufficiently large positive integer $`l`$, for any
fixed positive real algebraic $`\gamma`$. To see this without
a new degree estimate, choose $`u,F`$ as above with
$`L>100n`$ and fix a sufficiently large $`r`$. No condition
$`8^c<\gamma`$ is needed here. Use the integral stationary lift
$`H=B-B'EF`$ for $`\gamma`$ as in the translation argument.
The main coefficients of $`\gamma Q`$ are at least
$`c_0\gamma r^{-2}u^{-r}`$, whereas the corrections
$`\gamma_i T_i`$ are $`O(r|u_i|^{2-r})`$. The latter are smaller
since $`|u_i|>u`$. Thus the fixed interpolant
$`S=\gamma Q+\sum_{i\ne0}\gamma_iT_i`$ has all positive coefficients.
Round $`lS`$ against $`lH`$ as above with bounded
error independent of $`l`$. Together with the power result this
covers both multiplicative and additive rescaling, without
yielding an operation for dividing capacities by integers.

Returning to $`\gamma>1`$, we give exact power witnesses of nearly
minimum order.
For any fixed $`\epsilon>0`$, one may take connected graphs on
```math
         \gamma^k+O(\gamma^{\epsilon k})
```
vertices for all sufficiently large $`k`$, dropping the regularity
requirement. Assume $`0<\epsilon<1`$. In the power proof use
$`\delta_k=\gamma^k-b_k`$ instead of $`\gamma^k`$, with
$`b_k=\lfloor\gamma^k-\gamma^{\epsilon k/2}\rfloor`$.
Choose $`c>0`$ so small that $`32^c<\gamma^{\epsilon/2}`$.
Choose $`L`$ as before, with $`L^c>\max_i|\gamma_i|`$,
including $`\gamma_0=\gamma`$. Replace $`H_k`$ by $`H_k-b_k`$.
Using $`\delta_k`$ in the main term still gives divergent positive
coefficients. All other terms now involve $`\gamma_i^k-b_k`$,
whose magnitudes are at most $`2(\max_j|\gamma_j|)^k`$, so
these corrections still tend to zero. The resulting polynomial
graph has order at most
```math
     \delta_k\max\{8,(32/6)^{r+2n-3}\}=O(\gamma^{\epsilon k}).
```
Indeed for a term $`p_jt^j`$, $`j\ge0`$, the ratio of graph order
to value at $`u`$ is $`(32/u)^j`$, and for $`p_{-1}/t`$ the ratio
is $`u`$. Finally add $`b_k`$ isolated vertices by (2) and one
universal vertex to ensure connectivity.

### Nearly minimum order even with regularity

In fact, for every $`0<\varepsilon<1`$ we can also take the
**connected regular** realizations of $`\gamma^k`$ to have
```math
    2\gamma^k+O(\gamma^{\varepsilon k})\ \text{vertices},\qquad
    \alpha(G_k)\ge\gamma^k-O(\gamma^{\varepsilon k}).
```
The leading constant two is necessary. In a $`D`$-regular graph
on $`M`$ vertices with $`D>0`$, pick a uniform edge independently
in each of $`n`$ coordinates. The product is a clique containing
each word with probability $`(2/M)^n`$. It meets an independent
set in at most one word, so $`\Theta\le M/2`$.

To construct the regular graphs, apply the preceding order
estimate with $`\eta=\min(\varepsilon,1/3)`$ in place of
$`\varepsilon`$, stopping just before the universal vertex.
The resulting graph $`H`$ consists of a graph $`J`$ on
$`s=O(\gamma^{\eta k})`$ vertices and $`b=b_k`$ additional
isolated vertices. For large $`k`$, $`b>2s(s+3)+2s+8`$.

Make two copies of $`H`$, indexed by $`0,1`$. Join each vertex
to its copy and replace each old edge by all four edges between
the corresponding pairs. A vertex over an old vertex $`x`$
of degree $`d_x`$ now has degree $`2d_x+1`$. We aim at degree
$`2h+1`$, where $`h=s+3`$. Add only edges between the two
copies. For each $`x\in J`$, choose a set $`B_x`$ of
$`2(h-d_x)`$ of the $`b`$ isolated labels. Choose the sets
disjoint, possible since $`b>2sh`$. Join $`x`$ in each copy
to these labels in the opposite copy. Each label used now needs
$`2h-1`$ further edges per copy, and each unused one needs $`2h`$.

Label the $`b`$ isolates cyclically, placing all used labels
consecutively. On the labels form the graph joining cyclic
distances $`1,\ldots,h`$, then delete a matching of consecutive
pairs covering precisely the used labels. Their number is even.
This graph is connected since distances two and three remain.
For each of its edges add both corresponding edges between the
two copies. This completes every degree to $`2h+1`$, and the
whole graph is connected because each pair of copies is adjacent
and every $`B_x`$ is nonempty.

The first copy induces $`H`$, and projection onto the labels
of $`H`$ preserves separation. Hence the construction on
$`2(b+s)`$ vertices preserves all independence numbers of powers.
The $`b`$ independent vertices give the claimed one-copy bound.
This proves the order estimate with optimal leading constant.

### Simultaneous minimization

One can moreover choose a common minimizing argument $`u`$ for
every sufficiently large $`k`$, as in the proof. For any finite
collection of these graphs $`G_k`$ and any nonzero polynomial
$`Q`$ with nonnegative integer coefficients, (2) then gives
```math
         \Theta(Q(G_k:k\in I))=Q(\gamma^k:k\in I).
```
Indeed all their graph polynomials are simultaneously minimized
at $`u`$, and the regularizing replacements preserve all
independence numbers also after products and sums.

## The cost in additional vertices

Fix a real algebraic $`\gamma>1`$. For each sufficiently large
$`k`$ there is a polynomial graph on the binary pair of order
```math
              \gamma^k+\exp(O_\gamma(\sqrt{k}))
```
with capacity $`\gamma^k`$. The same order suffices for a
connected graph, and $`2\gamma^k+\exp(O_\gamma(\sqrt{k}))`$
for a connected regular graph. One can still have
$`\alpha\ge\gamma^k-\exp(O_\gamma(\sqrt{k}))`$, with
the strict finite-power loss as before.

For the **polynomial graphs** $`P(X,Y)`$ on this fixed binary pair
with nonnegative
integral coefficients there is a matching lower bound
$`\exp(\Omega_\gamma(\sqrt{k}))`$ on the surplus
$`|V(P(X,Y))|-\gamma^k`$ whenever $`\gamma^k`$ is nonintegral.
If one requires a fixed common minimizing argument in (2),
the surplus at these powers is at least exponential in $`k`$.
Thus for these sharper size estimates the freedom to move the
minimizing argument with $`k`$ matters.

### Moving the interpolation nodes

Use the power construction, now varying the interpolation nodes
with $`k`$. First fix an algebraic integer $`\beta`$ generating
$`\mathbb Q(\gamma)`$ for which the other conjugates have real
parts less than $`\beta-1`$, by the previous interpolation
argument and multiplication by a positive integer. Let $`h`$
be its monic minimal polynomial, and, as above, $`n=[\mathbb Q(\gamma):\mathbb Q]`$.
Choose an integer $`D\ge2`$
with $`D\gamma,D/h'(\beta)\in\mathbb Z[\beta]`$.
Put
```math
 m=\lceil M\sqrt k\rceil,\quad C=D^m,\quad
 B=7-\lfloor C\beta+1/2\rfloor,\quad
 u=C\beta+B+1/C .
```
Here $`M>0`$ is a fixed sufficiently large constant. Then $`6<u<8`$ for large $`k`$.

The polynomial
```math
           F(t)=C^{2n} h((t-B-1/C)/C)
```
has integer coefficients of magnitude $`C^{O(1)}`$, with
$`F(t)\equiv(-1)^n\pmod C`$. Indeed the leading monomial of
$`h`$ yields $`(C(t-B)-1)^n`$, and each lower one has a factor
$`C^2`$. Hence $`1/C`$ has an integral representative at $`u`$
of degree at most $`n`$, and $`\beta=(u-B-1/C)/C`$ one of
degree at most $`2n`$. Also $`1/F'(u)=1/(C^{2n-1} h'(\beta))`$
has an integral representative of degree bounded independently
of $`k`$, using $`D/h'(\beta)\in\mathbb Z[\beta]`$.
Here $`D`$ divides $`C`$, so $`1/D`$ has a representative
of degree at most $`n`$ as well. The stationary correction
$`B_k-B_k' E F`$ from the power construction thus gives a lift
of $`\gamma^k`$ of degree $`n\lceil k/m\rceil+O(1)`$.

Take $`r=\lceil\sqrt k\rceil`$ and choose $`M>2n`$ so large
that $`M\log D>1+\log\max_i|\gamma_i|`$.
The other nodes $`u_i`$ have real parts less than $`-C/2`$,
absolute values $`O(C)`$ and mutual distances bounded below
by constant multiples of $`C`$. Consequently every coefficient
in $`Q`$ in the specified range is at least
$`c_1 C^{-2n} r^{-2}8^{-r}`$, since the coefficients of $`W`$
are at least one, $`W(u)=O(C^{2n-2})`$, and $`\mu>1/2`$.

Take $`b_k=\lfloor\gamma^k-\exp(J\sqrt k)\rfloor`$ and use
$`\gamma^k-b_k`$ as target with $`J`$ a sufficiently large
fixed constant. The Lagrange polynomials have coefficients
$`C^{O(1)}`$ by their factored form, as do their derivatives
evaluated at the nodes. Thus each correction
$`(\gamma_i^k-b_k)T_i`$ has coefficients bounded by
```math
        r C^{O(1)}(\max_i|\gamma_i|)^k (C/2)^{-r}=o(1).
```
The rounding cost is at most $`C^{O(1)}`$, with exponent
independent of $`J`$. Taking $`J`$ sufficiently large ensures
that the main coefficients dominate this error. The resulting
polynomial graph has order at most
$`(\gamma^k-b_k)\max\{8,(32/6)^{r+2n-3}\}=\exp(O(\sqrt k))`$.
Add the $`b_k`$ isolated vertices as before.
All leading and trailing coefficients required in the finite-power
argument remain positive. The connected regular construction
applies because $`b_k`$ dominates every fixed power of this
new order bound for the smaller graph.

### Lower bounds for the polynomial family

Let $`G=P(X,Y)`$ have capacity $`\gamma^k\notin\mathbb Z`$,
write $`P=p_{00}+P_0`$ with $`P_0`$ having no constant
monomial, and put $`R=P_0(32,32)`$, $`d=\deg P_0`$.
Each nonconstant monomial evaluated at $`(t,32/t)`$,
$`6\le t\le8`$, is at most one quarter of its value
at $`(32,32)`$. Hence
```math
        |V(G)|-\gamma^k\ge3R/4,\qquad d\le\log_{32}R.
```

At $`t=8`$ both arguments are integral. At $`t=6`$,
$`32/t=16/3`$, so the denominator of an endpoint minimum
divides $`3^d`$. For any rational nonintegral power of
$`\gamma`$, write $`a`$ for the least positive integer with
$`\gamma^a`$ rational and $`\gamma^a=u/v`$ in lowest terms.
Division with remainder gives $`a\mid k`$ and the denominator
is $`v^{k/a}`$ with $`v>1`$. Thus an endpoint minimum already
forces $`d=\Omega_\gamma(k)`$.

Otherwise let $`t_0`$ be an interior minimizing argument.
The Laurent polynomial $`P_0(t,32/t)`$ cannot be constant
since its constant coefficient is integral. Its derivative
multiplied by $`t^{d+1}`$ gives a nonzero integer polynomial
vanishing at $`t_0`$, with coefficient magnitudes at most
$`dR`$. Remove any zero roots, and denote the absolute values
of its leading and constant coefficients by $`A,B`$.
In particular $`A t_0`$ and $`B/t_0`$ are algebraic integers,
by the polynomial and its reversal. Every conjugate $`t'`$
of $`t_0`$ satisfies
```math
            \max(|t'|,1/|t'|)\le 1+dR
```
by the elementary root bound in both directions.

If $`\gamma^k`$ is rational, $`(AB)^d\gamma^k`$ is an
algebraic integer and hence an integer. Thus
```math
                   v^{k/a}\le(AB)^d\le (dR)^{2d}.
```
If $`\gamma^k`$ is irrational, some conjugate $`\gamma'`$
of $`\gamma`$ satisfies
```math
       |\gamma^k-(\gamma')^k|\ge c_\gamma\gamma^k
```
for a constant $`c_\gamma>0`$ independent of $`k`$.
Indeed any conjugate with different modulus works for large
$`k`$. If all moduli agree, the absolute norm shows that
$`\gamma^n`$ is rational, so the ratios $`\gamma'/\gamma`$
are $`n`$-th roots of unity. One can choose a conjugate with
different $`k`$-th power. Extending the corresponding embedding
of $`\mathbb Q(\gamma^k)`$ to $`\mathbb Q(t_0)`$ yields
```math
      c_\gamma\gamma^k\le
      |P_0(t_0,32/t_0)-P_0(t',32/t')|
                 \le R+R(1+dR)^d .
```
In both cases $`k=O_\gamma((\log R)^2)`$. If the argument
$`t_0`$ is fixed, one can instead use fixed denominators
$`A,B`$ and fixed bounds on the conjugates and their inverses.
This gives $`k=O_{\gamma,t_0}(\log R)`$.

### A reduction for unrestricted graphs

There is also an obstruction that holds for **every** graph,
though it gives a weaker growth estimate. Suppose
$`s=|V(G)|-\Theta(G)`$. Then for some graph $`H`$ of order
at most $`2s`$ and integer $`a\ge0`$,
```math
                         \Theta(G)=a+\Theta(H).
```
Allow the empty graph of capacity zero. In fact $`G`$ and
$`H\sqcup I_a`$, where $`I_a`$ is edgeless, admit maps
preserving separation in both directions.

Choose an independent set $`I`$, possibly empty, maximizing
$`|I|-|N(I)|`$. Here $`N(S)`$ is the union of the open
neighborhoods of vertices in $`S`$. Let $`a=|I|`$ and
$`H=G-(I\cup N(I))`$. By Hall's theorem $`N(I)`$ can be
matched into $`I`$. Otherwise some $`T\subseteq N(I)`$
has fewer than $`|T|`$ neighbors in $`I`$, and removing
these neighbors from $`I`$ strictly increases the objective.
Mapping each vertex of $`N(I)`$ to its mate and fixing the
others preserves separation, and the reverse map is inclusion.
The capacity identity follows since isolated vertices add their
number to capacity, by expanding strong powers or using the
spectral minimum.

In $`H`$ every independent set $`J`$ has at least $`|J|`$
neighbors, since otherwise $`I\cup J`$ improves the objective.
This extends to every set $`S`$ by applying it to
$`S\setminus N_H(S)`$, whose neighbors lie in $`N_H(S)\setminus S`$.
Hall's theorem gives a permutation of $`V(H)`$ sending each
vertex to a neighbor. Its directed edges taken with weights
$`1/2`$ form a fractional clique cover of total weight
$`|V(H)|/2`$. Hence $`s=|N(I)|+|V(H)|-\Theta(H)\ge |V(H)|/2`$,
as asserted.

Two consequences illustrate the scope of this reduction.

* For each attainable fractional part $`x`$, let $`s_x`$
  be the smallest surplus of a graph with that fractional part
  of capacity. This minimum exists by discreteness. A minimizing
  graph can be taken to have at most $`2s_x`$ vertices by the
  reduction. Thus for every sufficiently large integer $`m`$
  the minimum order realizing $`m+x`$ is exactly $`m+x+s_x`$,
  by adding isolates. Under connectedness it is exactly one
  larger. A universal vertex suffices, and in a connected graph
  of surplus $`s_x`$ and order greater than $`\max\{1,2s_x\}`$ the set
  $`I`$ would be nonempty with nonempty neighborhood. Then
  $`H`$ would have smaller surplus and the same fractional part.
* Among $`1\le k\le K`$, the number of exponents for which
  $`\gamma^k`$ is nonintegral and some graph realizes it with
  surplus at most $`s`$ is bounded by
  ```math
          O_\gamma(1)+\sum_{j=0}^{\lfloor2s\rfloor}
                                  2^{\binom j2}.
  ```
  Indeed each such fractional part occurs on a graph of order
  at most $`2s`$, and the fractional parts of nonintegral powers
  are eventually distinct, as shown below. In particular the
  minimum surplus tends to infinity along nonintegral powers,
  and exceeds $`\frac12\sqrt{\log_2 K}`$ with at most $`o(K)`$
  exceptions among these exponents.

To see eventual distinctness, suppose
$`\gamma^k-\gamma^l`$ is an integer with $`1\le l<k`$.
Then $`\gamma`$ is an algebraic integer. If a conjugate has
different modulus, take the larger of the two moduli. It
exceeds one, so the corresponding difference of powers has
magnitude bounded below by a fixed positive multiple of this
larger modulus to power $`k`$. The other difference has strictly
smaller exponential rate. This contradicts equality under the
embedding for large $`k`$. Otherwise every conjugate ratio
$`\zeta=\gamma'/\gamma`$ has modulus one. If either power is
nonintegral it is irrational, and some embedding gives
```math
            (1-\zeta^k)\gamma^k=(1-\zeta^l)\gamma^l\ne0 .
```
But two numbers $`1-z`$ with $`|z|=1`$ on the same ray
from zero must coincide if both are nonzero. This follows by
intersecting the ray with the circle centered at one of radius
one. Equality would force $`\gamma^k=\gamma^l`$, a contradiction.
