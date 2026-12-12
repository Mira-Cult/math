# Entropy from unions of upward families on varying grounds

[Back to the collection overview](../README.md)


We give a class of inputs satisfying the sharp pair inequality in
[the random-family formulation](lift-pressure.md) of
Frankl's union-closed sets conjecture. We also obtain a conditional
version of the [sharp sparse entropy bound](sparse-tenth.md) for
every $`0<r<1/2`$.

Use logarithms and entropy in bits. A nonempty family $`A`$ on a
fixed finite set is **upward on its union** if
```math
x\in A,\quad x\subseteq y\subseteq U(A):=\bigcup A
 \quad\Longrightarrow\quad y\in A.
```
This includes singletons and intervals. Different input families
may have different unions.

For a list $`(A_j,\rho_j)_{1\le j\le t}`$ take the maximum $`m`$ of the
entropy of $`X_1\cup\cdots\cup X_t`$ over joint laws with $`X_j\in A_j`$
and marginal laws stochastically dominating $`\rho_j`$ on $`A_j`$. Thus
every increasing event for that marginal has probability at least
its $`\rho_j`$ probability. We allow **arbitrary** prescribed laws
$`\rho_j`$, with no positivity requirement.

Let $`(A,\rho)`$ be random with $`A`$ upward on its union. For $`t`$
independent copies of these data let $`M_t`$ be the expected value of
$`m`$, with the constraints imposed separately for each list. Put
```math
S=\mathbb E H(\rho),\qquad
 a=\max_i\mathbb E\rho\{x:i\in x\}.
```

**Theorem.**

* If $`\rho`$ is increasing on $`A`$ almost surely, then for all integers
  $`t\ge2`$,
  ```math
  M_t\ge t(1-a)^{t-1}S .                                   \tag{1}
  ```
  In particular this gives the required $`2(1-a)S`$ at two.
* For arbitrary prescribed laws, if $`a\le r<1/2`$ and $`r>0`$, let
  $`K`$ be independent with geometric law on $`1,2,\ldots`$ of mean
  $`\log(1/r)/h(r)`$, where $`h`$ is binary entropy. Then
  ```math
  \mathbb E M_K\ge S/h(r).                                \tag{2}
  ```

**Consequence.** Let $`X`$ be supported on a union-closed family
$`\mathcal F`$, with all inclusion probabilities at most $`r`$.
If, conditionally on a variable $`Z`$, its law is supported on a
subfamily $`A_Z\subseteq\mathcal F`$ upward on its own union, then
```math
H(X\mid Z)\le h(r)\log|\mathcal F| .                      \tag{3}
```
Indeed every output in (2) belongs to $`\mathcal F`$. In particular
this applies when the coordinates are independent given $`Z`$, since
each such conditional support is an interval. Thus the difference
between $`H(X)`$ and the proposed sharp bound for this class is at most
$`I(X;Z)`$. For arbitrary $`X`$ one cannot simply discard that term.
The general sharp profile and the half threshold remain open.

In fact the logarithm of the family size in (3) can be replaced by
```math
H^\uparrow(\mu)=\max_{\xi\succeq\mu}H(\xi),\qquad \mu=\operatorname{law}(X),
```
where the laws in the maximum are on $`\mathcal F`$. To see this, mix
maximizing output laws over the lists, including the choice of $`K`$.
The resulting law dominates $`\mu`$ since each output contains the first
input. Entropy concavity bounds $`\mathbb E M_K`$ from above by the entropy
of that mixture. One may first take a finite-valued conditioning variable
by using the union of the indicated subfamily, as explained below.
For $`\mu`$ increasing, $`H^\uparrow(\mu)=H(\mu)`$ by
[the one-input calculation](lift-pressure.md#finite-powers), so
$`I(X;Z)\ge (1-h(r))H(X)`$.

For instance, define
```math
D(x)=\{i:x\cup\{i\}\in\mathcal F\},\qquad
 A_u=\{x\in\mathcal F:x\subseteq u\subseteq D(x)\}.
```
Any random set $`Z`$ satisfying $`X\subseteq Z\subseteq D(X)`$
gives (3). Indeed $`A_u`$ is upward on $`u`$ whenever nonempty,
since all the individual insertions at $`x`$ may be combined by
unions. Conversely if a conditional support is contained in an
upward family on $`u`$ inside $`\mathcal F`$, its rows are in $`A_u`$.
Thus replacing the conditioning variable by the corresponding
random set $`u`$ suffices, and can increase conditional entropy.

A different application uses generators $`G_1,\ldots,G_n`$.
For any law of a row $`Y`$ on their distinct unions, let
$`A_Y`$ consist of the subsets of $`[n]`$ whose generators have union $`Y`$.
This family is upward within $`\{i:G_i\subseteq Y\}`$. Its unions
with other such families satisfy $`A_Y\vee A_{Y'}\subseteq A_{Y\cup Y'}`$.
Suppose the generators are nonempty, the points have frequencies
at most $`r\in[0,1]`$ in $`Y`$, and $`Y_1,\ldots,Y_t`$ are independent copies.
Applying (1) with the uniform law on $`A_Y`$ gives
```math
\mathbb E\log|A_{Y_1\cup\cdots\cup Y_t}|
     \ge t(1-r)^{t-1}\mathbb E\log|A_Y|.
```
Indeed the event that an index is selected requires $`Y`$ to contain
each point of its generator.

## A fixed list

Fix an order of the positions. Write $`U_j=U(A_j)`$. For $`i\in U_j`$
let $`p_{ji}`$ be the conditional probability of a one in a row of law
$`\rho_j`$, given the earlier positions. Define
```math
e_{ji}^+=\mathbb E h(\max(1/2,p_{ji})).
```
Set $`e_{ji}^+=0`$ for $`i\notin U_j`$. We claim
```math
m\ge \sum_{i\in\bigcup_j U_j}
             \prod_{j:i\in U_j} e_{ji}^+ .                 \tag{4}
```

Use the weighted counting formula (5) in
[the prescribed-law argument](lift-pressure.md#a-weighted-counting-formula)
in bits. Its minimax proof applies without requiring the prescribed
law to be increasing, since the constraint is still domination on
upper sets. For increasing functions $`W_j`$ on the respective $`A_j`$
write $`f_j(x)=2^{W_j(x)}`$ for $`x\in A_j`$, and extend $`f_j`$ by
zero to all other subsets of $`U_j`$. Each $`f_j`$ is increasing.
For a possible output $`y`$, the maximizing input tuple in that
formula consists of $`y\cap U_j`$, since each is an admissible
enlargement and their union is $`y`$. Conversely the product below
is zero on any impossible output. Thus it suffices to bound
```math
\log Q-\sum_j\mathbb E_{\rho_j} W_j,\qquad
 Q=\sum_{y\subseteq\bigcup U_j}\prod_j f_j(y\cap U_j)
```
from below by the right side of (4), for every choice of functions.

We use one fact about independent bits $`B_1,\ldots,B_l`$, with
$`l\ge1`$. Write $`[B]`$ for the unordered pair consisting of the bit
string and its bitwise complement. Then
```math
H(B\mid[B])\ge \prod_j H(B_j).                             \tag{5}
```
For two bits of means $`u,v`$, the left side is
$`h(u)+h(v)-h(u+v-2uv)`$. To see the bound, write
```math
g(x)=1-h((1-x)/2)
 =\sum_{k\ge1}\frac{x^{2k}}{(2k)(2k-1)\ln 2}
 \quad (-1\le x\le1).
```
This follows by integrating the logarithm series and by continuity,
and the coefficients sum to one. Thus $`g(xy)\ge g(x)g(y)`$ by
nonnegative covariance of the two decreasing sequences $`x^{2k}`$
and $`y^{2k}`$ under these weights. Take $`x=1-2u,y=1-2v`$.
For more bits, condition on the complementary class of the first
$`l-1`$ bits. The remaining choice between the two strings is a
single bit, independent of the last bit. The full complementary
class reveals just the relative parity of these two bits in
addition to the old class. The two-bit bound and induction prove
(5), starting with the identity for one bit.

Now induct on the number of positions in $`\bigcup U_j`$, with the
zero case immediate. Take the first such position $`i`$ and put
$`J=\{j:i\in U_j\}`$. For a bit string $`b`$ on $`J`$ let $`Q_b`$ denote
the corresponding sum on the remaining positions with $`f_j`$ fixed
at bit $`b_j`$ for $`j\in J`$. In particular
$`Q=Q_{\mathbf0}+Q_{\mathbf1}`$. The $`Q_b`$ are increasing in $`b`$ and
```math
Q_b+Q_{\bar b}\le Q.                                      \tag{6}
```
Indeed pointwise on a remaining assignment, the product over $`J`$
splits into factors over the ones and zeros of $`b`$. Each of these
two factors at all ones is at least its value at all zeros.
The product of the two differences is nonnegative, giving (6)
after multiplication by the other factors and summation.

Let $`B`$ consist of independent bits of means $`p_{ji}`$ at this first
position for $`j\in J`$, and $`B^+`$ independent bits of means
$`\max(p_{ji},1/2)`$. By monotonicity and (6),
```math
\log Q-\mathbb E\log Q_B
 \ge \log Q-\mathbb E\log Q_{B^+}
 \ge H(B^+\mid[B^+])
 \ge \prod_{j\in J}e_{ji}^+ .
```
The second inequality is the entropy bound using probabilities
$`Q_b/Q,Q_{\bar b}/Q`$ of sum at most one inside each complementary
class. Terms of zero probability can be omitted. Every realized
$`B`$ gives $`Q_B>0`$ since the all-one suffix is feasible in each
nonempty slice. Monotonicity gives the same for $`B^+`$.

For each realized $`B`$, apply induction to $`Q_B`$ with the
corresponding conditional row laws. Nonempty slices remain upward
and retain every formerly active position other than $`i`$, since
their top suffix is present. The conditional expectations of the
$`W_j`$ average to the prescribed expectations. For every later
position the conditional factors in (4) likewise average to the
original factors, and their products average to the products
since the bits of $`B`$ are independent. This proves (4).

## Averaging the products

For each position $`i`$ write
```math
u_i=\Pr(i\notin U(A)),\qquad b_i=\mathbb E e_i^+ .
```
Averaging (4) on independent inputs gives
```math
M_t\ge\sum_i[(u_i+b_i)^t-u_i^t].                           \tag{7}
```
Indeed a missing position contributes the factor one, with the
case of all missing subtracted. These quantities are measurable
even for a general law on the data. For example the infimum in
the weighted formula may be taken over rational increasing
functions by approximation on a finite set.

If $`\rho`$ is increasing, then for each $`i\in U(A)`$ the conditional
probability $`p_i`$ is at least half almost surely. Inserting $`i`$ in
a row missing it preserves the past and cannot lower the probability
of that row. Thus $`\sum_i b_i=S`$ by the entropy chain rule. Since
$`h(x)\ge2(1-x)`$ for $`x\ge1/2`$, we have
$`u_i+b_i/2\ge1-a`$. Convexity of the derivative of $`x^t`$ for
$`t\ge2`$ gives
```math
(u_i+b_i)^t-u_i^t\ge t b_i (u_i+b_i/2)^{t-1}.
```
This proves (1).

For arbitrary $`\rho`$ abbreviate the ordinary one-bit conditional
forecast of inclusion by $`p_i`$, taking zero on missing positions.
Put $`B_i=1_{i\in U(A)} h(\max(p_i,1/2))`$ and
$`Y_i=\min(p_i,1/2)`$. Then
```math
h(p_i)=B_i h(Y_i),\qquad
 1_{i\in U(A)}-B_i+B_iY_i\le p_i.
```
Both follow by separate inspection of $`p_i\le1/2`$ and $`p_i>1/2`$.
For $`b_i>0`$ set $`x_i=\mathbb E(B_iY_i)/b_i`$, using the joint
expectation over data and row. Thus
```math
\mathbb E h(p_i)\le b_i h(x_i),\quad 0\le x_i\le1/2,quad
 1-u_i-b_i+b_i x_i\le r.
```
The first inequality is Jensen under the tilt by $`B_i`$.
If $`b_i=0`$ the entropy contribution is zero. Therefore (7) and
the following scalar inequality give (2) on summing over $`i`$.

## A geometric distribution for every inclusion bound

Fix $`0<r<1/2`$, write $`q=1-r`$ and put
```math
z=1-\frac{h(r)}{\log(1/r)},\quad
 G(y)=\frac{(1-z)y}{1-zy},\quad A=1-zq .
```
Then $`0<z<1`$ and $`G(y)=\mathbb E y^K`$ for the stated geometric
law. We show that whenever $`0<b\le v\le1`$, $`0\le x\le1/2`$
and $`1-v+bx\le r`$,
```math
\frac{G(v)-G(v-b)}b\ge\frac{h(x)}{h(r)}.                   \tag{8}
```
Use $`v=u_i+b_i`$, $`b=b_i`$ above. We may assume $`x>0`$.

We record two elementary monotonicities. For $`0<x\le1/2`$,
```math
x^2\log(1/x)\le(1-x)^2\log(1/(1-x)).                      \tag{9}
```
Indeed the difference of the two sides is convex, by its second
derivative $`2\log((1-x)/x)`$, and vanishes at zero and half.
It follows by differentiation that $`h(x)/(x(1-x))`$ decreases, and
by (9) at $`r`$ we have $`A\ge2r`$.
The function $`L(x)=x(1-x)h'(x)/h(x)`$ also decreases. For this
calculation put $`l=\ln((1-x)/x)`$, $`d=-\ln(1-x)`$, so
$`L=x(1-x)l/(xl+d)`$. Its derivative has numerator
```math
-x^2 l^2+[(1-2x)d-x]l-d<0
```
over the squared denominator, using $`d\le x/(1-x)`$.

The left side of (8) equals
$`(1-z)/[(1-zv)(1-z(v-b))]`$ and increases in $`v`$. For fixed $`b`$
its minimum occurs at $`v=\max(b,q+bx)`$. If $`b>q/(1-x)`$ this
gives $`G(b)/b`$, which only decreases on reducing $`b`$ to
$`q/(1-x)`$. Thus it suffices to use
```math
v=q+bx,\qquad 0\le b\le\min(q/(1-x),r/x)
```
with the continuous limit at zero. The denominator to be maximized is
```math
(A-zbx)(A+zb(1-x))
 = A^2+zA(1-2x)b-z^2x(1-x)b^2 .                            \tag{10}
```

For $`x\le r`$ its derivative at $`b=q/(1-x)`$ is $`z(A-2x)\ge0`$.
So the maximum is there. At that endpoint the left side of (8)
multiplied by $`h(r)`$ is
```math
h(r)(1-z)\frac{1-x}{A-x}.
```
This function is convex, takes the value $`h(r)`$ at $`r`$, and has
derivative $`h'(r)`$ there by $`z/(1-z)=q h'(r)/h(r)`$. Thus it
dominates $`h(x)`$ by concavity of binary entropy.

For $`r\le x\le1/2`$ first consider the upper endpoint $`b=r/x`$.
The assertion there is
```math
h(x)(1-z+zr/x)\le h(r).
```
The left side decreases, since its derivative is
$`(1-z)h'(x)-zr\log(1/(1-x))/x^2`$ and
```math
\frac{x^2 h'(x)}{\log(1/(1-x))}
 \le L(x)\le L(r)=\frac{zr}{1-z}.
```
The first inequality is another form of (9).

The vertex of (10) belongs to the allowed interval exactly when
$`A(1-2x)\le2zr(1-x)`$. This holds from some $`x_0\in[r,1/2]`$
to $`1/2`$, since the difference decreases linearly, with opposite
weak signs at the endpoints by $`A\ge2r`$. Before $`x_0`$ the upper
endpoint maximizes (10). From $`x_0`$ onwards the value at the vertex
gives left side of (8) equal to
$`4(1-z)x(1-x)/A^2`$. It suffices to check at $`x_0`$ since
$`h(x)/(x(1-x))`$ decreases. There the vertex agrees with the upper
endpoint already checked. This proves (8) and the theorem.


---

[References](../references.md) · [Reproducible certificates](../code/README.md)
