# A sharp comparison of boundary slopes and an oscillatory bound

This is an alternative boundary-phase argument for the coefficient problem.
The all-degree theorem in the main paper is stronger. The estimates below
remain useful as a quantitative route toward ruling out extremizers of
deficient degree.
We use the atomic representation (3)–(4), Theorem 2 and Corollary 3.1 of
[MacDonald, arXiv:2611.05363v2](https://arxiv.org/html/2611.05363v2).
Our distribution estimate strengthens the argument of
[Tanaka, hexagon:2612.00913v1](https://hexagonmath.org/pdf/2612.00913v1),
§3, Lemmas 3.2 and 3.4. We use his idea of coupling the two sides of each
critical point from §5, Lemma 5.3 and Proposition 5.5. We give the details
since both the slope law and the cancellation estimates change.
The [rational check](../code/slope_bound.py) verifies the final two rows of
numerical enclosures. It does not verify the analytic inequalities.

**Theorem.** For every integer $`n\ge1`$, the maximum satisfies
$`M_n<0.7794`$. Every maximizer has more than $`16n/25`$ atoms.
In particular, at $`n=8`$ the only deficient degrees still possible here
are six and seven.

Normalize an extremal by rotations so that $`f(0)>0`$ and $`a_n=M_n`$.
Existence follows by normal families and Hurwitz's theorem since the
example in the problem has $`a_n=2/e>0`$. Write
```math
 h(\theta)=-\sum_{j=1}^{N} m_j\cot((\theta-u_j)/2),\qquad
 s(\theta)=h'(\theta)/n.
```
Here the $`u_j`$ are distinct modulo $`2\pi`$, $`1\le N\le n`$,
$`m_j\ge1/n`$ and $`s\ge1/2`$ away from the atoms, by the results of
MacDonald just cited. The boundary values of $`f`$ are $`e^{ih}`$ there.
With $`g=h-n\theta`$, dominated convergence in Cauchy's integral gives
```math
 M_n=\frac{1}{2\pi}\int_0^{2\pi}\cos g\,d\theta .
```

## Slope comparison

Let $`S(t)=|\{s>t\}|/(2\pi)`$ and $`I(t)=\int_0^t S(v)\,dv`$, so
$`I(t)`$ is the circle mean of $`\min(s,t)`$.
We first show for any positive masses and $`t>0`$ that
```math
 I(t)/t\le G(S(t)),\qquad G(v)=v+\sin(\pi v)/\pi.\qquad\text{(1)}
```
On each gap the slope is strictly convex with infinite endpoint limits,
as is immediate term by term from the positive multiples of squared
cosecants. Thus every level is null and $`S`$ is continuous. It suffices
to take regular levels above the global minimum. Write the superlevel set
with its poles included as disjoint arcs $`(a_j,b_j)`$, cutting the circle
in the complement. Put
```math
 R(x)=\prod_j \frac{\sin((x-a_j)/2)}{\sin((x-b_j)/2)}.
```
Both $`R`$ and $`-1/R`$ are real constants plus sums of
$`c_v\cot((x-v)/2)`$ at their respective poles $`v=b_j`$ and $`v=a_j`$,
with positive coefficients. Indeed, interlacing gives positive residues at
all poles, and subtracting the corresponding cotangents leaves a rational
function of $`e^{ix}`$ with no poles, including at zero and infinity.
Each sum of coefficients is $`\sin(\pi S(t))`$, by comparing imaginary
parts as $`x\to i\infty`$, since $`R\to e^{-i\pi S(t)}`$.
In particular $`R'<0`$. Integration over the complementary gaps gives
```math
 \int_{s\le t}h'\,d\theta
 =\sum_j(h(a_j)-h(b_j))
 =\sum_k m_k\frac{2R'(u_k)}{R(u_k)}
 \le -\sum_k m_k(R-1/R)'(u_k)
 = 2nt\sin(\pi S(t)).
```
The inequality follows from $`(1+1/R)^2\ge0`$ and the last step uses
$`h'(v)=nt`$ at all poles of the two partial fractions. This proves (1).
For a single pole, reflection symmetry gives $`R(u_1)=-1`$, hence equality.

Define
```math
 p(t)=G^{-1}(I(t)/t),\qquad T(t)=t\sin^2(\pi p(t)/2).
```
Then $`T(t)`$ is nondecreasing. Below the minimum of $`s`$ it is $`t`$,
and above that minimum $`p(t)<1`$ and (1) gives $`S(t)\ge p(t)`$. Therefore
```math
 T'(t)=\sin^2(\pi p/2)+\frac{\pi\sin(\pi p)}{2G'(p)}
                 (S(t)-G(p))\ge0
```
by substitution of $`p`$ for $`S(t)`$. Continuity handles the minimum.
For $`0\le A\le t`$ put
```math
 X(A,t)=\frac2\pi\left(t\arcsin\sqrt{A/t}+\sqrt{A(t-A)}\right).
```
Then $`I(t)=X(T(t),t)`$. Write $`A=T(1)`$ and $`x=I(1)`$.
Since $`s\ge1/2`$, for $`\gamma>1`$ we have
```math
 1/2\le A\le1,\quad x=X(A,1)\ge x_*=1/2+1/\pi,
 \qquad I(\gamma)\ge X(A,\gamma).\qquad\text{(2)}
```
As a function of $`x`$, the last lower bound is convex, with derivative
$`\sqrt{(\gamma-A)/(1-A)}`$ on the interior by direct differentiation.

## Cancellation at large slopes

Use the length coordinate $`y=n\theta`$ or its reflection. On each half-gap
oriented from the minimum of $`s`$ toward a pole, write primes for
derivatives in that coordinate. Then
```math
 0\lt s'\le\sqrt2\,s^{3/2},\qquad
 s s''\ge\tfrac32(s')^2\qquad\text{(3)}
```
in the interior. Indeed each summand
$`w=m_j\csc^2((\theta-u_j)/2)/(2n)`$ satisfies
$`|w'|=w|\cot((\theta-u_j)/2)|/n\le\sqrt{2}\,w^{3/2}`$
by the mass bound. Also $`w^{-1/2}`$ is concave, so
$`w''\ge 3(w')^2/(2w)`$. Summation and Cauchy–Schwarz give (3).

For the part of such a branch with $`s>1`$, use the phase $`b=g`$
on the right and $`b=-g`$ on the left, so $`db/dy=s-1`$. In this paragraph
we regard $`b`$ as a function of the increasing slope $`s`$. Put
```math
 q(s)=\sqrt2(\sqrt s+1/\sqrt s-2),\qquad
 V(q(s))=\frac{1}{s-1},\qquad
 F(q)=-V'(q)=\frac{4}{[q(q+4\sqrt2)]^{3/2}}.
```
By (3), $`db/dq=\sqrt2 s^{3/2}/s'`$ is nonincreasing and at least one.
If $`m`$ is the slope minimum in the gap and $`c=\max(\gamma,m)`$ then
```math
 \left|\int_c^\infty e^{ib(s)}\frac{ds}{(s-1)^2}\right|
 \le K_\gamma
 := B F(q_\gamma)+C\big(V(q_\gamma)-V(q_\gamma+2)\big),\qquad\text{(4)}
```
where $`q_\gamma=q(\gamma)`$ and
```math
 C=\frac{1}{2\sqrt2(1-3e^{-2})},\qquad B=\frac1{2\sqrt2}-2Ce^{-2}.
```

To prove (4), write $`r(v)=b(q^{-1}(q(c)+v))-b(c)`$, continuous at zero,
with $`r(0)=0`$, $`r'\ge1`$ and $`r'`$ nonincreasing on $`(0,\infty)`$.
For $`\lambda>0`$,
```math
 \left|\int_0^\infty e^{-\lambda v+ir(v)}\,dv\right|
 \le (1+\lambda^2)^{-1/2}.\qquad\text{(5)}
```
In fact, multiplying the integral by $`\lambda-i`$, integrating the
derivative of the exponential and changing variables $`u=r(v)`$ gives
```math
 1+i\int_0^\infty\eta(u)e^{iu}\,du,\qquad
 \eta(u)=(1-(r^{-1})'(u))e^{-\lambda r^{-1}(u)}.
```
The calculation is valid by truncation at both ends, since $`r'`$ is
integrable near zero by continuity of $`r`$ and bounded at infinity.
The function $`\eta`$ is nonincreasing from a value in $`[0,1]`$ to zero.
Integration by parts expresses the last display as
$`1-\eta(0+)+\int_0^\infty e^{iu}(-d\eta(u))`$, of modulus at most one.

The function $`F(q)`$ is the Laplace transform of a positive measure
$`\nu`$ on $`(0,\infty)`$, by multiplying the gamma integral formulas for
the two factors with exponent $`-3/2`$. Thus (5) bounds the left side
of (4) by
```math
 \int_0^\infty \frac{e^{-\lambda q_\gamma}}{\sqrt{1+\lambda^2}}\,d\nu(\lambda)
```
because $`q(c)\ge q_\gamma`$. The absolute integral before cancellation
is $`V(q(c))<\infty`$, justifying interchange. Finally
```math
 \frac{\lambda}{\sqrt{1+\lambda^2}}
 \le B\lambda+C(1-e^{-2\lambda})\qquad(\lambda\ge0).
```
Indeed the difference, right side minus left, vanishes at zero and has a
double zero at one. Its second derivative multiplied by $`e^{2\lambda}`$
is strictly increasing from a negative value to infinity, since
$`1+2\lambda(1-\lambda)^2>0`$. Hence the difference is concave up to a
single inflection point, strictly convex thereafter, and nonnegative
by the stated contacts. Integrating the majorant divided by $`\lambda`$
gives (4).

## Coupling and summation

In each gap let $`l,r`$ be the ends of the interval $`s<1`$, or both
the minimizer if the interval is empty. Set $`\Delta=g(l)-g(r)\ge0`$,
$`D=\sin g(l)-\sin g(r)`$, and $`\tau=1/(\gamma-1)`$.
On the middle interval the decreasing phase has speed at most $`n/2`$,
so its loss $`\int (1-\cos g)n\,d\theta`$ is at least
$`2(\Delta-D)`$. On either outer branch, with coordinates as above,
put $`w=\min(1,\tau(s-1))`$. We have
```math
 \int w\cos b\,dy
 =\int_c^\infty\frac{\sin b(s)}{(s-1)^2}\,ds
   -\frac{\sin b_{\rm in}}{c-1}.
```
Here $`b_{\rm in}`$ is the phase at the inner end. This is integration
by parts with $`w/(s-1)=\min(\tau,1/(s-1))`$ and zero boundary term
at the pole. Both inner terms sum to $`\tau D`$, also when $`l=r`$
since then they cancel. Using $`w\le1`$ and (4), the two outer losses
sum to at least $`\int w n\,d\theta-2K_\gamma-\tau D`$, integrating
over both outer branches.

Summed over all gaps, $`\sum\Delta=2\pi n(1-x)`$ and the outer weights
integrate to $`2\pi n\tau(I(\gamma)-x)`$. For any real upper bound
$`N/n\le\rho\le1`$, concavity of
$`\psi(v)=2\sin(\min(v/2,\pi/2))`$ for $`v\ge0`$ gives
```math
 \sum D\le\sum\psi(\Delta)
 \le 2n\rho\sin(\pi d),\qquad d=\min(1/2,(1-x)/\rho).
```
Indeed one can give the value zero extra weight $`n\rho-N`$ in
Jensen's inequality. Thus (2) and the total loss imply
```math
 M_n\le U(x):=1-2(1-x)+(2+\tau)\rho\sin(\pi d)/\pi
        +\rho K_\gamma/\pi-\tau(X(A,\gamma)-x).\qquad\text{(6)}
```
The right side is concave on $`[x_*,1]`$. For the following two choices
$`d=(1-x)/\rho<1/2`$ there, and
```math
 U'(x)=(2+\tau)(1-\cos(\pi d))-\tau\sqrt{(\gamma-A)/(1-A)}.
```
The table gives strict enclosures at $`x_0=X(A_0,1)`$.

| $`\rho,\gamma,A_0`$ | $`x_0`$ | $`K_\gamma`$ | $`U(x_0)`$ | $`U'(x_0)`$ |
| --- | --- | --- | --- | --- |
| $`1,6,1/2`$ | (0.81830, 0.81832) | (0.11185, 0.11186) | (0.77939, 0.77940) | (−0.315, −0.314) |
| $`16/25,5,103/200`$ | (0.82771, 0.82772) | (0.15296, 0.15298) | (0.73470, 0.73471) | (−0.0025, −0.0024) |

For reproducible elementary enclosures, use
$`3.14159265358<\pi<3.14159265360`$, $`2.71828182845<e<2.71828182847`$
and bound square roots between consecutive multiples of $`10^{-11}`$
by squaring. Use
$`V(q)=[(q+2\sqrt2)/\sqrt{q(q+4\sqrt2)}-1]/2`$.
For $`\arcsin z`$ sum through $`k=45`$ the terms
$`\binom{2k}k z^{2k+1}/(4^k(2k+1))`$, with omitted tail at most
$`z^{93}/(1-z^2)`$. For sine and cosine use Taylor through degree 15,
with error at most $`1/16!`$ since the arguments lie in $`[0,1]`$.

In the first row $`x_0=x_*`$ and $`U`$ decreases, proving the coefficient
bound. If $`N/n\le16/25`$, use the second row and the tangent bound
$`U(x)\le U(x_0)+U'(x_0)(x_*-x_0)<0.735`$, contradicting $`M_n\ge2/e`$.
This proves the proposition.
