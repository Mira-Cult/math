# A sharp tail comparison and the first 101 coefficients

**Theorem.** In the Krzyż problem,
$`M_n<0.736811`$ and every maximizer has $`N>100n/101`$. This proves the
sharp bound with its equality classification for $`1\le n\le101`$.

We use the [slope comparison](slope.md), the [crossing argument](crossings.md)
and the [sharp speed bound](lattice.md). We compare the complex integral
in (4) of the slope argument directly with the one for equally spaced
atoms of mass $`1/n`$. This keeps the cancellation between its real and
imaginary parts. The only new numerical estimates concern one explicit
function, with a [rational check](../code/tail_bound.py) below.

## Comparison with the equal spacing model

Recall $`t=\sqrt{2s-1}`$ and $`Q(t)=t-2\arctan t+\pi/2-1`$. For $`t>1`$ put
```math
 a(t)=Q'(t)=\frac{t^2-1}{t^2+1},\qquad
 Z(t)=\int_t^\infty e^{i(Q(v)-Q(t))}\frac{4v}{(v^2-1)^2}\,dv.
```
We will show that, in the notation of (4), for $`\gamma\ge5`$ and
$`c=\max(\gamma,\min s)`$ using the minimum on the current gap,
```math
 \left|\int_c^\infty e^{ib(s)}\frac{ds}{(s-1)^2}\right|
 \le |Z(\sqrt{2c-1})|\le |Z(\sqrt{2\gamma-1})|.\qquad\text{(12)}
```
For the conjectured maximizers $`b(s)`$ differs from $`Q(t)`$ by a constant,
so this bound is sharp.

### The rate of change of the speed

Orient a half-gap from its minimum toward a pole, taking $`y=n\theta`$,
$`h_*=h`$ on the right and $`y=-n\theta`$, $`h_*=-h`$ on the left.
In both cases $`dh_*/dy=s`$. On the open half-gap where $`t\ge3`$ use
$`t`$ as variable and put $`\beta=dt/dh_*`$. By strict convexity of $`s`$
and (10) in [the speed argument](lattice.md#the-speed-bound),
$`0<\beta\le1`$. We claim that
```math
 -\frac{d\beta}{dt}\le\frac{2(1-\beta)}{1+t^2}.\qquad\text{(13)}
```
First, $`s^{-3/2}\,ds/dy`$ is nondecreasing by (3). Since it equals
$`\sqrt2\,\beta t/\sqrt{1+t^2}`$, we have
$`-d\beta/dt\le\beta/[t(1+t^2)]`$. This proves (13) when
$`\beta\le1-1/(2t)`$.

For the other case, take $`\Psi=\psi/n`$ from the proof of (10), so that
$`|\Psi|=t`$. By differentiating its cotangent partial fractions we get
```math
 \frac{d\Psi}{dh_*}=\sum_j P_j C_j,\qquad
 P_j=\frac{\lambda_j\csc^2((\theta-u_j)/2)}{L(\theta)},\qquad
 |C_j|=\frac1{\sqrt{\lambda_j}}\le1
```
with constants $`C_j`$ on the branch. The $`P_j`$ sum to one. Writing
$`e_0=\Psi/t`$ yields $`1-\beta=\sum_j P_j(1-\mathrm{Re}(\overline{e_0}C_j))`$,
a sum of nonnegative terms. On differentiation in $`h_*`$ the derivative
of $`e_0`$ contributes $`-t|de_0/dh_*|^2\le0`$ since $`|e_0|=1`$.
Also
```math
 \frac{d\log P_j}{dh_*}
 \le\frac{\sqrt{1+t^2}-\beta t}{s}.
```
Indeed the logarithmic derivative of the squared cosecant in $`y`$ is
at most $`|\cot((\theta-u_j)/2)|/n\le\sqrt{L}/n`$ by $`\lambda_j\ge1`$,
and $`d\log L/dy=\beta t`$. Thus
```math
 -\frac{d\beta}{dt}\le
 (1-\beta)\frac{\sqrt{1+t^2}-\beta t}{s\beta}.
```
For $`\beta\ge1-1/(2t)`$ the numerator is at most
$`1/2+1/(2t)\le\beta`$, proving (13) since $`s=(1+t^2)/2`$.

### Shape of the model integral

Use $`q=Q(t)`$ as coordinate on $`t>1`$. In this section $`q`$ is local
notation for this coordinate. Define
```math
 f(q)=\frac{4t(t^2+1)}{(t^2-1)^3},\qquad
 G(q)=Z(t)=\int_0^\infty e^{iu} f(q+u)\,du=U(q)+iV(q).
```
Here $`f`$ denotes a real density. It is completely monotone on $`(0,\infty)`$.
Indeed it is completely monotone as a function of $`t>1`$, by expressing
$`t/(t^2-1)`$ and $`(t^2+1)/(t^2-1)^2`$ as half-sums of reciprocal
first and second powers of $`t-1,t+1`$. Each application of
$`-d/dq=(1+2/(t^2-1))(-d/dt)`$ preserves complete monotonicity in $`t`$,
by the product rule. Thus all $`(-d/dq)^j f`$ are nonnegative.
By Bernstein's theorem
([Schilling, Song and Vondraček, *Bernstein Functions*, second edition,
2012, Theorem 1.4](https://doi.org/10.1515/9783110269338)), we may write
$`f(q)=\int e^{-q\lambda}\,d\mu(\lambda)`$ with $`\mu`$ nonnegative.
The density tends to zero at infinity, excluding an atom at zero.
Since $`\int_q^\infty f<\infty`$, absolute integration gives
```math
 Z(t)=\int_0^\infty\frac{\lambda+i}{1+\lambda^2}
                      e^{-q\lambda}\,d\mu(\lambda).
```
In particular $`U,V>0`$, and $`m=U/V`$ is nonincreasing, being the mean
of $`\lambda`$ in the exponential tilt of $`d\mu/(1+\lambda^2)`$.
Its derivative in $`q`$ is the negative variance. All differentiations
under the integral at $`q>0`$ are justified by domination at $`q/2`$.
Let $`\eta=\arg G\in(0,\pi/2)`$. Since $`dG/dq=-f-iG`$,
```math
 k=\frac{d\eta}{dq}=\frac{fV}{|G|^2}-1\ge0,\qquad
 \frac{d\log|G|}{dq}=-(1+k)m,
```
where $`k\ge0`$ also follows from monotonicity of $`m`$. Put
```math
 d=-\frac{d\log f}{dq}
 =\frac3t+\frac{14}{t(t^2-1)}+\frac{12}{t(t^2-1)^2}.
```
We use the scalar bound
```math
 m\ge B(t):=\frac d2+\frac1{t^2-1}\qquad(t\ge3).\qquad\text{(14)}
```
Its elementary and numerical verification is given below.

### The oscillatory integral

Let $`t_c=\sqrt{2c-1}`$. Subtracting a constant from the actual phase
does not change the modulus. As a function of $`q=Q(t)`$ let
$`\phi=b(s)-b(c)`$, so $`d\phi/dq=1/\beta`$ by $`db/dy=s-1`$.
Write $`q_c=Q(t_c)`$. Differentiating $`e^{i\phi}G`$ and integrating gives
```math
 \int_{q_c}^\infty e^{i\phi(q)}f(q)\,dq
 =G(q_c)+i\int_{q_c}^\infty (1/\beta-1)e^{i\phi(q)}G(q)\,dq.\qquad\text{(15)}
```
This follows first on compact interior intervals. The lower limit is
valid by continuity of $`b`$ and local integrability of $`d\phi/dq`$,
even at the gap minimum. At infinity $`G\to0`$, so the improper integral
on the right converges. The left side has the modulus in (12) by
$`ds/(s-1)^2=f(q)\,dq`$.

Set $`w=\phi+\eta-\eta(q_c)`$, increasing from zero to infinity. The
amplitude in the correction term of (15) becomes
```math
 A=\frac{(1-\beta)|G|}{1+\beta k}\ge0.
```
We claim that $`A`$ is nonincreasing for $`t\ge t_c`$. With primes denoting
$`t`$ derivatives,
```math
 -(\log|G|)'=a(1+k)m,\qquad
 \left(\log\frac{1+k}{|G|}\right)'=a((2+3k)m-d).
```
For the latter, differentiate $`\log(fV/|G|^3)`$, using $`dV/dq=-U`$.
Consequently
```math
 \frac{(1+\beta k)^2 A'}{|G|(1+k)}
 =-\beta'-(1-\beta)a\big((1-\beta)m+\beta((2+3k)m-d)\big).
```
By (14) and $`d\ge2/(t^2-1)`$, both $`m`$ and $`2m-d`$ are at least
$`2/(t^2-1)`$. Applying (13) proves the claim, including points with
$`\beta=1`$. We have $`A(0+)\le |G(q_c)|`$ in the $`w`$ coordinate and
$`A\to0`$ at infinity. Multiplying (15) by $`e^{-i\eta(q_c)}`$ gives
```math
 |G(q_c)|+i\int_0^\infty A(w)e^{iw}\,dw
 = |G(q_c)|-A(0+)+\int_0^\infty e^{iw}(-dA(w)).
```
Its modulus is at most $`|G(q_c)|`$. Since $`|G|`$ decreases this proves (12).

## Checking the scalar bound

For $`t\ge8`$ use $`\lambda/(1+\lambda^2)\ge\lambda-\lambda^3`$ and
$`V\le f`$. In the $`q`$ coordinate, $`-f'+f'''`$ is a lower bound for $`U`$,
and
```math
 2\,\frac{f'''-f'}{f}-2B(t)
 =\frac{\begin{gathered}3t^{12}-2t^{11}-124t^{10}+10t^9-1573t^8-20t^7\\
      -4912t^6+20t^5-5191t^4-10t^3-1588t^2+2t-55\end{gathered}}
       {t(t^2-1)^6}.
```
This is positive by dividing the numerator by $`t^{12}`$, dropping positive
terms other than $`3`$ and bounding each negative power at $`t=8`$.
It follows that $`U\ge B(t)V`$ in this range.

For $`3\le t\le8`$ both $`B`$ and $`m`$ are nonincreasing. At successive
endpoints $`3,3.1,3.25,3.5,3.9,4.6,5.8,8`$ the following seven numbers lie
strictly between $`B`$ at each left endpoint and $`m`$ at the corresponding
right endpoint, in increasing order of the intervals:
```math
 0.96,\quad0.91,\quad0.838,\quad0.746,\quad0.629,\quad0.499,\quad0.364.
```
This gives (14). The same calculation gives
$`0.11322447<|Z(3.17)|<0.11322449`$.

Here is an elementary enclosure recipe for these eight checks. Define
```math
 R(z)=\frac{1-iz}{1+iz}\frac{4z}{(z^2-1)^2}.
```
For $`t\ge3`$, rotate the contour from $`t+[0,\infty)`$ to $`t+i[0,\infty)`$
in the defining integral for $`Z`$, using
$`e^{-2i\arctan v}=(1-iv)/(1+iv)`$. The connecting quarter-circle
contributes zero in the limit since the rational factor is $`O(|z|^{-3})`$
and the exponential has modulus at most one. Thus
```math
 Z(t)=i\frac{1+it}{1-it}\int_0^\infty e^{-y}R(t+iy)\,dy.
```
For $`\mathrm{Re}z\ge2`$ one has $`|R(z)|\le20/9`$, by writing the
first factor as $`2/(1+iz)-1`$ and the second as
$`(z-1)^{-2}-(z+1)^{-2}`$. Truncation at 24 costs at most
$`(20/9)e^{-24}`$. Divide $`[0,24]`$ into 48 equal panels. At a panel
center $`y_0`$, integrate the degree 18 Taylor polynomial of
$`e^{-x}R(t+i(y_0+x))`$ for $`-1/4\le x\le1/4`$, then multiply by
$`e^{-y_0}`$ and the prefactor. On $`|x|\le1`$ the analytic function
has modulus at most $`20e/9<7`$, so by the Cauchy estimates the total
truncation error is at most $`24\cdot7\cdot4^{-19}/(1-1/4)`$.
For rational arithmetic one may use
```math
 R(z)=\frac{2i}{1+iz}-\frac1{z-1}-\frac1{z+1}
                -\frac i{(z-1)^2}-\frac i{(z+1)^2}.
```
For each center, raise the degree 13 Taylor approximation of $`e^{-1/4}`$
to the power $`4y_0`$ and round down to a multiple of $`10^{-15}`$.
The error is at most $`96\cdot10^{-15}`$ by the alternating remainder
and $`4y_0\le95`$. Each unweighted panel polynomial integral has modulus
at most $`5`$ by the coefficient bounds. Rounding each resulting real and
imaginary component down to a multiple of $`10^{-15}`$ still leaves the
total error below $`2\cdot10^{-9}`$ in each component.

## Applying the comparison

Use the [lattice crossing estimate](lattice.md#consequences) with
$`\gamma=5.52445`$, so $`t_1=3.17`$ and $`\gamma>5`$. Replace $`K^+_\gamma`$
by $`|Z(3.17)|`$ throughout (7) and the summation, by (12). All uses of
the cutoff in that calculation remain valid since $`0.508<a_-<0.509`$,
$`1.2<a_+<1.26`$, $`a_-<v_0`$ and $`|v_0-u|<1`$ in the moment integrals.
The [same moment enclosures](lattice.md#elementary-enclosures) give
these strict intervals, retaining $`x_0=X(A_0,1)`$.

| $`\rho,A_0,v_0`$ | $`p`$ | $`b_0`$ | $`J(x_0)`$ | $`J'(x_0)`$ |
| --- | --- | --- | --- | --- |
| $`1,0.5232,0.52558`$ | (0.71577, 0.71578) | (−0.22066, −0.22065) | (0.736808, 0.736809) | (−0.000052, −0.000051) |
| $`100/101,0.52549,0.52633`$ | (0.71736, 0.71738) | (−0.22150, −0.22149) | (0.735754, 0.735756) | (−0.000015, −0.000013) |

As before $`M_n\le J(x_0)-J'(x_0)(A_0-1/2)`$. The first row gives
$`M_n<0.736811`$, while $`N/n\le100/101`$ would give
$`M_n<0.735757<2/e`$ by the second row. This proves the asserted degree
bound. For $`1\le n\le101`$, integrality gives $`N=n`$, so the same
[full-degree theorem](crossings.md#summation-and-the-strict-gap) proves
the sharp value and all equality cases. For larger $`n`$ the degree
estimate still leaves $`100n/101<N<n`$.
