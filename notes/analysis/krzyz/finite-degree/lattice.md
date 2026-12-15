# A sharp speed bound and the first thirty coefficients

**Theorem.** In the Krzyż problem,
$`M_n<0.73924`$ and every extremal has $`N>29n/30`$. Consequently the
sharp bound and equality classification hold for $`1\le n\le30`$.

Use the extremal hypotheses and notation of [the slope comparison](slope.md)
and [the crossing argument](crossings.md). We prove a speed bound with
equality for the conjectured maximizers. This improves the estimates for
the loss on both sides of a slope crossing.

## The speed bound

Put $`x_j=e^{iu_j}`$, $`\lambda_j=nm_j\ge1`$ and
```math
 L(\theta)=2nh'(\theta)=\sum_j\lambda_j\csc^2((\theta-u_j)/2)
           =2n^2s(\theta)\ge n^2.
```
With $`D_0(z)=\prod_j(z-x_j)`$, the function
$`(L-n^2)|D_0(e^{i\theta})|^2`$ extends to a nonnegative trigonometric
polynomial of degree at most $`N`$. Indeed each squared cosecant is
$`4/|e^{i\theta}-x_j|^2`$. By Fejér–Riesz factorization, as in
[MacDonald, arXiv:2611.05363v2, Theorem 7](https://arxiv.org/html/2611.05363v2),
this trigonometric polynomial equals $`|P_0(e^{i\theta})|^2`$ for some
polynomial $`P_0`$ of degree at most $`N`$. Away from the atoms,
```math
 L-n^2=|\psi|^2,\qquad
 \psi(\theta)=\frac{P_0(e^{i\theta})}{D_0(e^{i\theta})}
       =c+\sum_j c_j\cot((\theta-u_j)/2).
```
The last equality is partial fractions since the poles of the quotient
are simple. Comparing the leading singularities in $`L-n^2=|\psi|^2`$
gives $`|c_j|=\sqrt{\lambda_j}\le\lambda_j`$. Thus
$`|d\psi/d\theta|\le L/2`$, whence $`|dL/d\theta|\le L\sqrt{L-n^2}`$.
In the coordinate $`y=n\theta`$ this reads
```math
 \left|\frac{ds}{dy}\right|\le s\sqrt{2s-1}.\qquad\text{(10)}
```
For equally spaced atoms of mass $`1/n`$ the slope is
$`s=\frac12\csc^2((y-y_0)/2)`$ for a suitable $`y_0`$, which gives equality.

## Loss on both sides of a crossing

Take $`\gamma=5.8`$ or $`5.6`$. The [Laplace bound](crossings.md#a-sharper-laplace-estimate)
and (7) apply unchanged, as their proofs only require $`\gamma>1`$.
For the speed comparison put
```math
 t=\sqrt{2s-1},\qquad Q(t)=t-2\arctan t+\pi/2-1.
```
This function vanishes at $`t=1`$ and increases strictly away from that
point in either direction. For $`t>0`$, (10) gives
$`|dt/dy|\le (1+t^2)/2`$. Therefore
```math
 \left|\frac{dQ}{dy}\right|
 \le\frac{|t^2-1|}{1+t^2}\frac{1+t^2}{2}=|s-1|.
```
The integrated inequality continues across a possible point $`t=0`$
by continuity, since this can occur only at the minimum in a gap.

Use $`t_0=1/16`$, $`t_1=\sqrt{2\gamma-1}`$, and write
$`a_-=Q(t_0),\ a_+=Q(t_1)`$. For $`0<u<a_-`$ use the unique
$`t\in(t_0,1)`$ with $`Q(t)=u`$ to define $`W_-`$, and on $`0<u<a_+`$ use
the unique $`t\in(1,t_1)`$ with $`Q(t)=u`$ to define $`W_+`$, as follows.
```math
 W_-(u)=\frac2{1-t^2}-2,\qquad
 W_+(u)=\frac2{t^2-1}-\tau .
```
Both functions are nonnegative, decreasing and integrable, as also seen
from the change of variables below. The inner cutoff $`t_0>0`$ lets us
keep $`a_-<v_0`$ for both values of $`v_0`$ in the table.

As in the [proof of (8)](crossings.md#a-lower-bound-for-each-gap),
let $`u`$ be the phase distance from a crossing, so $`Q(t)\le u`$.
On the inner side $`(2s-1)|dy/du|\ge W_-(u)`$ for $`0<u<a_-`$.
On the outer side $`(1-w)|dy/du|\ge W_+(u)`$ for $`0<u<a_+`$.
Indeed, for these ranges of $`u`$ the actual $`t`$ lies between $`1`$ and
the corresponding solution of $`Q(t)=u`$.
Pairing the two starting phases just as there gives for $`0<v\le\pi/2`$
```math
 \frac E2\ge
 \int_0^{\min(v,a_-)}W_-(u)(1-\cos(v-u))\,du+
 \int_0^{a_+}W_+(u)(1-\cos(v-u))\,du.\qquad\text{(11)}
```
Here $`a_\pm<\pi/2`$ by the table, and the cutoff $`v`$ prevents any overlap
in the middle interval. In (11) we require both crossings and hence $`v>0`$.

Keep $`P(z)=z^2/2-z^4/24`$ and redefine
```math
 H(v)=(2+\tau)(v-\sin v)+
       \sum_{\sigma\in\{-,+\}}\int_0^{a_\sigma}W_\sigma(u)P(v-u)\,du,
 \quad p=H'(v_0),\qquad b_0=H(v_0)-pv_0.
```
Then (9) still holds. Indeed for $`0<v\le\pi/2`$ use (11) and the
[polynomial tangent inequality](crossings.md#a-common-affine-estimate),
whose proof still holds because $`|v_0-u|<1`$ and
$`(\pi/2)^2+2(\pi/2)+3<12`$. For an omitted inner term $`v<u<a_-`$, put
$`z_0=v_0-u>0`$, as $`a_-<v_0`$. Its tangent contribution satisfies
```math
 P(z_0)+P'(z_0)(v-u-z_0)\le P(z_0)-z_0P'(z_0)
            =-z_0^2/2+z_0^4/8\le0,
```
so including these tangent terms preserves the lower bound.
At $`v=0`$ use $`b_0<0`$. For $`v\ge\pi/2`$ the line
$`(2+\tau)(v-1)`$ dominates $`pv+b_0`$ as in the previous proof.

## Consequences

The [summation of (7) and (9)](crossings.md#summation-and-the-strict-gap)
therefore gives the same upper bound $`J(x)`$ with the new $`p,b_0`$.
The following are strict enclosures with $`x_0=X(A_0,1)`$.
In both rows $`0.508<a_-<0.509`$.

| $`\rho,\gamma,A_0,v_0`$ | $`a_+`$ | $`p`$ | $`b_0`$ | $`K^+_\gamma`$ | $`J(x_0)`$ | $`J'(x_0)`$ |
| --- | --- | --- | --- | --- | --- | --- |
| $`1,5.8,0.52745,0.5177`$ | (1.27, 1.31) | (0.69581, 0.69582) | (−0.20947, −0.20946) | (0.11193, 0.11194) | (0.73922, 0.73923) | (−0.00009, −0.00008) |
| $`29/30,5.6,0.53235,0.5259`$ | (1.20, 1.26) | (0.71561, 0.71562) | (−0.22038, −0.22037) | (0.11864, 0.11865) | (0.73573, 0.73574) | (−0.00002, −0.00001) |

As before, $`M_n\le J(x_0)-J'(x_0)(A_0-1/2)`$. The first row gives
$`M_n<0.73924`$ and the second excludes $`N/n\le29/30`$ since it would
give $`M_n<0.735741<2/e`$. Integrality now gives $`N=n`$ for $`n\le30`$,
so the bound and all equality cases follow by the same full-degree
theorem used in [the crossing argument](crossings.md#summation-and-the-strict-gap).
For larger $`n`$ this estimate alone leaves $`29n/30<N<n`$.

## Elementary enclosures

For $`1\le j\le4`$, substitution $`u=Q(t)`$ gives the centered moments
```math
 \begin{aligned}
 \int_0^{a_-} W_-(u)(v_0-u)^j\,du
   &=\int_{t_0}^1 \frac{2t^2}{1+t^2}(v_0-Q(t))^j\,dt, \\
 \int_0^{a_+} W_+(u)(v_0-u)^j\,du
   &=\int_1^{t_1} \frac{2-\tau(t^2-1)}{1+t^2}(v_0-Q(t))^j\,dt.
 \end{aligned}
```
Use $`N_0=256`$ equal Simpson panels on each interval. If the half-length
of a panel is $`h`$, the error per panel is at most $`210(16/15)h^5`$.
Indeed the fourth derivative of each integrand divided by $`4!`$ has
absolute value at most $`210`$. To see this, bound Taylor coefficients
through degree four at every real center in the relevant interval.
Those of $`1/(1+t^2)`$ are bounded by one by partial fractions at $`\pm i`$.
The rational prefactors above therefore have coefficients bounded by
three. Those of $`v_0-Q(t)`$ are bounded by one, using $`|v_0-Q(t)|<1`$,
$`|Q'|\le1`$ and the same partial fractions in $`Q'=1-2/(1+t^2)`$.
The coefficient of degree four in $`3/(1-z)^5`$ is $`210`$, as needed.
Now subtract the cubic Taylor polynomial at the panel center.
Integrating the absolute remainder costs at most $`210(2/5)h^5`$ and
applying the Simpson weights to it costs at most $`210(2/3)h^5`$.

For $`\arctan t`$ use the alternating series directly when $`t<1/2`$ and
otherwise write $`\arctan t=\pi/4+\arctan((t-1)/(t+1))`$. The argument
of the series has modulus at most $`0.54`$. Through degree 57 the error
is at most $`0.54^{59}/59<10^{-15}`$. Use the other elementary enclosures
from [the slope comparison](slope.md#coupling-and-summation).
The [rational arithmetic check](../code/lattice_bound.py) checks these
numerical bounds, including the Simpson error. It does not check the
analytic proof.
