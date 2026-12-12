# An Abel integral for the model phase

This appendix gives a second proof of the scalar Abel estimate used in the
main inverse-phase argument. The paper proves the same estimate by contour
deformation; this route reduces its long tail to finite rational inequalities
and a separate analytic tail bound.

Write $`R=1+\pi/2`$. Use the inverse $`X_*(t)=x+iv`$ of
$`X\mapsto X+\cot(X/2)`$ with $`0\le x\le\pi/2`$, $`v\ge0`$
for $`0\le t\le R`$, followed by the real inverse in
$`[\pi/2,\pi]`$ for $`R\le t\le\pi`$. Put
$`p(t)=\Re\sin X_*(t)`$, extended by oddness and $`2\pi`$-periodicity.
For $`t\ge R`$, write $`\xi(t)\in(0,\pi/2]`$ for the *other* real inverse
and $`s(t)=\sin \xi(t)`$. Then
```math
 J(b)=\int_R^b\frac{s(t)-p(t)}{(t+4)\sqrt{b-t}}\,dt>0
 \qquad(b>R).                                                    \tag{1}
```

## Elementary estimates

Set $`H(z)=\cosh\sqrt z`$, $`L(z)=\sinh(\sqrt z)/\sqrt z`$, with $`L(0)=1`$.
On the first branch the real and imaginary parts of the inverse equation give
```math
 H(v^2)-L(v^2)=\cos x,\qquad t=x+\sin x/L(v^2),\qquad p(t)=\sin x\,H(v^2).
```
Indeed the power series for $`H-L`$ has zero constant term and positive
higher coefficients. At $`z_0=(31/20)^2`$ one has
$`H(z_0)-L(z_0)>1`$ and $`H(z_0)<5/2`$, by the rational Taylor
bounds below. Thus $`v^2`$ is determined by $`x`$, decreases from
$`v_0^2<z_0`$ to zero, and $`t`$ increases continuously from zero to $`R`$.
For the real branches, the derivative of the direct map is
$`-\cos X/(1-\cos X)`$, giving the asserted ranges. In particular,
```math
 p'=\Re\cos X_*-1,\qquad s'=\cos \xi -1.
```
These identities hold off branch endpoints and extend there by continuity
from each side. Hence $`p`$ is 2-Lipschitz, since $`0\le\cos x\,H(v^2)<5/2`$
on the first branch. Also $`|p|\le M=5/2`$. On $`(R,\pi)`$ one has
$`s'>-1>p'`$, with $`s(R)=p(R)=1`$. On $`[\pi,2\pi]`$ one has
$`s>0\ge p`$. This proves (1) through $`b=2\pi`$.

On any interval the integral of $`p`$ is at most $`B=4`$.
Indeed it suffices to bound the integral over its positive half-period,
by periodicity, zero mean and the sign on each half. A primitive in the
inverse variable is $`\Re(1-\cos X)-\log|1-\cos X|`$, by direct differentiation.
Thus the half-period area is
```math
 1+\cosh v_0+\log((\cosh v_0-1)/2)<4.
```

For the smaller inverse, put $`r=\cot(\xi/2)=t-\xi\ge1`$. Then
```math
 s(t)=\frac{2r}{1+r^2},\qquad
 r\le U(t):=t-2/t+2/(3t^3)\le t.
```
In fact $`\xi=2\arctan(1/r)\ge2\arctan(1/t)\ge 2/t-2/(3t^3)`$,
using $`(1+u^2)^{-1}\ge 1-u^2`$. The function $`U`$ is increasing for
$`t\ge R`$ and $`2r/(1+r^2)`$ decreases for $`r\ge1`$.

## Tail

For $`b\ge512`$ discard the nonnegative contribution from $`[R,\pi]`$.
Since $`s(t)\ge 2t/(1+t^2)\ge9/(5t)`$ for $`t\ge\pi>3`$, writing
$`k(t)=1/((t+4)\sqrt{b-t})`$ gives
```math
 \int_\pi^b s(t)k(t)\,dt\ge
 \frac{9}{20\sqrt b}\log\frac{1+4/\pi}{1+4/b}
 >\frac{3}{10\sqrt b}.
```
Here $`\pi<22/7`$ gives a ratio greater than 2 and
$`\log 2>2/3`$ by strict convexity of $`1/t`$ on $`[1,2]`$.
The weight decreases to $`u=(2b-4)/3`$, then increases.
As $`\int_\pi^x p\le0`$ for all $`x\ge\pi`$, integration by parts yields
$`\int_\pi^u pk\le0`$. For $`u\le t<b`$ we have
```math
 \int_t^b p\le\min(B,M(b-t))=\int_t^b M\mathbf 1_{[b-B/M,b]}(y)\,dy.
```
Integrating by parts against the increasing $`k`$ (the terminal product
is $`O(\sqrt{b-t})`$) therefore gives
```math
 \int_u^b pk\le M\int_{b-B/M}^b k\le
 \frac{2\sqrt{MB}}{b+4-B/M}
 =\frac{2\sqrt{10}}{b+12/5}<\frac{3}{10\sqrt b}.
```
The last inequality follows from $`40<(9/100)\,512`$. This proves (1) on the tail.

## Finite inequalities

The standalone checker [abel_bound.py](code/abel_bound.py) uses integers
and rational arithmetic. The following describes the full enclosure.

Use $`N=256`$, $`\delta=\pi/N`$, and $`D=42000`$, so $`D\delta>512`$.
Let $`f=(s-p)/(t+4)`$ on $`[R,\infty)`$ and zero below $`R`$.
Compute integers $`G_i`$ for $`0\le i\le D`$ such that
```math
 f(t)\ge G_i/10^6\quad ((i-1)\delta\le t\le(i+1)\delta).
```
For cells possibly meeting $`({-}\infty,R]`$, use zero, checking they end
below $`2\pi`$. For the remaining cells use the upper bound for
$`p(i\delta)`$ below plus $`2\delta`$, and bound $`s`$ below by
$`2U(y)/(1+U(y)^2)`$ with $`y`$ an upper bound on $`(i+1)\delta`$.
Divide this lower numerator bound by the upper bound on $`t+4`$ for a
nonnegative numerator and by the lower bound otherwise. Round down in
units of $`10^{-6}`$. When $`i<2N`$ the whole cell lies below or at
$`2\pi`$, so one can also use the lower bound zero.

The node bounds on $`p`$ use these details.

* $`3.14159265358<\pi<3.14159265360`$ by
  $`\pi=16\arctan(1/5)-4\arctan(1/239)`$ and the alternating series with
  nine and ten terms. For the identity, $`\tan(4\arctan(1/5))=120/119`$,
  so the tangent of the difference of the angles after division by 4 is 1,
  and the difference lies in $`(0,\pi/2)`$.
* On $`x=j/512`$, $`0\le j\le1608`$, enclose sine and cosine by their
  degree-24 Taylor polynomials with error $`4^{25}/25!<\epsilon=10^{-9}`$.
  On $`0\le z\le5/2`$ truncate $`H,L`$ after degree 12. Each error belongs to
  $`[0,\epsilon]`$, since the first omitted term is at most
  $`(5/2)^{13}/26!`$ and the subsequent ratio is at most
  $`(5/2)/(27\cdot28)<1/2`$. These bounds also verify the two estimates at
  $`z_0`$ above.
* For $`x<\pi/2`$, tabulate the polynomial difference for $`H-L`$ at
  $`z=j/512`$, $`0\le j\le1280`$. Its error is at most $`\epsilon`$.
  Bracket $`v^2`$ by the last grid point whose difference is at most
  the lower bound on $`\cos x`$ minus $`\epsilon`$ (or zero if absent)
  and the first whose difference is at least the upper bound plus
  $`\epsilon`$. Monotonicity of $`H,L`$ gives enclosures of $`(t,p(t))`$
  by the displayed first-branch formulas. For $`x>\pi/2`$ use
  $`t=x+(1+\cos x)/\sin x`$, $`p(t)=\sin x`$. Include $`(R,1),(\pi,0)`$.
* Round endpoints outward in units of $`10^{-8}`$. For each node
  $`i\delta\in[0,\pi]`$, the enclosure at any sample can be enlarged by
  twice the maximum possible distance between its abscissa and the node,
  using the Lipschitz bound. Intersect these bounds and extend to
  $`[\pi,2\pi)`$ by oddness and periodicity.

For $`2N\le i\le D`$ and $`b\in[i\delta,(i+1)\delta]`$, split the variable
$`b-t\ge0`$ into intervals $`[j\delta,(j+1)\delta]`$. Terms for $`j>i`$
vanish and the others give
```math
 \frac{10^6 J(b)}{2\sqrt\delta}\ge
 \sum_{j=0}^i G_{i-j}(\sqrt{j+1}-\sqrt j).
```
With $`W=10^8`$ let
$`K_j=\lfloor W\sqrt{j+1}\rfloor-\lfloor W\sqrt{j}\rfloor`$,
computed by integer square root. Each differs by less than one from
the scaled weight. The checker verifies
```math
 \min_{2N\le i\le D}
 \left(\sum_{j=0}^i G_{i-j} K_j-\sum_{j=0}^i|G_j|\right)
 =7859829047010>0
```
with minimum at $`i=41677`$. For the convolution it multiplies the
base-$`2^{64}`$ integers with digits $`G_i+10^6`$ and $`K_i`$, then
subtracts $`10^6\sum_{j=0}^i K_j`$ from digit $`i`$.
The digits are nonnegative and $`\max_i(G_i+10^6)\sum K_j<2^{64}`$
is checked before multiplication, excluding carries. This completes (1).
