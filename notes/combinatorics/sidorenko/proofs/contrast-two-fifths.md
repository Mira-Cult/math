# A contrast exponent of two fifths for the five-rung inequality

Use the graph $`H`$, laws and notation of the
[three-eighths contrast proof](contrast-three-eighths.md) for
$`H_0`$, referred to as A below.

**Theorem.** Suppose $`0\le W\le C<\infty`$ is a measurable rectangular
kernel with both degree functions one almost everywhere. Set
$`x=t(C_4,W)-1,\ z=Cx^{2/5}`$. Then

```math
z\le 1/1000\quad\Longrightarrow\quad t(H,W)\ge1+4x.
```

Furthermore $`t(H,W)\ge1+(5-O(z^{3/4}))x`$ uniformly as $`z\to0`$.
There is no rank or transitivity hypothesis. The unrestricted
Sidorenko inequality for $`H_0`$ remains open.

Start with finite spaces, $`x=\epsilon^4>0,\ z\le1/1000`$.
Use $`U=W-1,\ d\pi=W\,d\mu d\nu`$ and the rung transfer
$`T=P+Z`$ of A. The centered transfer decomposes as $`Z=S+B`$,
with kernels $`U(u,v')+U(u',v)`$ and $`U(u,v')U(u',v)`$
respectively. On the product law let $`K`$ have the latter kernel.

Put

```math
L_X=UU^*,\quad L_Y=U^*U,\qquad
 a(u)=\int L_X(u,w)^2\,d\mu(w),\quad
 b(v)=\int L_Y(v,y)^2\,d\nu(y).
```

Use the split of A with new parameters

```math
r=\epsilon^{1/5},\quad \delta=z/1000,\quad
 L=\epsilon^6/\delta^2,\qquad
 D=\{(u,v):a(u)b(v)>L\},\quad E=D^c .
```

In particular $`r^8\le z`$. We retain both estimates in (A3),

```math
d=\pi(D)\le7\delta\epsilon^2,\qquad
 \int_E ab\,d\pi\le18\epsilon^8/\delta .
\qquad\text{(1)}
```

## An operator bound with one rung in E

Write $`M_F`$ for multiplication by $`F`$, on the space specified
by the operator being used. We claim that on the rung law,

```math
\|B M_{1_E}\|_{\rm op}
 \le \sqrt{C(1+10/\delta)}\,\epsilon^2
 \le 101\epsilon^{6/5}=:p .
\qquad\text{(2)}
```

The block with output in $`E`$ obeys the same bound by taking
adjoints. On the product law,

```math
K^2=L_X\otimes L_Y,\qquad
 Q=|K|,\quad A_X=L_X\otimes I,\quad A_Y=I\otimes L_Y.
```

Under the isometry given by multiplication by $`\sqrt W`$, the
operator in (2) identifies up to zeros with
$`M_{\sqrt W} K M_{\sqrt{W1_E}}`$. Consequently its squared norm
is at most $`C\|Q M_{W1_E} Q\|_{\rm op}`$, since
$`\|Kf\|_2=\|Qf\|_2`$.
The summand $`Q M_{1_E} Q`$ has norm at most
$`\|Q\|_{\rm op}^2\le\epsilon^4`$ by $`\|U\|_{\rm op}\le\epsilon`$.

Let $`F=U1_E`$. The self-adjoint operator $`Q M_F Q`$ satisfies

```math
\|Q M_F Q\|_{\rm op}\le\|A_X M_F A_Y\|_{\rm op}.
\qquad\text{(3)}
```

Indeed the two operators have the same nonzero eigenvalues.
Cycling factors gives $`M_F Q^2`$ on the left and $`M_F A_Y A_X`$
on the right, and $`Q^2=A_Y A_X`$. Hence (3) by the spectral radius
bound. As a rectangular kernel on the original spaces $`F`$ also
satisfies $`\|F\|_{\rm op}\le\sqrt2\epsilon`$, by the nested
row argument of A applied to $`E`$ instead of $`D`$.

For unit vectors $`h,g`$ on the product law, consider

```math
\langle h,A_X M_F A_Yg\rangle
 =\mathbb E_{u,v,w,y}
 F(u,v)L_X(u,w)h(w,v)L_Y(v,y)g(u,y)
```

with independent arguments in their respective spaces. It suffices
to take real functions. Split $`u,v`$ into
$`I_i=\{2^{i-1}<a\le2^i\}`$ and
$`J_j=\{L2^{j-1}<b\le L2^j\}`$.
Where $`a`$ or $`b`$ vanishes, the corresponding row of $`L_X`$
or $`L_Y`$ is zero. On the support of $`F`$ we need only
$`i+j\le2`$. Fix $`w,y`$ on each rectangle and apply the
rectangular operator bound for $`F`$ to the functions of $`u,v`$
separately. Then Cauchy–Schwarz in $`w,y`$ bounds the absolute
contribution by

```math
\begin{aligned}
 &\sqrt2\epsilon
 \left(\mathbb E_{u,y}1_{I_i}(u)a(u)g(u,y)^2\right)^{1/2}
 \left(\mathbb E_{w,v}1_{J_j}(v)b(v)h(w,v)^2\right)^{1/2}\\
 &\hspace{12mm}\le
 \sqrt2\epsilon\sqrt L\,2^{(i+j)/2}
 \|1_{I_i}g\|_2\|1_{J_j}h\|_2 .
 \end{aligned}
```

For each $`k=i+j`$ the products of the two norms sum to at most
one by Cauchy–Schwarz. Since
$`\sqrt2\sum_{k\le2}2^{k/2}<10`$, (3) is bounded above by
$`10\epsilon\sqrt L=10\epsilon^4/\delta`$. This proves (2).

## The five factors

As in (A2) it suffices to bound $`-\mathrm{tr}Z^5`$.
For the terms with at least three rungs in $`D`$, use the path
estimate (A6)–(A7). That proof uses (1) and
$`\|T+P\|_{\rm op}\le21/10`$, which holds since
$`2\epsilon+C\epsilon^2=2r^5+zr^2<1/10`$.
Now $`\sqrt C\,\epsilon=\sqrt z\,r`$, so these terms cost at most

```math
50(21/10)^2\left(14\delta+2\sqrt{7\delta}+4\sqrt z\,r\right)^2 x .
\qquad\text{(4)}
```

Put

```math
\alpha=z+2r^3,\quad\beta=18000^{1/4}\sqrt z+2r,\quad
 s=\alpha\epsilon^{2/5},\qquad t=\beta\epsilon^{4/5}.
```

We have $`\|Z\|_{S_4}\le C\epsilon^2+2\epsilon=s`$. On a block
with either rung in $`E`$, the sum of the separate $`S_4`$ bounds
for $`B,S`$ is at most
$`(C^3\int_E ab\,d\pi)^{1/4}+2\epsilon\le t`$
by the proof of (A4) and (1).

We retain the full trace of $`S^5`$, which is nonnegative.
Indeed, for a singular expansion $`U=\sum_i s_i f_i\otimes g_i`$
using positive singular values, view $`f_i(u),g_i(v)`$ on the
rung law. These two orthonormal families have cross inner products
$`s_i1_{\{i=j\}}`$, since all functions are centered. As
$`S=\sum_i s_i(f_i\otimes g_i+g_i\otimes f_i)`$ there, the sums
and differences $`f_i\pm g_i`$ give eigenvalues
$`s_i(1+s_i)`$ and $`-s_i(1-s_i)`$. Zero differences contribute
a zero eigenvalue to the formula, and $`S`$ vanishes on the
orthogonal complement. Each pair thus contributes nonnegatively
to the fifth trace.

For a cyclic word with at least three letters $`E`$, compare
the product of the five blocks of $`Z`$ to the corresponding
product for $`S`$. On any ordered run of $`m`$ blocks use

```math
Z_1\cdots Z_m-S_1\cdots S_m
 =\sum_{j=1}^m S_1\cdots S_{j-1} B_j Z_{j+1}\cdots Z_m .
```

For the five words with one $`DD`$ edge, retain $`Z_{DD}`$ and
apply this identity on the four other edges. Each of those four
terms costs at most $`spt^3`$ by (2) on $`B_j`$ and Schatten
Hölder. Replacing $`Z_{DD}`$ by $`S_{DD}`$ against the four
remaining $`S`$'s costs at most $`C\epsilon^2(2\epsilon)^4`$,
since $`\|B\|_{\rm op}\le C\epsilon^2`$.
For the other eleven words every edge has a rung in $`E`$,
so each product difference costs at most $`5pt^4`$.

To bound the contribution of all the retained $`S`$-products
from below, subtract from $`\mathrm{tr}S^5`$ the sixteen
words with at least three letters $`D`$. Each subtracted word
has absolute trace at most $`2\sqrt{Cd}(2\epsilon)^4`$.
Indeed $`\|M_{1_D}S\|_{S_2}\le2\sqrt{Cd}`$ since each row and
column of $`U`$ has squared integral at most $`C`$, and the other
four blocks have $`S_4`$ norms at most $`2\epsilon`$. Their
$`S_8`$ norms obey the same bound by Schatten monotonicity, so
Hölder applies with $`1/2+4/8=1`$.
By (1) we have $`\sqrt{Cd}\le\sqrt{7/1000}\,z r`$.

Combining the estimates for the words with at least three
letters $`E`$, their total possible negative contribution
divided by $`x`$ is at most

```math
2020\alpha\beta^3+80 z r^2+5555\beta^4r^2
 +512\sqrt{7/1000}\,z r .
\qquad\text{(5)}
```

Since $`r\le z^{1/8}`$, the bound (4) is $`O(zx)`$ and
$`\alpha=O(z^{3/8}),\ \beta=O(z^{1/8})`$. This gives the asserted
asymptotic estimate by (5).

For the explicit constant, if $`C\epsilon^{4/3}\le1/10`$, apply
the [one-third contrast theorem](contrast-third.md). Otherwise
$`r^{4/3}<10z\le1/100`$, so $`r<1/30`$.
Then $`\alpha<1/900,\ \beta<9/20`$, and the parenthesis in (4)
is below $`1/100`$, since $`\delta\le10^{-6}`$.
The sum of (4) divided by $`x`$ and (5) is less than one, as seen
by substituting those upper bounds and $`\sqrt{7/1000}<1/10`$. This proves the theorem by (A2).

The case $`x=0`$ has $`W=1`$ almost everywhere. The finite
product partition argument at the end of A applies unchanged.

## Dependencies

Dependencies: the [three-eighths contrast estimate](contrast-three-eighths.md) and the [one-third contrast theorem](contrast-third.md).
