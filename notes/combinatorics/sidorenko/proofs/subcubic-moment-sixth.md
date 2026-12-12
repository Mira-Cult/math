# An operator estimate for subcubic moments

Use the five-rung graph $`H_0`$, the laws and notation
of the [cubic-moment proof](cubic-moment-local.md), denoted C.
We refer to the [quantitative estimates](rootM2.md) as R, the
[local normalization](subcubic-moment-local.md) as S, and use
the [four-cycle](four-cycle-entropy.md) and
[operator](star-entropy.md) entropy inequalities.

**Theorem.** Fix $`0<\delta<1/6`$, $`M_0<\infty`$, and put

```math
\kappa=(1-6\delta)/(12-7\delta)>0.
```

For every nonnegative measurable rectangular kernel $`W`$ with both
degree functions one and $`\mathbb E W^{3-\delta}\le M_0`$,
uniformly as $`x=t(C_4,W)-1\downarrow0`$,

```math
t(H,W)\ge1+5x-O_{M_0,\delta}\big(
 x^{1+\kappa/4}(1+|\log x|)\big).
```

In particular $`t(H,W)\ge1+4x`$ for sufficiently small $`x`$
depending only on $`M_0,\delta`$. The third moment may be infinite.
No rank or contrast condition is imposed. The unrestricted question
remains open.

## A preliminary bound

For now take finite spaces, $`\mathbb E W^3\le M,\ M\ge1`$ and
$`x=\|U\|_{S_4}^4=\epsilon^4\le1`$ for $`U=W-1`$. We first record

```math
t(H,W)\ge 1-O(Mx)
\qquad\text{(1)}
```

with an absolute constant. We give the parameter dependence in the
proof of C. The case $`\epsilon=0`$ is immediate. For the triple
kernel $`S_0=D-1=P-N`$ of C and its centered cubic tensor $`B`$,

```math
\|N\|_2\lesssim M^{1/4}\epsilon^{3/2},\quad
 \mathbb E N^3\lesssim Mx,\quad
 \|B\|_2+\|P\|_2\lesssim\sqrt M\,\epsilon .
\qquad\text{(2)}
```

These are the estimates of (C3), using the truncation
$`\sqrt M/\epsilon`$ for the first as in (R2), the $`O(M)`$
bound on the weight norm in (C4), and
$`\mathbb E(\mathbb E_y|U(u,y)|^2)^2\le 2M`$ for the last.
Here $`\mathbb E|U|^3\le M`$ as in C.

In (C5) the third moment of $`\|L_y\|_2`$ is $`O(\sqrt M x)`$
and that of $`\|F_y\|_1`$ is $`O(Mx)`$ by the same truncation
integral there. Interpolation therefore gives $`O(Mx)`$ for
the third moments of $`\|N_y\|_2,\|n_y\|_2,\|p_y\|_2`$.
For $`A=Un`$, (C7) gives

```math
\|A\|_2\lesssim M^{1/4}\epsilon^{5/2},\qquad
 \|A\|_3\lesssim M^{1/3}\epsilon^2,\qquad
 \|A\|_6\lesssim M^{1/6}\epsilon .
```

Thus the consecutive terms in (C8) cost $`O(Mx)`$. In particular
the weighted part with $`U`$ costs at most
$`\|U\|_3(\|A\|_3^2+\|A\|_6\|UL\|_2)\lesssim Mx`$,
since $`\|UL\|_2\le\epsilon^3`$. For the nonconsecutive terms
the two-factor estimates in C cost
$`O(\sqrt M\,\epsilon^3\sqrt M\,\epsilon)=O(Mx)`$
before the final $`BBn`$ integral. That integral costs at most
$`4x`$ by $`n\le1`$, the row $`L^1`$ bound on $`U`$, and
$`\mathbb E K^2=x`$ for $`K=UU^*`$. This proves (1).

## Sharper bounds with a controlled lower moment

Assume in addition $`\mathbb E W^{8/3}\le M_1`$, now allowing
constants to depend on $`M_1`$. Set

```math
\begin{gathered}
 L_0=1+|\log\epsilon|,\quad
 \omega=M^{1/12}\epsilon^{1/6},\\
 \sigma=M^{5/8}\epsilon^{1/4},\qquad
 \rho=\sigma L_0^3,\qquad q=\rho^{1/3}.
 \end{gathered}
```

For sufficiently small $`\epsilon>0`$ and $`q\le1`$ we claim

```math
t(H,W)\ge 1+5x-O_{M_1}(qx).
\qquad\text{(3)}
```

Note that

```math
q=L_0 M^{5/24}\epsilon^{1/12}.
\qquad\text{(4)}
```

In particular $`q\le1`$ gives $`M\le\epsilon^{-2/5}`$
and $`\rho\le1`$.

We can suppose $`t(H,W)\le1+5x`$. Write

```math
h=M^{1/4}\epsilon^{-3/2},\qquad T=M^{5/8}\epsilon^{-7/4}.
```

Then $`\sqrt M/\epsilon\le h\le T\le\epsilon^{-2}`$.
For $`s=h,T`$ put $`G_s=W1_{\{W>s\}},\ V=W-G_s`$.
We have

```math
t(H,G_s)\lesssim M/s^2 .
\qquad\text{(5)}
```

Indeed $`\eta=\mathbb E G_s\le M/s^2\le\epsilon^2`$. The domination
bound (C2) gives $`\|V-1\|_{S_4}=O(\epsilon)`$, while
$`s\eta\le M/h=o(1)`$. Apply the local fixed point of S to $`V`$,
which needs only these smallness conditions, degrees at most one
and the cap $`s`$. Its normalized kernel $`V'`$ has
$`\mathbb E_{\rm new}(V')^3\lesssim M`$ and
$`t(H,V)\ge (1-O(\eta))t(H,V')`$. To see that
$`\|V'-1\|_{S_4}=O(\epsilon)`$, use the isometries of S. The term
$`m^{-1}\sqrt f\,(V-1)\sqrt g`$ costs $`O(\epsilon)`$
by bounded multiplication, and
$`m^{-1}\sqrt f\otimes\sqrt g-f^{3/2}\otimes g^{3/2}`$
has $`L^2`$ norm $`O(\sqrt\eta)`$ as in the
[two-normalization proof](fourteen.md).
Thus (1) gives $`t(H,V)\ge1-O(\eta+Mx)`$.
Since $`s\le\epsilon^{-2}`$ and
$`t(H,W)\ge t(H,V)+t(H,G_s)`$, this proves (5).

Two consequences are

```math
s\|G_s\|_{S_4}^2\lesssim\sigma\quad(s\ge\epsilon^{-1/2}),
 \qquad \|U\|_{L^{3/2}\to L^3}\lesssim\omega .
\qquad\text{(6)}
```

For the first, until $`s=T`$ use (C2) to get
$`O(s\epsilon^2+M/s)=O(\sigma)`$, since $`M\epsilon^{1/2}\le\sigma`$.
For $`s\ge T`$ use the four-cycle entropy inequality and (5) to get
$`s\|G_s\|_{S_4}^2\lesssim  M^{1/2+1/7}(M/T^2)^{1/14}=\sigma`$.
For the second bound, $`U-G_h`$ has $`L^2`$ operator norm
$`O(\epsilon)`$ by (C2) and kernel cap $`h`$ in absolute value.
Interpolation gives $`O(h^{1/3}\epsilon^{2/3})=O(\omega)`$.
For $`G_h`$ the operator entropy inequality and (5) give norm at most
$`O((M^2/h^2)^{1/18})=O(\omega)`$.

## Triple and slice estimates

We strengthen the lower-tail estimate to

```math
\mathbb E N^3\lesssim_{M_1} x .
\qquad\text{(7)}
```

For this step let $`V_0=W1_{\{W\le\epsilon^{-3}\}}`$,
$`U_0=V_0-1`$, and let $`B_2`$ be the rectangular kernel $`|U_0|^2`$
with pointwise square. We have
$`\|U_0\|_{S_4}\lesssim\epsilon`$ by (C2) and
$`\|U_0\|_{L^{3/2}\to L^3}\lesssim\omega`$
by the proof of (6), since the retained part above $`h`$ is
nonnegative and dominated by $`G_h`$.

We will choose a row weight using the estimate

```math
\|B_2\|_{L^3\to L^{3/2}}
 \lesssim_{M_1} \epsilon^{-1/9}+L_0(M\sigma)^{1/3}.
\qquad\text{(7a)}
```

Indeed $`B_2\le1+V_0^2`$. Below height $`\epsilon^{-1/2}`$
the squared kernel has $`L^{3/2}`$ norm $`O_{M_1}(\epsilon^{-1/9})`$,
since the truncated third moment is at most $`M_1\epsilon^{-1/6}`$.
This also bounds its $`L^3\to L^{3/2}`$ norm by Hölder.
Split the rest into dyadic bands $`J=W1_{\{s<W\le2s\}}`$,
cutting the last at $`\epsilon^{-3}`$.
For each band, the pointwise square $`J^2`$ has
$`L^\infty\to L^1`$ norm at most $`\mathbb E J^2\le M/s`$,
and $`L^2\to L^2`$ norm at most
$`2s\|J\|_{S_4}\lesssim\sqrt{s\sigma}`$ by positivity and (6).
Interpolation gives $`L^3\to L^{3/2}`$ norm
$`O((M\sigma)^{1/3})`$. Summing $`O(L_0)`$ bands proves (7a).

Let $`d_2(u)=\mathbb E_y U_0(u,y)^2`$ and consider on the row
space $`L^{3/2}`$ the map

```math
w\longmapsto 1+d_2+B_2|U_0^*w| .
```

By duality, (7a) and the norm bound on $`U_0`$, its Lipschitz
constant is

```math
O_{M_1}\big(\omega\epsilon^{-1/9}+L_0\omega(M\sigma)^{1/3}\big)
 =O_{M_1}\big(\epsilon^{1/45}+L_0\sigma\big)=o_{M_1}(1).
```

Here $`\omega\le\epsilon^{2/15}`$,
$`\omega(M\sigma)^{1/3}=\sigma`$, and $`\sigma L_0^3=\rho\le1`$.
Also $`\|d_2\|_{3/2}\lesssim_{M_1}1`$ by the row $`L^1`$ bound
and $`\mathbb E|U_0|^{5/2}=O_{M_1}(1)`$, since
$`d_2(u)^{3/2}\le\sqrt2\mathbb E_y|U_0(u,y)|^{5/2}`$.
The contraction principle gives a fixed point with $`w\ge1+d_2`$
and $`\|w\|_{3/2}=O_{M_1}(1)`$.

Put $`X(y)=\mathbb E_u w(u)(1+|U_0(u,y)|)`$.
Since $`X\le3\mathbb E w+U_0^*w`$,

```math
\mathbb E_y X(y)U_0(u,y)^2
 \le 3(\mathbb E w)d_2(u)+(B_2|U_0^*w|)(u)
 \lesssim_{M_1} w(u).
```

Apply (C4) to the negative part of the truncated expression
$`\mathbb E_u[\prod_i V_0(u,y_i)-1-\sum_i U_0(u,y_i)]`$
with row restriction $`\{w^{-1}>t\}`$ as in R.
Cauchy–Schwarz bounds
$`\min(w(u)^{-1},w(v)^{-1})  |\mathbb E_y X(y)U_0(u,y)U_0(v,y)|`$
by $`O_{M_1}(1)`$, and the remaining cubic factor integrates
to $`\|U_0\|_{S_4}^4=O(x)`$. The pair terms are $`O(x)`$
by the same nested masks as in R. The three column deficits
needed to recover $`N`$ lie in $`[0,1]`$ with means at most
$`M\epsilon^6\lesssim x`$. This proves (7).

With these parameters the estimates of R give

```math
\begin{aligned}
 \|B\|_2+\|P\|_2&\lesssim\epsilon\sqrt\rho,
 &\mathbb E_y\|L_y\|_2^3&\lesssim x\sqrt\rho,\\
 \mathbb E_y\|F_y\|_1^3&\lesssim x\rho,
 &\int W A^2+\left|\int W A(UL)\right|&\lesssim_{M_1} qx.
 \end{aligned}
\qquad\text{(8)}
```

Here are the parameter checks. The first part of (6) gives (R1)
for every $`c\ge\epsilon^{3/2}`$. Thus in (R3) one may take
$`c\ge\rho/12`$ for small $`\epsilon`$. In particular

```math
\Pr(|K|>s)\lesssim\sigma^2/s^4
 \quad\text{for }s\ge\rho/\epsilon^2.
\qquad\text{(9)}
```

Every middle band of (R4) is covered by (6) and the row split (R6)
is unchanged. For (R7), the two outer costs
$`\epsilon^{9/2}+M\epsilon^6`$ are $`O(x\rho)`$.
In (R8) use (7) instead of the second bound of (R2). The low and
high costs are $`O(\sqrt M\,\epsilon^{9/2}+M\epsilon^6)=O(qx)`$
by (2) and $`M\le\epsilon^{-2/5}`$, $`q\ge\epsilon^{1/12}`$.
For each middle band take $`\lambda=s\epsilon^2\sigma^{-1/3}`$
as in R with $`m_0=1`$, giving cost $`O_{M_1}(\sigma^{1/3}x)`$
per band. There are $`O(L_0)`$ bands. For the second integral of (R8)
the same cutoff $`q/\epsilon^2`$ works by
$`\sqrt{\rho/q}\le q`$. This proves (8).
The consecutive terms of (C8) now cost $`O_{M_1}(qx)`$ by the
expansion in R. That calculation uses only (7), (8), $`\rho\le1`$,
$`m_0=1`$ and $`\rho^{1/3}=q`$.

## Nonconsecutive triples

Write

```math
J=K^2 1_{\{|K|\le\epsilon^{-3}\}},\qquad V_*=U^* J U ,
```

where the square is pointwise. By (9), as at the end of R,

```math
\int(K^2-J)\lesssim\sigma^2\epsilon^6,\qquad
 \|J\|_2\lesssim\rho,\qquad
 \|V_*\|_{3/2}\lesssim \epsilon^{8/3}\rho^{2/3}.
\qquad\text{(10)}
```

Indeed $`\|J\|_2^2\lesssim\rho^2+\sigma^2 L_0`$ by integrating
the tail and using $`\mathbb E K^2=x`$ below $`\rho/\epsilon^2`$.
Interpolate $`\|V_*\|_1\le4x`$ and
$`\|V_*\|_2\lesssim\epsilon^2\rho`$.

For the two triples $`(a,c,d),(e,c,d)`$ and the pair $`(a,e)`$
after the outer integration in C, write
$`P=B+N+\sum L`$ and $`p=n+L`$.
The possible terms with two $`B`$'s have pair $`n`$, since (C8)
contains at most two $`P`$'s. Their integral is
$`\langle n,V_*\rangle+O(\sigma^2\epsilon^6)`$
by (10) and the row $`L^1`$ bounds. This costs $`O_{M_1}(qx)`$
by (7), (10) and $`\rho^{2/3}\le q`$.

Terms without $`B`$ cost $`O(M^{3/4}\epsilon^{9/2})`$ by (2)
and the two-factor estimates of C. This is $`O(qx)`$ since
$`M\le\epsilon^{-2/5}`$ and $`q\ge\epsilon^{1/12}`$.
With one $`B`$ and at least one $`L`$, the same estimates give
$`O(\epsilon\sqrt\rho\,\epsilon^2 M^{1/4}\epsilon^{3/2}) =O(qx)`$ by (8).

It remains to bound the signed integral

```math
I=\int B(a,c,d)N(e,c,d)n(a,e).
```

By Cauchy–Schwarz after integrating $`a`$, and then squaring out
the $`B`$ contraction,

```math
|I|^2\le\|N\|_2^2
 \int_{u,v,e}K(u,v)^2 A(u,e)A(v,e).
```

Replacing $`K^2`$ by $`J`$ costs $`O(\sigma^2\epsilon^6)`$ inside
the right-hand integral by (10) and $`|A|\le2`$.
The result is $`\langle nn^*,V_*\rangle`$ with
$`\|nn^*\|_3\le\int\|n(\cdot,e)\|_3^2\,d\nu(e)\le\|n\|_3^2`$
by Minkowski and Hölder. Hence

```math
|I|
 \lesssim_{M_1}x^{1/3}
 \left(x^{2/3}\epsilon^{8/3}\rho^{2/3}
                 +\sigma^2\epsilon^6\right)^{1/2}
 \lesssim_{M_1} qx .
```

Here we used $`\|N\|_2\le\|N\|_3`$ and (7), and for the tail
$`\sigma\le\rho\le1`$. This completes (3) by (C8).

## Passage to the subcubic range

The estimate (3) passes to arbitrary probability spaces by finite
product partition approximation in $`L^3`$, as in C. Both moment
bounds are preserved and the centered $`S_4`$ norm cannot increase.
For small $`\epsilon`$, $`q`$ is increasing in $`\epsilon`$ for fixed
$`M`$, directly from its definition.

Now take the data of the theorem and set
$`\lambda=26/(12-7\delta)`$. Then

```math
\lambda(1-\delta)/2=1+\kappa,\qquad
 \lambda(2-\delta)=4+4\kappa+\lambda\delta,\qquad
 \tfrac1{12}-\tfrac5{24}\lambda\delta=\kappa.
```

For $`\epsilon=x^{1/4}>0`$ apply the truncation of S at
$`\epsilon^{-\lambda}`$ and its local normalization. The estimates
(S2)–(S4) give $`W'`$ of both degrees one with

```math
\begin{gathered}
\epsilon'=\|W'-1\|_{S_4}
        =\epsilon+O_{M_0,\delta}(\epsilon^{1+\kappa}),\\
 t(H,W)\ge(1-O_{M_0,\delta}(\epsilon^{4+4\kappa}))t(H,W'),\\
M'=\mathbb E_{\rm new}(W')^3\lesssim_{M_0,\delta}
              \epsilon^{-\lambda\delta}.
\end{gathered}
```

In addition $`\mathbb E_{\rm new}(W')^{8/3}\lesssim_{M_0,\delta}1`$
because the change of laws leaves factors $`f^{1/3}g^{1/3}\le2`$
and $`8/3<3-\delta`$. By (4) applied with $`M',\epsilon'`$,
the new $`q`$ is $`O_{M_0,\delta}( \epsilon^\kappa(1+|\log\epsilon|))`$, which tends to zero.
Thus (3) applies for sufficiently small $`\epsilon`$ and gives
the theorem. At $`x=0`$, $`W=1`$ almost everywhere.

## Dependencies

Dependencies: the [cubic-moment proof](cubic-moment-local.md), [M-dependent quantitative estimates](rootM2.md), [local normalization](subcubic-moment-local.md), [two-normalization proof](fourteen.md), and the [four-cycle](four-cycle-entropy.md) and [operator](star-entropy.md) entropy inequalities.
