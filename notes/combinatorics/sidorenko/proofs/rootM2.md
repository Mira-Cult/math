# A quantitative cubic estimate with exponent 1/15

Use the graph, probability laws and degree-one hypotheses of C
(cubic-moment-local.md, mathematical source )
and the notation of B (bounded-cubic-moment.md, ).
We use the square entropy inequality and some estimates of Q
(four-cycle-entropy.md and quantitative-cubic.md, ).
All constants are absolute.

**Proposition.** Write
$`x=t(C_4,W)-1=\epsilon^4`$, $`q=M^{4/7}\epsilon^{1/15}`$.
If $`\mathbb E W^3\le M,\ 0<\epsilon\le2^{-15},\ q\le1`$, then

```math
t(H,W)\ge1+(5-O(q))x.
```

As in Q, by finite product partition approximation in $`L^3`$
it suffices to consider finite data and assume $`t(H,W)\le1+5x`$.
The case $`x=0`$ has $`W=1`$ almost everywhere.

## Tail bounds

Set

```math
\sigma=M^{5/7}\epsilon^{10/49},\qquad
 \rho=M^{5/7}\epsilon^{1/5}.
```

Then $`M\rho=q^3\le1`$ and $`M\le\epsilon^{-7/60}`$.
In particular $`\sigma(1+|\log\epsilon|)^3\lesssim\rho`$.
The proof of (Q2) with the threshold $`\epsilon^{-10/7}`$ gives

```math
c\ge\epsilon^{4/7},\quad G_c=W1_{\{W>c/\epsilon^2\}}
 \quad\Longrightarrow\quad \|G_c\|_{S_4}^2\lesssim\epsilon^2\sigma/c .
\qquad\text{(1)}
```

Indeed $`V=W1_{\{W\le\epsilon^{-10/7}\}}`$ has deleted mass at most
$`M\epsilon^{20/7}`$, so $`\|V-1\|_{S_4}=O(\epsilon)`$ by (C2).
The rung operator on $`V\,d\mu d\nu`$ differs from the constant
kernel by $`O(\epsilon+\epsilon^2\epsilon^{-10/7})=O(\epsilon^{4/7})`$
in $`S_4`$ as in B. Thus the sum of fifth powers of negative
eigenvalue magnitudes is $`O(\epsilon^{20/7})`$, whereas the largest
eigenvalue is at least $`(\mathbb E V)^3`$ by Q. Hence
$`t(H,V)\ge1-O(M\epsilon^{20/7})`$, giving $`t(H,G_c)=O(M\epsilon^{20/7})`$.
Use $`\mathbb E G_c\le M\epsilon^4/c^2`$ in (Q1) to obtain (1),
since $`M^{1/2+1/7+1/14}=M^{5/7}`$.

The first bound in (Q3) follows as there by truncating at
$`\sqrt M/\epsilon`$. For the second we will sharpen its dependence on $`M`$.
We claim

```math
\|N\|_2\lesssim M^{1/4}\epsilon^{3/2},\qquad
 \mathbb E N^3\lesssim \sqrt M\, x .
\qquad\text{(2)}
```

The proof of the second bound is deferred to the next section.
We also have

```math
\|B\|_2+\|P\|_2\lesssim\epsilon\sqrt\rho,\qquad
 \mathbb E_y\|L_y\|_2^3\lesssim x\sqrt\rho,
\qquad\text{(3)}
```

where $`B`$ inside a norm denotes the centered cubic tensor of C.
For the first inequality, at $`s\ge\rho/\epsilon^2`$ take
$`c=s\epsilon^2/12\ge\epsilon^{4/7}`$.
In $`K=UU^*`$ split $`U=U_0+G_c`$. The three terms involving
$`U_0`$ have total absolute value at most $`6c/\epsilon^2=s/2`$
by its cap and section $`L^1`$ bounds. The remaining term has
$`L^2`$ norm $`O(\sigma/s)`$ by (1). Hence
$`\Pr(|K|>s)\lesssim\sigma^2/s^4`$.
Integrating above $`\rho/\epsilon^2`$ and using $`\mathbb E K^2=x`$
below gives $`\|B\|_2^2=\mathbb E K^3\lesssim\rho\epsilon^2`$,
and $`\|P\|_2\le\|B\|_2+3\epsilon^2`$.
The second inequality in (3) follows as in (Q5) with
$`c=s^2/8\ge\epsilon^{4/7}`$ for $`s\ge\sqrt\rho`$.
Here both lower bounds on $`c`$ follow from
$`\rho\ge\epsilon^{1/5}`$ and $`\epsilon\le 2^{-15}`$.

## The lower tail of the triple kernel

Split $`\epsilon^{-1/2}<W\le\epsilon^{-3}`$ into dyadic bands
$`J=W1_{\{s<W\le 2s\}}`$ (cut the last one at the upper endpoint).
For each,

```math
\|J^{3/2}\|_{\rm op}^2\le2s\|J\|_{S_4}^2\lesssim\sigma .
\qquad\text{(4)}
```

In fact (C2) bounds $`s\|J\|_{S_4}^2`$ by
$`O(s\epsilon^2+M/s)=O(\sigma)`$ up to $`s=\epsilon^{-10/7}`$,
and above this threshold (1) applies with $`c=s\epsilon^2`$.
For the entire middle range $`J_*=W1_{\{\epsilon^{-1/2}<W\le\epsilon^{-3}\}}`$,
summing the $`O(1+|\log\epsilon|)`$ norms gives
$`\|J_*^{3/2}\|_{\rm op}\lesssim\sqrt{\rho}`$.

Set $`V_0=W1_{\{W\le\epsilon^{-3}\}},\ U_0=V_0-1`$.
By (C2) the upper tail has $`S_4`$ norm $`O(\epsilon)`$ since
its mass is at most $`M\epsilon^6`$. Thus

```math
\|U_0\|_{S_4}\lesssim\epsilon,\qquad
 \|U_0\|_{L^{3/2}\to L^3}\lesssim \rho^{1/3}.
\qquad\text{(5)}
```

For the second estimate, $`U_0-J_*`$ has $`L^\infty`$ norm
at most $`\epsilon^{-1/2}`$ and operator norm at most
$`O(\epsilon+\sqrt{M\epsilon})`$ by (C2) on the tail above
$`\epsilon^{-1/2}`$. Interpolation between $`L^1\to L^\infty`$
and $`L^2\to L^2`$ costs
$`O(M^{1/3}\epsilon^{1/6})=O(\rho^{1/3})`$.
For $`J_*`$, Hölder gives

```math
\begin{aligned}
 |\langle f,J_* g\rangle|
 &\le\langle |f|^{3/4},J_*^{3/2}|g|^{3/4}\rangle^{2/3}
   \left(\int |f(u)|^{3/2}|g(y)|^{3/2}\,d\mu(u)d\nu(y)\right)^{1/3}\\
 &\le \|J_*^{3/2}\|_{\rm op}^{2/3}\|f\|_{3/2}\|g\|_{3/2}.
 \end{aligned}
```

Let $`d_i(u)=\mathbb E_y |U_0(u,y)|^i`$. Define

```math
w=1+d_2+M^{-1/6}d_3^{2/3},\qquad
 X(y)=\mathbb E_u w(u)(1+|U_0(u,y)|).
```

Since $`\mathbb E d_3\lesssim M`$ and $`d_2^2\le2d_3`$,
$`\|w\|_{3/2}\lesssim\sqrt M`$. Furthermore $`X\le3\mathbb E w+U_0^*w`$
by $`V_0\ge0`$. Thus (5) and Hölder yield

```math
\mathbb E_y X(y)U_0(u,y)^2
 \lesssim \sqrt M\big(d_2(u)+\rho^{1/3}d_3(u)^{2/3}\big)
 \lesssim\sqrt M\,w(u),
```

using $`\rho^{1/3}\le M^{-1/6}`$.

Apply the layer-cake proof (C4) to the negative part $`N_0`$ of
$`\mathbb E_u[\prod_{i=1}^3 V_0(u,y_i)-1-\sum_i U_0(u,y_i)]`$.
This negative part is at most one since the column means of $`U_0`$
are nonpositive. Use row restriction $`A_t=\{w^{-1}>t\}`$, with
$`Z=\sum_i X(y_i)`$ as in C. On the complement the integrated negative
contribution is at most $`tZ`$, so (C4) holds with these choices.
In the cubic term its weighted inner product now satisfies

```math
\min(w(u)^{-1},w(v)^{-1})
 \left|\mathbb E_y X(y)U_0(u,y)U_0(v,y)\right|\lesssim\sqrt M
```

by Cauchy–Schwarz. The remaining factor integrates to
$`\|U_0\|_{S_4}^4\lesssim x`$. For the pair terms the same change
of variable and nested mask argument use only $`X>0`$ and the nested
row supports of $`\{w(u)^{-1}X(y)>s\}`$, giving $`O(x)`$.
Hence $`\mathbb E N_0^3\lesssim\sqrt M x`$.
Finally $`N\le N_0+\sum_i (1-\mathbb E_u V_0(u,y_i))`$
by $`V_0\le W`$. Each extra deficit lies in $`[0,1]`$ with mean at
most $`M\epsilon^6\lesssim\sqrt M x`$. This proves (2).

## Slices and weighted integrals

Use $`a(u)=\mathbb E_v K(u,v)^2`$, so $`\mathbb E a=x`$.
For $`J\le W`$ nonnegative, let $`j(u)=J(u,y)`$ and
$`b_y=\int j^{3/2}\sqrt a`$. Call rows with $`ja>b_y^{2/3}`$
heavy and the other rows light, at this fixed $`y`$.
Writing $`j_h,j_l`$ for the two parts, the splitting in Q gives

```math
\int j_h\le b_y^{2/3},\qquad
 \|U^*M_{j_l}U\|_{S_2}^2\le \int j_l^2 a\le b_y^{4/3},
 \qquad \mathbb E_y b_y^2\le x\|J^{3/2}\|_{\rm op}^2.
\qquad\text{(6)}
```

Here $`J^{3/2}`$ is a pointwise power. In particular
$`\mathbb E_y\|U^*M_{j}U\|_1^3\le125x\|J^{3/2}\|_{\rm op}^2`$
using the row $`L^1`$ bound twice on the heavy part.

Apply (6) to the entire middle range $`J_*`$ above.
Below the range the slice $`L^1`$ norm is at most
$`\epsilon^{-1/2}\epsilon^2`$ by Schatten Hölder; above it the
norm is bounded by four times a column mass at most one and with
expectation at most $`M\epsilon^6`$. Consequently

```math
\mathbb E_y\|F_y\|_1^3\lesssim x\rho+\epsilon^{9/2}+M\epsilon^6
 \lesssim x\rho, \qquad F_y=U^*M_{W(\cdot,y)}U.
\qquad\text{(7)}
```

For $`A=Un,\ n(a,y)=\mathbb E_b N(a,y,b)`$, we next prove
with $`m_0=\sqrt M`$,

```math
\int W A^2\lesssim q x,\qquad
 \left|\int W A(UL)\right|\lesssim q x.
\qquad\text{(8)}
```

The low and high ranges in the first integral cost at most
$`\epsilon^{-1/2}\epsilon^2\|n\|_2^2+4M\epsilon^6\lesssim q x`$
by (2) and $`|A|\le2`$. Fix a middle band $`J`$ as above.
Take $`\lambda=s\epsilon^2(m_0/\sigma)^{1/3}`$ and $`m=n1_{\{n\le\lambda\}}`$.
The part $`n-m`$ costs, by the band cap,

```math
\int J (U(n-m))^2
 \le 2s\epsilon^2\|n-m\|_2^2\lesssim
 s\epsilon^2 m_0 x/\lambda=(m_0^2\sigma)^{1/3}x.
```

For $`m`$, the light rows at $`y`$ cost at most
$`b_y^{2/3}\|n(\cdot,y)\|_2^2`$ by the second bound in (6).
Apply (B7) to the kernel of heavy entries.
Its column mass is at most $`b_y^{2/3}`$, and its $`S_4`$ norm
is at most $`\|J\|_{S_4}`$ by positivity. Together these give

```math
\begin{aligned}
 \int J(Um)^2
 &\le5\mathbb E_y b_y^{2/3}\|n(\cdot,y)\|_2^2
       +2\epsilon\|J\|_{S_4}\|m^2\|_2\\
 &\lesssim(x\sigma)^{1/3}(m_0 x)^{2/3}
       +\epsilon(\sigma/s)^{1/2}(\lambda m_0 x)^{1/2}
 \lesssim (m_0^2\sigma)^{1/3}x .
 \end{aligned}
```

Here (2), (6), (4) give the requisite integrals of $`n^3,b_y^2`$.
Combine the two parts by $`(z+w)^2\le2z^2+2w^2`$, then sum
over the bands, using
$`(1+|\log\epsilon|)(m_0^2\sigma)^{1/3}\lesssim(m_0^2\rho)^{1/3}=q`$.
This proves the first bound of (8).
For the second, split at $`W=q/\epsilon^2`$ as in Q. Pairing in
$`L^2`$ below and $`S_4,S_{4/3}`$ above costs
$`O((q+\sqrt{\rho/q})x)=O(q x)`$ by (1).

## Expansion

Use the pointwise bound (C8). For consecutive errors use the
bilinear forms of C. The only middle $`P_y`$ case uses

```math
P_y=N_y+1\otimes L_y+L_y\otimes1+F_y
```

with the $`F_y`$ term giving exactly the sum of integrals in (8).
Write $`N_y=D_y+E_y`$, where
$`D_y=\min(N_y,|F_y|)`$ and $`0\le E_y\le 1\otimes |L_y|+|L_y|\otimes1`$.
By (2), (7), and the interpolation in (C5),

```math
\mathbb E_y\|D_y\|_2^3\lesssim x m_0^{3/4}\rho^{1/4}.
```

Each end factor $`n_y,p_y`$ is the integral of $`D_y`$ in one
variable plus a remainder of $`L^2`$ norm at most $`3\|L_y\|_2`$,
since $`p_y=n_y+L_y`$. If at least one of the three factors uses a
remainder or an $`L_y`$ term, Hilbert–Schmidt and Hölder in $`y`$
bound its integral by a constant times

```math
\big[(x\sqrt\rho)(xm_0^{3/4}\rho^{1/4})^2\big]^{1/3}
 = x m_0^{1/2}\rho^{1/3}\le q x
```

by (3). With only $`D_y`$'s, let $`v`$ be its one-variable
projection. For fixed $`y`$,

```math
|\langle v,D_y v\rangle|
 \le\|D_y\|_3\|v\|_{3/2}^2
 \le\|D_y\|_3\|D_y\|_{3/2}^2
 \le\|D_y\|_3^2\|D_y\|_1 .
```

The integral in $`y`$ is $`O((m_0 x)^{2/3}(\rho x)^{1/3})=O(q x)`$
by (2), (7).

For nonconsecutive terms, use the two-factor estimates and the
replacements $`P\to B`$ in C. By (2), (3) and
$`\|P-B\|_2\le\|N\|_2+3\epsilon^2`$, these cost
$`O(\sqrt M\,\epsilon^3\epsilon\sqrt\rho)=O(q x)`$.
Here $`M\rho=q^3\le1`$. For the final $`BBn`$ term in C,
put $`R=K^2 1_{\{|K|\le\epsilon^{-3}\}}`$, with the square
taken pointwise. The weak tail for $`K`$ proved above gives

```math
\int (K^2-R)\lesssim \sigma^2\epsilon^6,\qquad
 \|R\|_2^2\lesssim \rho^2+\sigma^2(1+|\log\epsilon|)\lesssim\rho^2.
```

For the second bound use $`\mathbb E K^2=x`$ below
$`\rho/\epsilon^2`$ and integrate the weak tail up to $`\epsilon^{-3}`$.
Since the inner absolute value in (B8) is at most four, replacing
$`K^2`$ by $`R`$ in the signed integral costs $`O(qx)`$.
The resulting signed integral is $`\langle n,U^*R U\rangle`$.
We have $`\|U^*R U\|_1\le4x`$ by the section $`L^1`$ bound
and $`\|U^*R U\|_2\lesssim\epsilon^2\rho`$ by the operator norm.
Hence Hölder and interpolation give

```math
|\langle n,U^*R U\rangle|
 \lesssim (m_0x)^{1/3}x^{1/3}(\epsilon^2\rho)^{2/3}
 \lesssim qx .
```

This bounds every error term in (C8), proving the proposition.

## Dependencies

Dependencies: the [cubic-moment neighbourhood](cubic-moment-local.md), [bounded-third-moment estimate](bounded-cubic-moment.md), [earlier quantitative estimate](quantitative-cubic.md), and [four-cycle entropy inequality](four-cycle-entropy.md).
