# A quantitative cubic estimate with exponent 1/15

Use the graph, probability laws and degree-one hypotheses of C
(cubic-moment-local.md, mathematical source )
and the notation of B (bounded-cubic-moment.md, ).
We use the square entropy inequality and some estimates of Q
(four-cycle-entropy.md and quantitative-cubic.md, ).
All constants are absolute.

**Proposition.** Write
$`x=t(C_4,W)-1=\epsilon^4`$, $`q=\epsilon^{1/15}=x^{1/60}`$.
If $`\mathbb E W^3\le M,\ 0<q\le1/2,\ Mq\le1`$, then

```math
t(H,W)\ge1+(5-O(Mq))x.
```

As in Q, by finite product partition approximation in $`L^3`$
it suffices to consider finite data and assume $`t(H,W)\le1+5x`$.
The case $`x=0`$ has $`W=1`$ almost everywhere.

## Tail bounds

Set

```math
\sigma=M\epsilon^{10/49},\qquad \rho=Mq^3=M\epsilon^{1/5}.
```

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
since $`M^{1/2+1/7+1/14}\le M`$.

We retain (Q3) unchanged,

```math
\|N\|_2\lesssim M^{1/4}\epsilon^{3/2},\qquad
 \mathbb E N^3\lesssim M x .
\qquad\text{(2)}
```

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
$`L^2`$ norm $`O(\rho/s)`$ by (1). Hence
$`\Pr(|K|>s)\lesssim\rho^2/s^4`$.
Integrating above $`\rho/\epsilon^2`$ and using $`\mathbb E K^2=x`$
below gives $`\|B\|_2^2=\mathbb E K^3\lesssim\rho\epsilon^2`$,
and $`\|P\|_2\le\|B\|_2+3\epsilon^2`$.
The second inequality in (3) follows as in (Q5) with
$`c=s^2/8\ge\epsilon^{4/7}`$ for $`s\ge\sqrt\rho`$.
Here both lower bounds on $`c`$ follow from
$`\rho\ge\epsilon^{1/5}`$ and $`\epsilon\le 2^{-15}`$.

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
\qquad\text{(4)}
```

Here $`J^{3/2}`$ is a pointwise power. In particular
$`\mathbb E_y\|U^*M_{j}U\|_1^3\le125x\|J^{3/2}\|_{\rm op}^2`$
using the row $`L^1`$ bound twice on the heavy part.

Split $`\epsilon^{-1/2}<W\le\epsilon^{-3}`$ into dyadic bands
$`J=W1_{\{s<W\le 2s\}}`$ (cut the last one at the upper endpoint).
For each,

```math
\|J^{3/2}\|_{\rm op}^2\le2s\|J\|_{S_4}^2\lesssim\sigma .
\qquad\text{(5)}
```

In fact (C2) bounds $`s\|J\|_{S_4}^2`$ by
$`O(s\epsilon^2+M/s)=O(\sigma)`$ up to $`s=\epsilon^{-10/7}`$,
and above this threshold (1) applies with $`c=s\epsilon^2`$.
Summing the $`O(1+|\log\epsilon|)`$ norms of $`J^{3/2}`$ before
applying (4) controls the whole middle range.
Below the range the slice $`L^1`$ norm is at most
$`\epsilon^{-1/2}\epsilon^2`$ by Schatten Hölder; above it the
norm is bounded by four times a column mass at most one and with
expectation at most $`M\epsilon^6`$. Consequently

```math
\mathbb E_y\|F_y\|_1^3\lesssim x\rho+\epsilon^{9/2}+M\epsilon^6
 \lesssim x\rho, \qquad F_y=U^*M_{W(\cdot,y)}U.
\qquad\text{(6)}
```

For $`A=Un,\ n(a,y)=\mathbb E_b N(a,y,b)`$, we next prove

```math
\int W A^2\lesssim Mq x,\qquad
 \left|\int W A(UL)\right|\lesssim Mq x.
\qquad\text{(7)}
```

The low and high ranges in the first integral cost at most
$`\epsilon^{-1/2}\epsilon^2\|n\|_2^2+4M\epsilon^6\lesssim Mq x`$
by (2) and $`|A|\le2`$. Fix a middle band $`J`$ as above.
Take $`\lambda=s\epsilon^2(M/\sigma)^{1/3}`$ and $`m=n1_{\{n\le\lambda\}}`$.
The part $`n-m`$ costs, by the band cap,

```math
\int J (U(n-m))^2
 \le 2s\epsilon^2\|n-m\|_2^2\lesssim
 s\epsilon^2 Mx/\lambda=(M^2\sigma)^{1/3}x.
```

For $`m`$, the light rows at $`y`$ cost at most
$`b_y^{2/3}\|n(\cdot,y)\|_2^2`$ by the second bound in (4).
Apply (B7) to the kernel of heavy entries.
Its column mass is at most $`b_y^{2/3}`$, and its $`S_4`$ norm
is at most $`\|J\|_{S_4}`$ by positivity. Together these give

```math
\begin{aligned}
 \int J(Um)^2
 &\le5\mathbb E_y b_y^{2/3}\|n(\cdot,y)\|_2^2
       +2\epsilon\|J\|_{S_4}\|m^2\|_2\\
 &\lesssim(x\sigma)^{1/3}(Mx)^{2/3}
       +\epsilon(\sigma/s)^{1/2}(\lambda Mx)^{1/2}
 \lesssim (M^2\sigma)^{1/3}x .
 \end{aligned}
```

Here (2), (4), (5) give the requisite integrals of $`n^3,b_y^2`$.
Combine the two parts by $`(z+w)^2\le2z^2+2w^2`$, then sum
over the bands, using
$`(1+|\log\epsilon|)(M^2\sigma)^{1/3}\lesssim(M^2\rho)^{1/3}=Mq`$.
This proves the first bound of (7).
For the second, split at $`W=q/\epsilon^2`$ as in Q. Pairing in
$`L^2`$ below and $`S_4,S_{4/3}`$ above costs
$`O((\sqrt{q Mq}+\sqrt{\rho/q})x)=O(Mq x)`$ by (1).

## Expansion

Use the pointwise bound (C8). For consecutive errors use the
bilinear forms of C. The only middle $`P_y`$ case uses

```math
P_y=N_y+1\otimes L_y+L_y\otimes1+F_y
```

with the $`F_y`$ term giving exactly the sum of integrals in (7).
Write $`N_y=D_y+E_y`$, where
$`D_y=\min(N_y,|F_y|)`$ and $`0\le E_y\le 1\otimes |L_y|+|L_y|\otimes1`$.
By (2), (6), and the interpolation in (C5),

```math
\mathbb E_y\|D_y\|_2^3\lesssim x M^{3/4}\rho^{1/4}.
```

Each end factor $`n_y,p_y`$ is the integral of $`D_y`$ in one
variable plus a remainder of $`L^2`$ norm at most $`3\|L_y\|_2`$,
since $`p_y=n_y+L_y`$. If at least one of the three factors uses a
remainder or an $`L_y`$ term, Hilbert–Schmidt and Hölder in $`y`$
bound its integral by a constant times

```math
\big[(x\sqrt\rho)(xM^{3/4}\rho^{1/4})^2\big]^{1/3}
 = x M^{1/2}\rho^{1/3}\le Mq x
```

by (3). With only $`D_y`$'s, let $`v`$ be its one-variable
projection. For fixed $`y`$,

```math
|\langle v,D_y v\rangle|
 \le\|D_y\|_3\|v\|_{3/2}^2
 \le\|D_y\|_3\|D_y\|_{3/2}^2
 \le\|D_y\|_3^2\|D_y\|_1 .
```

The integral in $`y`$ is $`O((Mx)^{2/3}(\rho x)^{1/3})=O(Mq x)`$
by (2), (6).

For nonconsecutive terms, use the two-factor estimates and the
replacements $`P\to B`$ in C. By (2), (3) and
$`\|P-B\|_2\le\|N\|_2+3\epsilon^2`$, these cost
$`O(\sqrt M\,\epsilon^3\epsilon\sqrt\rho)=O(Mq x)`$.
It remains to estimate (B8). Put $`z(u)=\epsilon^2 d_2(u)`$
and $`b=\sqrt{M\rho}`$. For $`c\ge b`$ and $`I=\{z>c\}`$,
$`\mu(I)\le2Mx/c^2`$. Take $`\gamma=c\sqrt{\rho/M}\ge\rho`$.
By (1) for the part above $`\gamma/\epsilon^2`$ and the row degree
bound for the rest, as in B,

```math
\|1_I U\|_{S_4}^2\lesssim
 \epsilon^2(\rho/\gamma+M\gamma/c^2+M\epsilon^2/c^2)
 \lesssim \epsilon^2 b/c .
```

Split $`z`$ at $`b`$ and then at $`2^j b`$, $`j\ge0`$.
The first piece of $`M_{z^{1/6}}U`$ costs at most
$`\epsilon b^{1/6}`$ in $`S_4`$, and the piece above $`2^j b`$
up to $`2^{j+1} b`$ costs $`O(\epsilon b^{1/6}2^{-j/3})`$.
Thus $`\|M_{z^{1/6}}U\|_{S_4}\lesssim\epsilon b^{1/6}`$.
By (2) and the row interpolation of C the inner absolute value
in (B8) is $`O(M^{1/3}(z(u)z(v))^{1/3})`$.
The whole integral is therefore at most a constant times

```math
M^{1/3}\|M_{z^{1/6}}U\|_{S_4}^4
 \lesssim x M^{1/3} b^{2/3}=Mq x .
```

This bounds every error term in (C8), proving the proposition.

## Dependencies

The C-, B-, and Q-numbered estimates refer to the [cubic-moment neighbourhood](cubic-moment-local.md), [bounded-third-moment extension](bounded-cubic-moment.md), and [earlier quantitative cubic estimate](quantitative-cubic.md). The global square inequality is the [four-cycle entropy bound](four-cycle-entropy.md).
