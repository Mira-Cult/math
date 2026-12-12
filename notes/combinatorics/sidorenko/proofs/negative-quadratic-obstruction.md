# A necessary negative-quadratic obstruction

Let $`H=K_{5,5}\setminus C_{10}`$, with edges $`a_i b_j`$
when $`j-i\in\{-1,0,1\}\pmod5`$. Let $`W\ge0`$ be a
finite rectangular kernel under positive probability laws, with
both degree functions one. Put

```math
x=t(C_4,W)-1>0,\qquad U=W-1.
```

On the probability law $`d\pi(x,y)=W(x,y)d\mu(x)d\nu(y)`$
let $`T`$ be the selfadjoint five-rung transfer with kernel
$`W(x,y')W(x',y)`$. Decompose

```math
T=P+S+B,
```

where $`P`$ has kernel one, $`S`$ has kernel
$`U(x,y')+U(x',y)`$, and $`B`$ has kernel
$`U(x,y')U(x',y)`$. For a selfadjoint operator $`A`$, write
$`A_-\ge0`$ for its negative part.

**Proposition.** If $`t(H,W)<1`$, then

```math
\|B_-\|_{S_5}>
 \big((1+x)^5-1\big)^{1/5}
 -\bigg(x\min\Big\{x^{1/4},\frac{5^5}{6^6}\Big\}\bigg)^{1/5}.
\qquad\text{(1)}
```

The right side is positive. In particular, along any sequence
of such violations with $`x\downarrow0`$,

```math
\mathrm{tr}B_-^5\ge(5-o(1))x.
\qquad\text{(2)}
```

This is a necessary structural condition, not a proof of
the unrestricted inequality for $`H_0`$.

## Proof

The five-rung identity gives $`t(H,W)=\mathrm{tr}T^5`$.
The four-cycle identity gives
$`\langle\mathbf1,T\mathbf1\rangle_\pi=1+x`$.
Since $`T`$ has a nonnegative symmetric kernel, its Perron
eigenvalue $`\rho`$ is at least $`1+x`$. Let
$`\lambda_i^-`$ be its negative eigenvalue magnitudes. If
$`\mathrm{tr}T^5<1`$, then

```math
\sum_i(\lambda_i^-)^5
 >\rho^5-1\ge(1+x)^5-1.
\qquad\text{(3)}
```

Let $`s_i`$ be the positive singular values of $`U`$.
Biregularity makes the constant directions separate, and
$`x=\sum_i s_i^4`$, $`0\le s_i\le1`$. The row and column
coordinate lifts to $`L^2(\pi)`$ are isometries with cross
inner products $`s_i`$ on the $`i`$-th singular pair. Their
sum and difference vectors show that the nonzero spectrum of
$`S`$ consists of

```math
s_i(1+s_i),\qquad -s_i(1-s_i)
```

for each $`i`$. Therefore

```math
\begin{aligned}
 \|S_-\|_{S_5}^5
 &=\sum_i s_i^5(1-s_i)^5\\
 &\le x\min\Big\{x^{1/4},\max_{0\le s\le1}s(1-s)^5\Big\}\\
 &=x\min\Big\{x^{1/4},\frac{5^5}{6^6}\Big\}.
 \end{aligned}
\qquad\text{(4)}
```

The maximum occurs at $`s=1/6`$. This is the
single-coordinate estimate underlying [PW26b, Lemma 4.1].

Since $`P`$, $`S_+`$ and $`B_+`$ are positive semidefinite,
$`T\ge-(S_-+B_-)`$. The min-max principle for negative
eigenvalues and the Schatten triangle inequality yield

```math
\|T_-\|_{S_5}
 \le\|S_-+B_-\|_{S_5}
 \le\|S_-\|_{S_5}+\|B_-\|_{S_5}.
```

Combining with (3) and (4) gives (1). Positivity of its right
side follows from $`(1+x)^5-1\ge5x`$ and
$`5^5/6^6<5`$. As $`x\downarrow0`$, the second term in
(1) is at most $`x^{1/4}=o(x^{1/5})`$; expanding the fifth
power proves (2).
