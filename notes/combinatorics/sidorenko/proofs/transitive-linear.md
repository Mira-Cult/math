# A linear contrast test under transitivity on positive entries

Use the graph $`H`$, probability laws and notation of the
[earlier transitive estimate](transitive.md) for $`H_0`$.
Thus $`W`$ is a nonnegative kernel on finite probability spaces
with positive atom masses $`\mu,\nu`$, its degrees are one,
$`W\le C`$, and $`x=t(C_4,W)-1`$.

**Theorem.** Suppose the group of law-preserving permutations on
the two sides preserving $`W`$ acts transitively on its positive
entries. With $`z=Cx`$,

```math
z\le1/2500\ \Longrightarrow\ t(H,W)\ge1+4x,\qquad
 z\le1/1000\ \Longrightarrow\ t(H,W)\ge1+2x.
 \tag{1}
```

Uniformly as $`z\to0`$ one has
$`t(H,W)\ge1+(5-O(\sqrt x+z))x`$.
This gives a larger exponent of $`x`$ than the $`C\sqrt x`$ test,
with different constants. The unrestricted Sidorenko inequality for $`H_0`$ remains open.

Write $`U=W-1,\ K=UU^*,\ L=U^*U`$. Subscripts $`u,w`$ denote
row sections. Thus $`K(u,w)=\int W_u W_w\,d\nu-1`$,
and $`\mathbb E K^2=\mathbb E L^2=x`$ for pointwise squares.
Set

```math
q=13\sqrt x+3z.
```

We will prove

```math
q\le7/100\ \Longrightarrow\ t(H,W)\ge1+(5-36q)x .
 \tag{2}
```

This gives the asymptotic bound. For (1) we may use the earlier
transitive estimate when $`C\sqrt x\le1/5`$. Otherwise
$`\sqrt x<5z`$, whence $`q<68z`$ and (2) suffices.

## Splitting pairs of rows

Assume $`0<x,\ q\le7/100`$. For $`x=0`$ we have $`W=1`$.
On the rung law $`\pi=W\,d\mu d\nu`$ let $`T`$ be the transfer
with kernel $`W(u,y)W(w,v)`$ at rungs $`(u,v),(w,y)`$. Write
$`T=P_1+Z,\ Z=S+B`$, where $`P_1`$ projects onto the constants
and $`S,B`$ have kernels $`U(u,y)+U(w,v)`$, $`U(u,y)U(w,v)`$,
respectively. Transitivity makes the row sum of $`T`$ constant,
equal to $`1+x`$ by integration. Hence

```math
t(H,W)=\operatorname{tr}T^5=(1+x)^5-x^5+
               \operatorname{tr}Z^5\ge1+5x+\operatorname{tr}Z^5 .
 \tag{3}
```

Let $`J`$ swap the two coordinates on the product row space
$`L^2(\mu^2)`$, and let $`\nu_u=W_u\,d\nu`$. Define the operator
from $`L^2(\pi)`$ to $`L^2(\mu^2)`$

```math
(Af)(u,w)=\int f(u,v)U_w(v)\,d\nu_u(v).
```

Then $`B=A^*JA`$, and $`P=A^*A`$ acts at each fixed $`u`$ by
the kernel $`L(v,y)`$ on $`L^2(\nu_u)`$. Write $`P=R+P_h`$,
keeping $`|L|\le1`$ in $`R`$ and the rest in $`P_h`$.
By transitivity the absolute row integrals in $`P,P_h`$ at
rungs with positive weight are constant. Averaging with $`\pi`$
gives by symmetry of the kernels

```math
\|P\|_{\rm op}\le \mathbb E(1+L)|L|\le\sqrt{x(1+x)}=:\beta,
 \qquad
 \|P_h\|_{\rm op}\le \mathbb E(1+L)|L|1_{\{|L|>1\}}\le2x.
 \tag{4}
```

Here $`L\ge-1`$.

Let $`A_0,A_1`$ be $`A`$ restricted in its output to $`K\le2`$,
$`K>2`$, respectively, by multiplication by the indicated masks.
As they are invariant under $`J`$,

```math
B=B_0+D,\quad B_0=A_0^*JA_0,\quad D=A_1^*JA_1,\qquad
 -P\le B_0\le P
 \tag{5}
```

in operator order. Put $`m(u,w)=\int |U_w|\,d\nu_u\le2+K(u,w)`$.
The absolute row integral of $`A_1^*A_1`$ is at most
$`\int 1_{\{K>2\}}|U_w(v)|m(u,w)\,d\mu(w)`$.
This is constant on positive rungs by transitivity, so averaging
gives the bound $`\mathbb E 1_{\{K>2\}}m^2\le4x`$.
Thus $`\|D\|_{\rm op}\le4x`$. Its kernel is that of $`B`$ times
$`1_{\{K>2\}}`$. Since $`U_w^2\le C|U_w|`$, its squared
Hilbert–Schmidt norm is at most $`4C^2x`$. Therefore

```math
\|D\|_{S_4}^4\le64 z^2 x.
 \tag{6}
```

## The fourth and fifth powers of the retained block

Put $`F=A_0A_0^*`$. It acts at fixed $`u`$ by a kernel $`F_u`$
on the second row coordinate with law $`\mu`$.
Let $`a(u,w)`$ denote the diagonal of the kernel of $`F_u^2`$
at $`w`$. It vanishes for $`K(u,w)>2`$. Otherwise

```math
0\le a(u,w)\le \langle U_w,P_u U_w\rangle_{L^2(\nu_u)}
```

by removing the mask in the inner row integration, where $`P_u`$
is the block of $`P`$. In the inner product, the $`P_h`$ part
has absolute value at most $`2x d(u,w)`$ by (4), where

```math
d(u,w)=\int U_w^2\,d\nu_u
 \le (C-1)+(C-2)K(u,w),\qquad d(u,w)\le C m(u,w).
```

The first upper bound follows from $`W_w^2\le C W_w`$.
Consequently this part has $`L^2(\mu^2)`$ norm at most
$`2z\sqrt{1+x}\le3z`$ and is at most $`8z`$ in magnitude
where $`K\le2`$.

For the $`R`$ part on $`K\le2`$, the absolute bound is
$`m(u,w)^2\le16`$. By Cauchy–Schwarz its square is at most

```math
16\int |U_w(v)U_w(y)| L(v,y)^2 1_{\{|L(v,y)|\le1\}}
                 \,d\nu_u(v)d\nu_u(y).
```

After averaging in $`u,w`$ the two extra factors under
$`d\nu(v)d\nu(y)`$ are $`1+L`$ and at most $`4+L`$,
using $`|U|\le1+W`$. This gives a bound $`160x`$ on the mean
square. We have shown

```math
\sup a\le17,\qquad \|a\|_2\le q.
 \tag{7}
```

For any two operators $`G,H_0`$ acting in blocks at fixed first
row, $`\operatorname{tr}(GJH_0J)`$ equals the integral of
$`g(u,w)h_0(w,u)`$ against $`\mu^2`$, where $`g,h_0`$ are their
block kernel diagonals. This follows directly in the orthonormal
basis of normalized atom indicators. By trace Cauchy–Schwarz,

```math
\operatorname{tr}B_0^4
 =\operatorname{tr}\big((FJFJ)^2\big)
 \le \operatorname{tr}(F^2 J F^2 J)
 =\mathbb E a(u,w)a(w,u)\le q^2.
 \tag{8}
```

Set $`G=A_0 R^2 A_0^*`$, which is positive semidefinite in blocks.
Its nonnegative block diagonal $`g`$ satisfies

```math
\mathbb E g
 =\int\operatorname{tr}G_u\,d\mu(u)
 \le\beta\int\operatorname{tr}R_u^2\,d\mu(u)
 =\beta\,\mathbb E(1+L)L^2 1_{\{|L|\le1\}}\le 2\beta x.
```

Here $`A_0^*A_0\le P\le\beta I`$ on every block.
Writing $`Y=JFJ`$ and using $`YFY\le\beta Y^2`$, we get

```math
\operatorname{tr}(R^2 B_0^4)
 =\operatorname{tr}(G Y F Y)
 \le\beta\,\mathbb E g(u,w)a(w,u)
 \le34\beta^2 x .
```

Together with (4), (5), (8), this bounds the signed fifth trace,

```math
\begin{aligned}
 |\operatorname{tr}B_0^5|
 &\le\operatorname{tr}(P B_0^4)\\
 &\le2x q^2+
 \sqrt{\operatorname{tr}(R^2 B_0^4)\operatorname{tr}B_0^4}
 \le (2q^2+6q)x .
 \end{aligned}
 \tag{9}
```

## The other terms

The row and column lifts $`J_X,J_Y`$ into $`L^2(\pi)`$ are
isometries, and $`S=J_X U J_Y^*+J_Y U^* J_X^*`$.
For positive singular values $`s_i`$ of $`U`$ the corresponding
left and right singular functions lift to unit vectors of inner
product $`s_i`$, orthogonal to the pairs from the other indices.
Their sums and differences give eigenvalues $`s_i(1+s_i)`$ and
$`-s_i(1-s_i)`$ of $`S`$, with zero on the remaining space.
In particular $`\operatorname{tr}S^5\ge0`$ and

```math
\|S\|_{S_4}^4\le2(1+6\sqrt x+x)x,\qquad
 \|S\|_{S_4}\le(6/5)x^{1/4}\le\sqrt q/3.
 \tag{10}
```

We used $`\sum_i s_i^4=x`$ and $`\sqrt x\le7/1300`$.

The kernel of $`B_0 J_X`$ at $`(u,v),w`$ is
$`1_{\{K\le2\}}K(u,w)U_w(v)`$, so
$`\|B_0J_X\|_{S_2}^2\le4Cx=4z`$ by $`d\le Cm`$.
The five words with one $`S`$ in the fifth trace of $`S+B_0`$
therefore cost at most

```math
\begin{aligned}
 5|\operatorname{tr}(S B_0^4)|
 &\le10\|B_0^2 J_X\|_{S_2}\|U\|_{S_4}\|J_Y^*B_0^2\|_{S_4}\\
 &\le20\beta^2\sqrt z\, x^{1/4}\sqrt q\le qx.
 \end{aligned}
```

For the last inequality use $`z\le q/3,\ \sqrt x\le q/13`$
and $`q\le7/100`$.
For words with two to four $`S`$'s, take one $`B_0`$ in operator
norm and the remaining four factors in $`S_4`$.
By (8), (10) their total absolute cost is at most

```math
(10+10/3+5/9)\,\beta(6/5)^2\sqrt x\,q\le21qx.
```

Finally $`\|D\|_{S_4}\le\frac12 q`$ by (6), so
$`Z`$ and $`S+B_0`$ each have $`S_4`$ norm at most
$`(3/2)\sqrt q`$. Telescoping their fifth powers and taking
$`D`$ in operator norm costs at most
$`5(4x)(3/2)^4 q^2\le102xq^2`$ in trace.
Combining with (9)–(10) in (3), the possible loss is at most
$`(28q+104q^2)x\le36qx`$, proving (2).

## Dependencies

This finite-kernel proof uses the [earlier transitive estimate](transitive.md).
