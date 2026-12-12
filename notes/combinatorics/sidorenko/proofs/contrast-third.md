# A one-third contrast exponent for the five-rung inequality

Let $`H=H_0`$. Use the graph labelling,
laws, and notation of the [localized contrast proof](localized-contrast.md).

**Theorem.** Suppose $`0\le W\le C<\infty`$ is a measurable
rectangular kernel with both degree functions one almost everywhere.
Write $`x=t(C_4,W)-1,\ z=Cx^{1/3}`$. Then

```math
z\le 1/10\quad\Longrightarrow\quad t(H,W)\ge 1+4x.
```

Moreover $`t(H,W)\ge 1+(5-O(z^{3/4}))x`$ as $`z\to0`$, with an
absolute constant. Neither rank nor transitivity is required.
The unrestricted Sidorenko inequality for $`H_0`$ remains open.

## Centering and a two-set decomposition

Work first with finite spaces and $`x=\epsilon^4>0`$. On the rung
law $`d\pi=W\,d\mu d\nu`$, use the transfer $`T=P+S+T_c`$ from
the localized contrast proof. Write

```math
Z=T-P=S+T_c,\qquad e_i=\langle 1,Z^i1\rangle_\pi .
```

Thus $`e_1=x`$. Expanding the trace with the constant projection $`P`$
gives

```math
t(H,W)=1+5x+5(e_2+x^2+e_3+xe_2+e_4)+\mathrm{tr}Z^5
 \ge1+5x+\mathrm{tr}Z^5 .
\qquad\text{(1)}
```

Indeed for two or three copies of $`Z`$ the five consecutive placements
give $`e_2`$ or $`e_3`$, and the five other placements give $`x^2`$
or $`xe_2`$, respectively. The inequality uses $`e_2\ge0`$ and
$`e_2+e_3+e_4\ge0`$ by the scalar polynomial $`s^2(1+s+s^2)`$.

Set $`U=W-1`$. Let $`a,b`$ be the respective integral-kernel diagonals
of $`(UU^*)^2,(U^*U)^2`$. Split the rungs into

```math
D=\{(u,v):a(u)b(v)>\epsilon^6\},\qquad E=D^c,\qquad d=\pi(D).
```

The dyadic argument for (4) in the localized contrast proof, now
with threshold $`L=\epsilon^6`$, gives

```math
d\le7\epsilon^2,\qquad \int_E ab\,d\pi\le18\epsilon^8 .
\qquad\text{(2)}
```

In fact the two bounds there before specifying $`L`$ are
$`2\epsilon^8/L+(2\epsilon^5/\sqrt L)\sum_{k\ge1}2^{-k/2}`$
and $`4\epsilon^8+2\epsilon^5\sqrt L\sum_{k\le2}2^{k/2}`$.

Write blocks of rung operators with subscripts $`DD,DE,ED,EE`$,
without renormalizing the restricted measures. Put

```math
r=\epsilon^{1/3},\qquad
 A=z+2r+7r^4,\qquad B=18^{1/4}z^{3/4}+2,
 \qquad s=A\epsilon^{2/3},\quad t=B\epsilon .
```

We claim

```math
\|Z_{DD}\|_{S_4},\ \|T_{DD}\|_{S_4}\le s,\qquad
 \|Z_{EE}\|_{S_4}\le t,\qquad
 \|Z_{DE}\|_{S_4}\le\sqrt{st}.
\qquad\text{(3)}
```

For this, let $`K`$ be the kernel of $`T_c`$ on the product law,
and $`M_F`$ denote multiplication by $`F`$. Thus
$`\|K\|_{S_4}=\epsilon^2`$ and $`K^4`$ has diagonal $`ab`$.
For $`I=D,E`$ put $`G_I=W1_I,\ V_I=M_{\sqrt{G_I}}|K|^{1/2}`$.
The blocks of $`T_c`$ identify up to zeros with
$`V_I(\mathrm{sgn}K)V_J^*`$, so their $`S_4`$ norms are at
most $`\|V_I\|_{S_8}\|V_J\|_{S_8}`$ by Schatten Hölder.
We have

```math
\|V_D\|_{S_8}^2\le C\epsilon^2,\qquad
 \|V_E\|_{S_8}^8\le C^3\int_E ab\,d\pi .
```

The first follows directly from the multiplier norm. For the second,
sum the following inequality over an orthonormal eigenbasis of
$`V_E V_E^*`$, with $`M=M_{\sqrt{G_E}}`$:

```math
\langle h,V_E V_E^*h\rangle^4
 =\langle Mh,|K|Mh\rangle^4
 \le C^3\langle Mh,K^4Mh\rangle .
```

This is Jensen in the spectral measure at $`Mh`$, of mass at most
$`C`$. Since each block of $`S`$ has $`S_4`$ norm at most
$`2\epsilon`$ and $`\|P_{DD}\|_{S_4}=d`$, (2) proves the diagonal
block bounds. For the other block use
$`\sqrt{uv}+2\epsilon\le\sqrt{(u+2\epsilon)(v+2\epsilon)}`$
with $`u=\|V_D\|_{S_8}^2,v=\|V_E\|_{S_8}^2`$. This proves (3).

## The fifth trace

Decompose the trace of $`Z^5`$ into the 32 cyclically read words
of length five in $`D,E`$, with each letter specifying one rung.
Each trace of five factors is bounded in absolute value by the
product of their $`S_4`$ norms by Schatten Hölder and monotonicity
of Schatten norms. Thus a word with $`k\ge2`$ letters $`E`$ costs
at most $`s^{5-k}t^k`$ by (3).

For the all-$`D`$ word telescope against $`T_{DD}^5`$. Its trace
is nonnegative by entrywise nonnegativity, and the error is at
most $`5ds^4`$. For a word with exactly one $`E`$, cyclically
write its trace as

```math
\mathrm{tr} Z_{DD}^3 Z_{DE} Z_{ED}.
```

Replacing the first three factors by $`T_{DD}`$ costs at most
$`3ds^3t`$ by (3). Now

```math
Z_{DE}Z_{ED}
 =T_{DE}T_{ED}-T_{DE}P_{ED}-P_{DE}T_{ED}+P_{DE}P_{ED}.
```

The first and last terms have nonnegative trace against $`T_{DD}^3`$.
Each negative term costs at most

```math
\langle 1_D,T_{DD}^3 T_{DE}1_E\rangle_\pi
 \le \sqrt d\,s^3(\sqrt d+\sqrt C\,\epsilon^3).
```

Indeed $`T_{DE}1_E\le 1_D T1`$ pointwise, and
$`T1-1=UU^*U`$ evaluated at the rung. Its product-law $`L^2`$ norm
is at most $`\epsilon^3`$ by the singular expansion, and the rung
law incurs at most a factor $`\sqrt C`$.

Assume $`z\le1/10`$. Since $`C\ge1`$, we have $`r^4\le z`$,
so $`\sqrt C\,\epsilon^3\le\epsilon`$. Thus
$`\sqrt d(\sqrt d+\sqrt C\,\epsilon^3)\le10\epsilon^2`$.
Counting all five rotations of the one-$`E`$ word yields

```math
\frac{-\mathrm{tr}Z^5}{x}\le
 \sum_{k=2}^5\binom5k A^{5-k}B^k r^{k-2}
 +35A^4r^2+105A^3Br^3+100A^3 .
\qquad\text{(4)}
```

As $`r\le z^{1/4}`$, $`A=O(z^{1/4})`$ and $`B=O(1)`$, the
right side is $`O(z^{3/4})`$. This gives the asymptotic bound by (1).

For the stated constant, if $`C\epsilon^{5/4}\le1/4`$, apply (1)
of the localized contrast proof directly. Otherwise
$`\epsilon^{1/12}<4z\le2/5`$, giving
$`r<(2/5)^4<1/32`$. Hence $`A\le1/6,\ B\le5/2`$.
The right side of (4) at $`A=1/6,B=5/2,r=1/32`$ is
$`78376115/84934656<1`$, which suffices by (1).

If $`x=0`$ then $`W=1`$ almost everywhere. Finite product partition
approximation extends the bounds to measurable kernels just as in the
localized contrast proof. The conditional expectations preserve both
degrees and the cap, compress the centered operator in $`S_4`$, and
give convergence of both densities by bounded telescoping in $`L^1`$.

## Dependencies

This argument uses the [localized contrast proof](localized-contrast.md).
