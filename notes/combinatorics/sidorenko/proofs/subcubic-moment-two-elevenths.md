# Controlling the exceptional rows and columns in local normalization

Use $`H_0`$ and the notation of the
[local normalization proof](subcubic-moment-local.md), called S.
We use (3) of the [one-sixth estimate](subcubic-moment-sixth.md), called A,
and the [four-cycle entropy inequality](four-cycle-entropy.md).

**Theorem.** Fix $`0<\delta<2/11,\ M_0<\infty`$, and put

```math
\kappa=\frac{4-22\delta}{48-19\delta}>0.
```

For nonnegative measurable rectangular kernels $`W`$ with both degree
functions one and $`\mathbb E W^{3-\delta}\le M_0`$, uniformly as
$`x=t(C_4,W)-1\downarrow0`$,

```math
t(H,W)\ge1+5x-O_{M_0,\delta}
 \big(x^{1+\kappa/4}(1+|\log x|)\big).
```

In particular $`t(H,W)\ge1+4x`$ when $`x`$ is sufficiently small
depending only on $`M_0,\delta`$. The third moment may be infinite,
and rank and contrast are unrestricted. The unrestricted Sidorenko
inequality for $`H_0`$ remains open.

All constants below may depend on $`M_0,\delta`$.
Assume $`x=\epsilon^4>0`$ is sufficiently small and
$`t(H,W)\le1+5x`$. Set

```math
\lambda=\frac{98}{48-19\delta},\qquad T=\epsilon^{-\lambda},
 \qquad V=W1_{\{W\le T\}},\qquad \eta=\mathbb E(W-V).
```

Then

```math
\lambda(2-\delta)=4+\kappa,\qquad
 1/12-(5/24)\lambda\delta=\kappa,\qquad
 \eta\le M_0 T^{-(2-\delta)}=O(\epsilon^{4+\kappa}).
\qquad\text{(1)}
```

We will use $`\kappa\le1/12,\ \lambda\delta\le2/5,\ \lambda\le11/5`$.

## A uniform lower bound after extra deletions

Take a kernel $`0\le F\le V`$ of mean $`1-\xi`$, with
$`\xi=O(\epsilon^{4-\kappa})`$. We claim that

```math
t(H,F)\ge1-O(\xi).
\qquad\text{(2)}
```

The bound (C2) from the [cubic proof](cubic-moment-local.md) applied
to $`W-F`$ shows $`\|F-1\|_{S_4}=O(\epsilon)`$. That bound applies
also on these spaces by finite product partition approximation of
$`W,W-F`$ together in $`L^2`$, preserving domination, degrees and
means, and passing the $`S_4`$ norms to the limit.
The degrees of $`F`$ are at most one, $`T\xi=o(1)`$, and
$`\|F-1\|_{\rm op}=o(1)`$. The fixed point in S therefore gives
normalized $`F'=F/(mfg)`$ on the positive supports under the laws
$`f^3d\mu,g^3d\nu`$, with $`0\le f,g\le2`$,
$`m=1+O(\xi)`$, and
$`\|f-1\|_2+\|g-1\|_2=O(\sqrt\xi)`$.
Its third moment is $`O(T^\delta)`$, and its $`8/3`$ moment
is bounded uniformly because $`8/3<3-\delta`$ and the remaining
factors $`f^{1/3}g^{1/3}`$ are bounded.

Under the $`L^2`$ isometries in S, its centered kernel becomes

```math
m^{-1}\sqrt f\,(F-1)\sqrt g+
 m^{-1}\sqrt f\otimes\sqrt g-f^{3/2}\otimes g^{3/2},
\qquad\text{(3)}
```

extended by zero. The first term is $`O(\epsilon)`$ in $`S_4`$
by bounded multiplication, and the remaining difference is
$`O(\sqrt\xi)`$ in $`L^2`$ as in A. Thus
$`\epsilon'=\|F'-1\|_{S_4}=O(\epsilon)`$. By (1) the parameter
in (A4) satisfies

```math
q'=O\left(T^{5\delta/24}\epsilon^{1/12}
             (1+|\log\epsilon|)\right)
 =O\left(\epsilon^\kappa(1+|\log\epsilon|)\right)=o(1),
```

using monotonicity in small positive $`\epsilon'`$.
Consequently (A3) gives $`t(H,F')\ge1`$, also immediate when
$`\epsilon'=0`$. As $`t(H,F)\ge m^{15}t(H,F')`$, this proves (2).

## Recovering the four-cycle excess

First apply (2) to $`V`$. Then $`t(H,W-V)=O(x)`$ by
nonnegativity and our hypothesis on $`t(H,W)`$.
For every band $`J_s=W1_{\{s<W\le2s\}}`$, $`s=2^j T,\ j\ge0`$,
we have $`\mathbb E J_s=O(s^{-2+\delta})`$,
$`\mathbb E J_s^3=O(s^\delta)`$ and $`t(H,J_s)=O(x)`$.
Thus the four-cycle entropy inequality gives

```math
\|J_s\|_{S_4}^4\lesssim s^{-2+9\delta/7} \epsilon^{4/7}.
```

Summing fourth roots as a geometric series, with convergence also
in $`L^2`$ since $`3-\delta>2`$, gives

```math
\|W-V\|_{S_4}^4\lesssim
 \epsilon^{4+\kappa+(4-2\lambda\delta)/7}
 \lesssim\epsilon^{4+4\kappa}.
\qquad\text{(4)}
```

Here $`4-2\lambda\delta\ge21\kappa`$ by the bounds following (1).

For the normalization of $`V`$ itself, each exceptional set
$`I=\{|f-1|>\epsilon^\kappa\}`$ on the rows or
$`\{|g-1|>\epsilon^\kappa\}`$ on the columns has measure
$`O(\eta\epsilon^{-2\kappa})=O(\epsilon^{4-\kappa})`$.
Write $`G`$ for the restriction of $`V`$ to the corresponding rows
or columns. Its mean is at most this measure, so (2) for $`V-G`$
gives $`t(H,G)=O(\epsilon^{4-\kappa})`$.
Since $`\mathbb E G^3=O(T^\delta)`$, the same entropy inequality
yields

```math
\|G\|_{S_4}^4\lesssim
 \epsilon^{(8(4-\kappa)-2\lambda\delta)/7}
 \lesssim \epsilon^{4+4\kappa},
```

using $`4-2\lambda\delta\ge36\kappa`$.

Now replace each square-root multiplier by one in the first
term of (3) for $`F=V`$. On good rows or columns the error is
$`O(\epsilon^\kappa\|V-1\|_{S_4})`$. On exceptional rows or columns
it is at most a constant times
$`\|G\|_{S_4}+O(\epsilon^{2-\kappa/2})`$, by the measure bound
and bounded multipliers. Together with (4), $`m=1+O(\eta)`$, and
the $`O(\sqrt\eta)`$ bound for the remaining difference in (3),
this proves $`\|V'-1\|_{S_4}=\epsilon+O(\epsilon^{1+\kappa})`$.
Applying (A3) to $`V'`$ with this sharper comparison, and
$`t(H,W)\ge t(H,V)\ge m^{15}t(H,V')`$, proves the theorem
by (1). The case $`x=0`$ has $`W=1`$ almost everywhere.

## Dependencies

Dependencies: the [one-sixth moment estimate](subcubic-moment-sixth.md), [local normalization](subcubic-moment-local.md), [cubic proof](cubic-moment-local.md), and [four-cycle entropy inequality](four-cycle-entropy.md).
