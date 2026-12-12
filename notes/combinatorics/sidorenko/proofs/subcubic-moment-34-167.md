# A subcubic range including the $`14/5`$ moment

Use the five-rung graph $`H_0`$ and the notation
of the [one-sixth proof](subcubic-moment-sixth.md), called A.
We also use the [two-elevenths proof](subcubic-moment-two-elevenths.md),
called B, and the [two-square estimate](two-square-entropy.md)

```math
t(C_4,G)^6\le(\mathbb E G)^6(\mathbb E G^3)t(H,G)
\qquad\text{(E)}
```

for nonnegative rectangular kernels $`G`$ of finite third moment.

**Theorem.** Fix $`0<\delta<34/167`$, $`M_0<\infty`$, and put

```math
\kappa=\min\left\{\frac{4-18\delta}{42-17\delta},
                  \frac{68-334\delta}{252-51\delta}\right\}>0 .
```

Uniformly over all nonnegative measurable rectangular kernels
with both degree functions one and $`\mathbb E W^{3-\delta}\le M_0`$,
as $`x=t(C_4,W)-1\downarrow0`$,

```math
t(H,W)\ge1+5x-
 O_{M_0,\delta}\big(x^{1+\kappa/4}(1+|\log x|)^{5/3}\big).
```

In particular this gives $`t(H,W)\ge1+4x`$ at sufficiently small
$`x`$ under a fixed bound on $`\mathbb E W^{14/5}`$, taking
$`\delta=1/5`$. The third moment may be infinite. The unrestricted
Sidorenko inequality for $`H_0`$ remains open.

## A revised cubic estimate

For now assume finite spaces,
$`\mathbb E W^3\le M,\ \mathbb E W^{8/3}\le M_1`$.
Write $`x=\epsilon^4>0`$. Keep the quantities $`L_0=1+|\log\epsilon|`$
and $`\omega=M^{1/12}\epsilon^{1/6}`$ of A and use the new parameters

```math
\begin{aligned}
 T&=M^{4/7}\epsilon^{-12/7},&
 \sigma&=M^{4/7}\epsilon^{2/7}=T\epsilon^2,&
 \rho&=\sigma L_0^3,\\
 m_0&=1+L_0\omega(M\sigma)^{1/3}
      =1+L_0 M^{17/28}\epsilon^{11/42},&
 q&=(m_0^2\rho)^{1/3}.
 \end{aligned}
```

For sufficiently small $`\epsilon`$ and $`q\le1`$ we claim

```math
t(H,W)\ge1+5x-O_{M_1}(qx).
\qquad\text{(1)}
```

In particular

```math
q\asymp L_0 M^{4/21}\epsilon^{2/21}
        +L_0^{5/3}M^{25/42}\epsilon^{17/63}.
\qquad\text{(2)}
```

Since $`q`$ dominates both summands separately, $`q\le1`$ gives
$`M\le\epsilon^{-34/75}`$ and $`\sigma\le\rho\le1`$.

As in A suppose $`t(H,W)\le1+5x`$.
The preliminary bound (A1) and the cutoff argument of (A5)
still give $`t(H,G_s)\lesssim M/s^2`$ at $`s=h,T`$, where
$`G_s=W1_{\{W>s\}}`$ and $`h=M^{1/4}\epsilon^{-3/2}`$.
Indeed $`\sqrt M/\epsilon\le h\le T\le\epsilon^{-2}`$
and $`M/h=o(1)`$. This preserves
$`\|U\|_{L^{3/2}\to L^3}\lesssim\omega`$ for $`U=W-1`$
by the operator argument of (A6).
For $`s\ge T`$, (E) and $`t(H,G_s)\le t(H,G_T)`$ give

```math
s\|G_s\|_{S_4}^2\lesssim M^{1/2+1/12}(M/T^2)^{1/12}
 =M^{2/3}T^{-1/6}=\sigma .
```

For $`\epsilon^{-1/2}\le s\le T`$ the same bound follows as in A
from $`s\epsilon^2+M/s\lesssim\sigma`$ since $`M\epsilon^{1/2}\le\sigma`$.
This proves (A6) with the new parameters.

For the lower tail $`N`$, the proof of (A7a) now gives the same
bound there with this $`\sigma`$. Recall the truncated kernel
$`U_0=W1_{\{W\le\epsilon^{-3}\}}-1`$, $`B_2=|U_0|^2`$ pointwise
and $`d_2(u)=\mathbb E_y |U_0(u,y)|^2`$.
By (A7a) and the operator estimate, the map
$`w\mapsto B_2|U_0^* w|`$ has Lipschitz constant at most
$`C_{M_1} m_0`$ in $`L^{3/2}`$, since
$`\omega\epsilon^{-1/9}\le\epsilon^{4/225}`$.
Take $`C_{M_1}\ge1`$ and solve instead

```math
w=1+d_2+(2C_{M_1}m_0)^{-1} B_2|U_0^*w|
```

by contraction. As in A, $`w\ge1+d_2`$ and
$`\|w\|_{3/2}=O_{M_1}(1)`$. Therefore
$`X(y)=\mathbb E_u w(u)(1+|U_0(u,y)|)`$ satisfies

```math
\mathbb E_y X(y)U_0(u,y)^2\lesssim_{M_1}m_0 w(u).
```

The layer-cake argument of (A7) incurs $`m_0`$ only in the weighted
cubic term. This gives

```math
\mathbb E N^3\lesssim_{M_1}m_0 x .
\qquad\text{(3)}
```

We spell out how the remaining estimates in A change.

* The first three estimates of (A8) and the weak tail (A9)
  use only the new (A6), (A2), and
  $`\epsilon^{2/7}\le\rho\le1`$,
  $`\sigma L_0^3=\rho`$,
  $`\epsilon^{9/2}+M\epsilon^6\lesssim x\rho`$.
* For the weighted estimates in (A8), return to the middle-band
  calculation of [R](rootM2.md), equation (8), with the present
  $`m_0`$. By (3), choosing
  $`\lambda=s\epsilon^2(m_0/\sigma)^{1/3}`$
  costs $`O_{M_1}((m_0^2\sigma)^{1/3}x)`$ per band.
  Summing costs $`O_{M_1}(qx)`$.
  The two outer bounds cost $`O(\sqrt M\,\epsilon^{9/2}+M\epsilon^6)   =O(qx)`$ by $`M\le\epsilon^{-34/75}`$ and $`q\ge\epsilon^{2/21}`$.
  For the other integral use $`\sqrt{\rho/q}\le q`$.
  The consecutive triple computation of R then costs
  $`O_{M_1}((m_0^2\rho)^{1/3}x)=O_{M_1}(qx)`$, using
  $`m_0\ge1,\ \rho\le1`$ and (3).
* Equation (A10) is unchanged using (A9).
  For the nonconsecutive triples the term with two centered cubic
  tensors $`B`$ has cost
  $`O_{M_1}(x m_0^{1/3}\rho^{2/3}+\sigma^2\epsilon^6)   =O_{M_1}(qx)`$ by (3) and (A10).
  The terms without $`B`$ cost
  $`O(M^{3/4}\epsilon^{9/2})=O(qx)`$ since
  $`1/2-(3/4)(34/75)>2/21`$.
  Those with one $`B`$ and at least one $`L=U^*U`$
  cost $`O(M^{1/4}\epsilon^{9/2}\sqrt\rho)=O(qx)`$.
  In the remaining signed contraction $`I`$ of A,
  use (3) for both $`\|N\|_2`$ and $`\|n\|_3`$.
  This yields

```math
|I|\lesssim_{M_1}(m_0x)^{1/3}
   \left((m_0x)^{2/3}\epsilon^{8/3}\rho^{2/3}
                  +\sigma^2\epsilon^6\right)^{1/2}
   \lesssim_{M_1} qx.
```

  The last step uses $`m_0^{2/3}\rho^{1/3}=q`$
  and $`\sigma\le\rho\le1`$.

This proves (1). The finite product partition argument of A
applies unchanged since $`q`$ is increasing in sufficiently small
$`\epsilon>0`$ for fixed $`M`$, by its definition.

## Subcubic reduction

Return to $`\mathbb E W^{3-\delta}\le M_0`$. Use the
exceptional-set argument of B with

```math
\lambda=(4+\kappa)/(2-\delta),\qquad T=\epsilon^{-\lambda}.
```

By the choice of $`\kappa`$,

```math
\lambda(2-\delta)=4+\kappa,\qquad
 \min\left\{\tfrac2{21}-\tfrac4{21}\lambda\delta,\,
             \tfrac{17}{63}-\tfrac{25}{42}\lambda\delta\right\}
 \ge\kappa .
\qquad\text{(4)}
```

Indeed the last two inequalities are respectively equivalent
to the two upper bounds defining $`\kappa`$. In particular
$`\kappa\le2/21,\ \lambda\delta\le34/75,\ \lambda<5/2`$.

For clarity we check the substitutions into B.
For $`V=W1_{\{W\le T\}}`$, the deleted mean is
$`O(\epsilon^{4+\kappa})`$.
For $`0\le F\le V`$ of mean $`1-\xi`$ with
$`\xi=O(\epsilon^{4-\kappa})`$, the condition $`T\xi=o(1)`$
holds. As in (B2)–(B3), normalization gives centered $`S_4`$
norm $`O(\epsilon)`$, third moment $`O(T^\delta)`$, and bounded
$`8/3`$ moment since $`8/3<3-\delta`$.
By (2), (4), its new $`q`$ is
$`O_{M_0,\delta}(\epsilon^\kappa L_0^{5/3})=o(1)`$.
Thus (1) supplies the lower bound $`t(H,F)\ge1-O_{M_0,\delta}(\xi)`$
as in (B2).

Suppose $`t(H,W)\le1+5x`$. Applying (E) instead of the earlier
four-cycle inequality in (B4) gives

```math
\|W-V\|_{S_4}^4\lesssim_{M_0,\delta}
 \epsilon^{4+\kappa+(4-\lambda\delta)/6}.
```

Indeed on each band above $`T`$ of height $`s`$, the upper bounds on
mean, third moment and $`H`$ density are respectively
$`O(s^{-2+\delta}),O(s^\delta),O(x)`$, so the fourth powers are
$`O(s^{-2+7\delta/6}\epsilon^{4/6})`$.
On the exceptional rows or columns of B the restriction $`G`$
of $`V`$ has mean and $`H`$ density $`O(\epsilon^{4-\kappa})`$,
and third moment $`O(T^\delta)`$. Thus

```math
\|G\|_{S_4}^4\lesssim_{M_0,\delta}
 \epsilon^{(7(4-\kappa)-\lambda\delta)/6}.
```

Both fourth powers are $`O_{M_0,\delta}(\epsilon^{4+4\kappa})`$
since $`4-\lambda\delta\ge31\kappa`$ by the bounds following (4).
The multiplier comparison in B therefore gives the normalized
$`V'`$ centered norm $`\epsilon+O_{M_0,\delta}(\epsilon^{1+\kappa})`$.
Apply (1) to $`V'`$ with this sharper norm comparison and the
bound on its new $`q`$ above. The normalization factor changes the
lower bound by $`O_{M_0,\delta}(\epsilon^{4+\kappa})`$, proving the
theorem. When $`x=0`$, $`W=1`$ almost everywhere.

## Dependencies

Dependencies: the [one-sixth estimate](subcubic-moment-sixth.md), [two-elevenths normalization addendum](subcubic-moment-two-elevenths.md), [M-dependent quantitative estimates](rootM2.md), and [two-square entropy inequality](two-square-entropy.md).
