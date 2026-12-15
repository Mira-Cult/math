# A moment bound above $`41/15`$ by deleting rectangles

Use the graph $`H_0`$ and the notation of the
[one-quarter iteration](subcubic-moment-quarter.md), called Q.
Keep its references A, B, C, R, S. We use two inequalities of
[the square extension](square-extension.md), in the forms

```math
\|G\|_{S_4}^4\le(\mathbb E G^{16/13})^{26/23}t(H,G)^{4/23},
 \qquad
 \|G^{10/11}\|_{33/23\to33/10}^{33/2}\le t(H,G).
\qquad\text{(E)}
```

The powers of kernels are pointwise.

**Theorem.** Fix $`0<\delta<4/15,\ M_1<\infty`$, and put

```math
\kappa=\frac{8-30\delta}{81-45\delta}>0.
```

Uniformly over nonnegative measurable rectangular kernels with
both degrees one and $`\mathbb E W^{3-\delta}\le M_1`$, as
$`x=t(C_4,W)-1\downarrow0`$,

```math
t(H,W)\ge1+5x-O_{M_1,\delta}\big(
 x^{1+\kappa/4}(1+|\log x|)^3\big).
```

In particular $`t(H,W)\ge1+4x`$ at sufficiently small $`x`$
depending only on $`M_1,\delta`$. The third moment may be infinite.
The unrestricted Sidorenko inequality for $`H_0`$ remains open.

## The iteration and the tail

First work on finite spaces and set

```math
x=\epsilon^4>0,\quad L_0=1+|\log\epsilon|,\quad
 a=3\kappa,\quad\lambda=(4+\kappa)/(2-\delta),\quad
 \alpha=\lambda\delta.
```

Then

```math
a\le8/27,\qquad a=(2-a)(4-15\delta)/23,\qquad
 a\le(8-13\alpha)/23 .
```

For the last bound, $`\kappa\le(16-60\delta)/(138-56\delta)`$
by direct comparison. In particular $`\alpha<8/13`$.

For now add $`\mathbb E W^3\le M=C_0\epsilon^{-\alpha}`$,
where $`C_0\ge1`$ is fixed. For $`0\le b\le8/13`$
let $`\mathcal P(b)`$ mean
$`t(H,W)\ge1-O(\epsilon^{-b}x)`$
under these hypotheses for every fixed $`M_1,C_0`$.
Constants may depend on $`M_1,C_0,\delta,b`$.
Estimate (A1) gives $`\mathcal P(8/13)`$. We prove that
$`\mathcal P(b)`$ implies

```math
\begin{gathered}
 t(H,W)\ge1+5x-O(qx),\\
 \sigma=\epsilon^{a-2b/23},\qquad
 \rho=\sigma L_0^3,\qquad m_0=\epsilon^{-b}L_0^3,\qquad
 q=(m_0^2\rho)^{1/3}=\epsilon^{\kappa-16b/23}L_0^3.
 \end{gathered}
\qquad\text{(1)}
```

As in Q, assume $`t(H,W)\le1+5x`$ for this implication.

Let $`h=\epsilon^{-7/5}`$ and $`D=\epsilon^{-30/13}`$.
For $`G_s=W1_{\{W>s\}}`$ the proof of (Q3) gives

```math
t(H,G_s)\lesssim \mathbb E G_s+\epsilon^{-b}x\quad(s\ge h).
\qquad\text{(2)}
```

Indeed $`\mathbb E G_s\lesssim s^{-26/15}`$ suffices for the
fixed point and centered norm comparison in that proof.
We now have

```math
s\|G_s\|_{S_4}^2\lesssim \sigma\quad(s\ge\epsilon^{-1/2}).
\qquad\text{(3)}
```

Up to $`T=\epsilon^{-2+a}\ge h`$ apply (C2) as in Q, since
$`(1-\delta)/2\ge a`$. Above $`T`$, use the dyadic bands
$`J_s=W1_{\{s<W\le2s\}}`$ and $`M_s=\min(M,s^\delta)`$.
Then $`\mathbb E J_s^{16/13}\lesssim M_s s^{-23/13}`$
and $`\mathbb E G_s\lesssim M_s/s^2`$.
By (E) and (2),

```math
s\|J_s\|_{S_4}^2
 \lesssim M_s^{15/23}s^{-4/23}
 +M^{13/23}\epsilon^{(8-2b)/23}
 \lesssim T^{-(4-15\delta)/23}
 +\epsilon^{(8-13\alpha-2b)/23}\lesssim\sigma .
```

Sum the $`S_4`$ norms geometrically to obtain (3).

## Deleting concentrated rectangles

Write $`J=W1_{\{h<W\le D\}}`$.
We first record that for every $`0\le F\le J`$,

```math
t(H,F)\le C_1(\mathbb E F+\epsilon^{-b}x)
\qquad\text{(4)}
```

with a uniform constant $`C_1\ge1`$.
Repeat the proof of (2) with retained kernel $`W-G_D-F`$,
which has degrees at most one and cap $`D`$.
Its deleted mean is
$`\eta=\mathbb E F+\mathbb E G_D\le\mathbb E G_h`$.
In particular $`\mathbb E G_D\lesssim D^{-26/15}=x`$ and

```math
\eta\lesssim h^{-26/15}=\epsilon^{182/75},\qquad
 D\eta=o(1),\qquad \sqrt\eta=o(\epsilon).
```

Thus the fixed point of S and $`\mathcal P(b)`$ apply exactly
as in (Q3), and yield (4) by nonnegativity.

If $`0\le F\le J`$ is supported in a rectangle of positive
product measure $`v`$, write $`\beta=\mathbb E F`$.
By Hölder and the moment assumption,

```math
\beta\le(\mathbb E F^{10/11})^{286/301}
              (\mathbb E F^{41/15})^{15/301}.
```

Testing (E) with the two rectangle indicators gives

```math
t(H,F)\ge
    \big((\mathbb E F^{10/11})v^{-23/33}\big)^{33/2}
 \ \gtrsim\ \beta\big(\beta/v^{26/37}\big)^{851/52}.
\qquad\text{(5)}
```

Starting with $`J`$, whenever a rectangle has retained mass
$`\beta>K v^{26/37}`$, delete the retained kernel on this rectangle.
Choose $`K`$ so large that (5) on each deleted piece bounds
its $`H`$ density below by $`2C_1\beta`$.
The process terminates on finite spaces since each step removes
a positive entry. Let $`F_*`$ be the sum of all deleted pieces.
By expanding products of nonnegative functions,
$`t(H,F_*)\ge2C_1\mathbb E F_*`$.
But (4) also applies to $`F_*`$, so

```math
\mathbb E F_*\le\epsilon^{-b}x,\qquad
 \int_{I\times J'} (J-F_*)\,d\mu d\nu
 \le K(\mu(I)\nu(J'))^{26/37}
\qquad\text{(6)}
```

for every rectangle.

Set $`p=37/26,\ p'=37/11,\ V_0=W-G_D-F_*,\ U_0=V_0-1`$.
From (6) we get

```math
\|U_0\|_{p\to p'}\lesssim L_0^2.
\qquad\text{(7)}
```

Indeed $`W1_{\{W\le h\}}-1`$ has kernel cap $`h`$ in magnitude
and operator norm $`O(\epsilon)`$ by (C2). Interpolation gives
$`O(h^{15/37}\epsilon^{22/37})=O(1)`$.
Test $`J-F_*`$ on nonnegative $`L^p`$ unit functions on each side.
The parts where either function exceeds $`\epsilon^{-6}`$
cost at most $`2D\epsilon^{6(p-1)}=O(1)`$ by their $`L^1`$ norms.
Divide each remainder into values at most one and the
$`O(L_0)`$ dyadic ranges above one. In each range its cap times
the $`1/p`$ power of the measure of its support is at most two.
Equation (6) bounds each pair of ranges by $`4K`$.
This proves (7).

## Lower tail of the triple kernel

Let $`B_2=|U_0|^2`$ pointwise. We have

```math
\|B_2\|_{p'\to p}\lesssim L_0\epsilon^{-22b/851}.
\qquad\text{(8)}
```

Indeed $`B_2\le1+(W1_{\{W\le D\}})^2`$.
For each dyadic band $`J_s`$ from $`s=1`$ up to $`D`$,

```math
\|J_s^2\|_{2\to2}\lesssim s^{1/2}\epsilon^{-b/23},
 \qquad \|J_s^2\|_{\infty\to1}\lesssim s^{-11/15}.
```

The first inequality follows from (3) by positivity. Below
$`\epsilon^{-1/2}`$ use (C2) and $`s\epsilon^2+s^{-11/15}\lesssim1`$.
The second follows from the bounded $`41/15`$ moment.
Interpolating with weights $`22/37,\ 15/37`$ cancels the
band-height powers, and summing proves (8).

Follow the proof of (Q5) on $`L^p`$ using (7)–(8).
The product of these operator bounds is $`O(m_0)`$.
The same fixed point
$`w=1+d_2+(C m_0)^{-1} B_2 |U_0^*w|`$
therefore exists by contraction for a sufficiently large constant,
with $`\mathbb E w=O(1)`$ since $`p<3/2`$.
Here $`d_2(u)=\mathbb E_y U_0(u,y)^2`$ has bounded $`L^{3/2}`$
norm as in A. Also $`\|U_0\|_{S_4}=O(\epsilon)`$ by (C2)
and $`\mathbb E(W-V_0)=O(\epsilon^{-b}x)`$ by (6).
In particular the three column deficits in the level integral
argument of Q are at most one with means $`O(m_0x)`$.
That proof gives

```math
\mathbb E N^3\lesssim m_0x .
\qquad\text{(9)}
```

## Error estimates and conclusion

Apply the error estimates of Q using (3) and (9).
We detail the changes in parameters.

* We still have $`1\le m_0,\ \sigma\le\rho\le q\le m_0`$,
  $`\rho\ge\epsilon^{8/27}`$, and $`m_0=o(\epsilon^{-1})`$.
  Thus the thresholds for (A8)–(A10) in Q remain within (3)
  and below the $`\epsilon^{-3}`$ cutoff where required.
  Also $`\epsilon^{9/2}+M\epsilon^6=O(x\rho)`$.
* For the weighted integrals, the outer bounds
  $`\sqrt M\,\epsilon^{9/2}+M\epsilon^6=O(qx)`$
  use $`\alpha<8/13,\ q\ge\epsilon^{8/81}`$.
  The band costs, $`\sqrt{\rho/q}\le q`$, and the consecutive
  triple calculation in Q use just (3), (9), the ordering above,
  $`\rho=\sigma L_0^3`$ and $`q=(m_0^2\rho)^{1/3}`$.
* For the nonconsecutive triples, terms without the centered cubic
  tensor cost $`O(M^{3/4}\epsilon^{9/2})=O(qx)`$, since
  $`1/2-3\alpha/4\ge(8-13\alpha)/69\ge\kappa`$.
  With one such tensor and at least one $`U^*U`$, the cost is
  $`O(M^{1/4}\epsilon^{9/2}\sqrt\rho)=O(qx)`$.
  Indeed $`\rho\le\epsilon^{-2b/23}L_0^3`$ and
  $`1/2-(8/13)(1/4+1/23)>8/81`$.
  The two-tensor and remaining signed estimates in Q use
  $`\rho\le m_0`$, $`\epsilon^{1/3}m_0^{1/3}=o(1)`$,
  and $`\sigma^2\epsilon^6=O(qx)`$, all valid here.

This proves (1), so $`\mathcal P(b)`$ implies
$`\mathcal P(16b/23)`$ since $`\epsilon^\kappa L_0^3=O(1)`$.
After finitely many iterations $`16b/23<\kappa`$,
whence (1) gives $`\mathcal P(0)`$. Apply (1) once more
to obtain (Q7) with the present parameters. The passage to
measurable kernels under the additional third-moment bound is
unchanged.

Finally apply the last section of Q, retaining its two-square
inequality in the estimates on deleted sets.
We still have $`\lambda(2-\delta)=4+\kappa`$, $`\lambda<5/2`$,
$`\alpha=\lambda\delta`$ and $`4-\alpha\ge31\kappa`$
by $`\alpha<8/13,\ \kappa\le8/81`$. Thus both deleted
$`S_4`$ norms there are $`O(\epsilon^{1+\kappa})`$, and the
normalization argument proves the theorem under the sole
$`3-\delta`$ moment bound. At $`x=0`$, $`W=1`$ almost everywhere.

## Dependencies

Dependencies: the [one-quarter iteration](subcubic-moment-quarter.md) and [square extension](square-extension.md).
