# A subcubic range from two applications of local normalization

This addendum uses R, the quantitative proof with
$`M^{4/7}\epsilon^{1/15}`$ loss (rootM2.md, ),
including its notation and dependencies C, B and Q.
It also uses the four-cycle entropy inequality E and the local
normalization proof S (four-cycle-entropy.md and subcubic-moment-local.md
at ).
We retain the graph $`H`$, probability laws and degree-one hypotheses
of S for $`H_0`$.

**Theorem.** Fix $`0<\delta<1/14`$, $`M_0<\infty`$, and put
$`\kappa=(1-14\delta)/(12+\delta)`$.
Uniformly for nonnegative measurable rectangular kernels $`W`$
of both degrees one with $`\mathbb E W^{3-\delta}\le M_0`$,
as $`x=t(C_4,W)-1\downarrow0`$,

```math
t(H,W)\ge1+5x-O_{M_0,\delta}
 \left(x^{1+\kappa/4}(1+|\log x|)\right).
```

The integral on the left may be infinite. In particular $`t(H,W)\ge1+4x`$
for sufficiently small $`x`$ depending only on $`M_0,\delta`$.
The unrestricted Sidorenko inequality for $`H_0`$ remains open.

## A sufficient tail bound

We begin with finite spaces. Let $`M\ge1`$, let $`0<\epsilon\le2^{-20}`$
be an upper scale for the centered $`S_4`$ norm, and set

```math
L_0=1+|\log\epsilon|,\quad
 \sigma=M^{5/8}\epsilon^{1/4},\quad
 \rho=\sigma L_0^3,\quad
 q=(M\rho)^{1/3}=M^{13/24}\epsilon^{1/12}L_0.
```

Assume $`q\le1`$. Thus $`M\le\epsilon^{-2/13}`$. Constants below are
absolute, with constants in the conclusion of an implication allowed
to depend on the absolute constants in its hypotheses.

For a nonnegative kernel $`Z`$ of both degrees one assume

```math
\mathbb E Z^3\lesssim M,\qquad
 \|Z-1\|_{S_4}\lesssim\epsilon,\qquad
 s\|Z1_{\{Z>s\}}\|_{S_4}^2\lesssim\sigma\quad(s\ge\epsilon^{-1/2}).
\qquad\text{(1)}
```

Then the proof of R gives

```math
t(H,Z)\ge 1+5\|Z-1\|_{S_4}^4-O(q\epsilon^4).
\qquad\text{(2)}
```

Here are the details of the parameter change. Skip the proof of the tail
estimate (R1), because (1) gives it for every $`c\ge\epsilon^{4/7}`$
on taking $`s=c/\epsilon^2`$. In particular we need no upper bound
on $`t(H,Z)`$ for (2). In all norm upper bounds of R use $`\epsilon`$
and $`\epsilon^4`$ in place of the exact norm and its fourth power,
absorbing fixed factors. The exact fourth power is retained in the
five degree-two contributions. The following checks justify the
substitution throughout.

* The first part of (R2) uses $`\sqrt M/\epsilon`$ as truncation
  height, so the removed mean is $`O(\epsilon^2)`$. The proof of
  (R3) uses $`c\ge\rho/12\ge\epsilon^{4/7}`$ and
  $`\mathbb E K^2=\mathbb E_y\|L_y\|_2^2\lesssim\epsilon^4`$.
* Each dyadic band in (R4) satisfies its required bound directly
  by (1). The middle range has $`O(L_0)`$ bands. We have
  $`M\epsilon^{1/2}\le\sigma`$ and $`\rho\le1/M`$,
  which give the low interpolation bound
  $`M^{1/3}\epsilon^{1/6}\le\rho^{1/3}`$ in (R5) and
  $`\rho^{1/3}\le M^{-1/6}`$ for the row weight. The removed
  mean at height $`\epsilon^{-3}`$ is $`O(M\epsilon^6)`$,
  bounded by $`O(\sqrt M\epsilon^4)`$. Thus the layer-cake
  argument still gives $`\mathbb E N^3\lesssim\sqrt M\epsilon^4`$.
* The two outer errors in (R7) are
  $`O(\epsilon^{9/2}+M\epsilon^6)=O(\rho\epsilon^4)`$.
  Those in the first integral of (R8) are
  $`O(\sqrt M\epsilon^{9/2}+M\epsilon^6)=O(q\epsilon^4)`$.
  The middle contributions there sum to
  $`O(L_0(M\sigma)^{1/3}\epsilon^4)=O(q\epsilon^4)`$,
  and for the second integral $`q\ge\epsilon^{4/7}`$,
  $`\sqrt{\rho/q}\le q`$.
* In the expansion use $`\rho\le1`$, $`M\rho=q^3\le1`$
  exactly as in R. In particular the final pointwise square
  $`K^2`$, cut at $`|K|=\epsilon^{-3}`$, has truncated $`L^2`$
  norm $`O(\rho)`$ by $`\sigma^2 L_0\le\rho^2`$;
  the discarded $`L^1`$ mass $`O(\sigma^2\epsilon^6)`$ is
  $`O(q\epsilon^4)`$. This proves (2).

## Deriving the tail bound

Now let $`W`$ be nonnegative of both degrees one with
$`\mathbb E W^3\le M,\ \epsilon=\|W-1\|_{S_4}>0`$.
Keep the bounds on $`\epsilon,q`$ above. We prove

```math
t(H,W)\ge1+5\epsilon^4-O(q\epsilon^4).
\qquad\text{(3)}
```

We may assume $`t(H,W)\le1+5\epsilon^4`$. Set

```math
T=\sigma/\epsilon^2=M^{5/8}\epsilon^{-7/4},\quad
 V=W1_{\{W\le T\}},\quad \eta=\mathbb E(W-V),\quad
 \tau=M/T^2=M^{-1/4}\epsilon^{7/2}.
```

Then $`\eta\le\tau`$, $`\epsilon^4\le\tau\le\epsilon^2`$,
and $`T\eta\le M/T=M^{3/8}\epsilon^{7/4}=o(1)`$ uniformly.
By (C2) on the upper tail, $`\|V-1\|_{S_4}=O(\epsilon)`$.

Apply the fixed point construction in S to $`V`$. It needs only
$`0\le V\le T`$, degrees at most one, and small
$`\eta,\sqrt{T\eta},\|V-1\|_{\rm op}`$. We may restrict
$`\epsilon`$ to a sufficiently small absolute range for these
conditions. We obtain $`0\le f,g\le2`$ of $`L^3`$ norm one,
$`\|f-1\|_2+\|g-1\|_2=O(\sqrt\eta)`$, and $`m=1+O(\eta)`$.
On the positive supports and the laws $`f^3d\mu,g^3d\nu`$, put
$`Z=V/(mfg)`$. Then $`Z`$ has both degrees one,
$`\mathbb E_{\rm new} Z^3\lesssim M`$, and
$`t(H,V)\ge m^{15}t(H,Z)`$.

We verify (1) for $`Z`$. Under the isometries in S its centered
kernel extends by zero to

```math
m^{-1}\sqrt f\,(V-1)\sqrt g+
 m^{-1}\sqrt f\otimes\sqrt g-f^{3/2}\otimes g^{3/2}.
```

The first summand has $`S_4`$ norm $`O(\epsilon)`$ by bounded
multipliers. The last two together have $`L^2`$ norm $`O(\sqrt\eta)`$
by $`|\sqrt f-1|\le|f-1|`$ and the Lipschitz bound for the power
$`3/2`$ on $`[0,2]`$. Hence $`\|Z-1\|_{S_4}\lesssim\epsilon`$.

For $`\epsilon^{-1/2}\le s\le8T`$, (C2) for $`Z`$ gives

```math
s\|Z1_{\{Z>s\}}\|_{S_4}^2
 \lesssim s\epsilon^2+M/s\lesssim\sigma .
```

For $`s>8T`$, on the support of this tail
$`fg<T/(ms)<1/4`$ for small $`\epsilon`$.
Thus $`f<1/2`$ or $`g<1/2`$, two exceptional sets each of measure
$`O(\eta)`$ in the original laws. In those laws the transported
tail is nonnegative and bounded by

```math
O(\sqrt{T/s})\left(1_{\{f<1/2\}} V+V1_{\{g<1/2\}}\right)
```

since the transported kernel is $`m^{-1}\sqrt f\,V\sqrt g`$.
Each restricted kernel on the right has $`S_4`$ norm at most
$`\|V-1\|_{S_4}+O(\sqrt\eta)=O(\epsilon)`$.
By entrywise domination of nonnegative kernels in $`S_4`$,
the squared norm of the tail times $`s`$ is $`O(T\epsilon^2)=O(\sigma)`$.
This completes (1) for $`Z`$.

It follows from (2) and $`q\le1`$ that $`t(H,V)\ge1-O(\tau)`$.
For $`s\ge T`$ put $`G=W1_{\{W>s\}}`$.
Since $`G+V\le W`$, we have $`t(H,G)\lesssim\tau`$. Also
$`\mathbb E G\le M/s^2`$. By E,

```math
s\|G\|_{S_4}^2
 \lesssim M^{1/2+1/7}\tau^{1/14}
 =M^{5/8}\epsilon^{1/4}=\sigma .
```

This covers zero $`G`$ trivially. For $`\epsilon^{-1/2}\le s<T`$
use (C2) directly as for $`Z`$. We have now obtained (1) for $`W`$,
so (2) gives (3). The two uses of (2) are independent of (3).

The estimate (3) holds on arbitrary probability spaces for
sufficiently small positive $`\epsilon`$ with $`q\le1`$, by the
$`L^3`$ approximation in C. The compressed norm does not increase,
and $`\epsilon^{1/12}(1+|\log\epsilon|)`$ is increasing in this
small range. The case $`\epsilon=0`$ is immediate.

## Final normalization

Return to $`\mathbb E W^{3-\delta}\le M_0`$ as in the theorem,
write $`\epsilon=x^{1/4}>0`$, and set
$`\lambda=26/(12+\delta)`$. Then

```math
\lambda(1-\delta)/2=1+\kappa,\qquad
 1/12-(13/24)\lambda\delta=\kappa,\qquad
 \lambda(2-\delta)=4+4\kappa+\lambda\delta.
```

Use the truncation at $`\epsilon^{-\lambda}`$ and the local
normalization of S. Its estimates (2)–(4) give a degree-one
kernel $`W'`$ with

```math
\begin{gathered}
\epsilon'=\|W'-1\|_{S_4}=\epsilon+O_{M_0,\delta}(\epsilon^{1+\kappa}),\\
t(H,W)\ge(1-O_{M_0,\delta}(\epsilon^{4+4\kappa}))t(H,W'),\\
M'=\mathbb E_{\rm new}(W')^3\lesssim_{M_0,\delta}\epsilon^{-\lambda\delta}.
\end{gathered}
```

Thus $`(M')^{13/24}(\epsilon')^{1/12}(1+|\log\epsilon'|) =O_{M_0,\delta}(\epsilon^\kappa(1+|\log\epsilon|))`$ tends to
zero. Applying (3) to $`W'`$ gives the theorem.

## Dependencies

Dependencies: the [M-dependent cubic estimate](rootM2.md), [four-cycle entropy inequality](four-cycle-entropy.md), and [local normalization proof](subcubic-moment-local.md).
