# A larger subcubic range for the five-rung inequality

Use the graph $`H`$, spaces and notation of the
[subcubic-moment proof](subcubic-moment-local.md) for $`H_0`$.

**Theorem.** Fix $`0<\delta<1/31`$ and $`M<\infty`$, and set

```math
p=3-\delta,\qquad \kappa=\frac{1-31\delta}{15(1+\delta)}>0.
```

Uniformly over nonnegative measurable rectangular kernels $`W`$
with both degree functions one and $`\mathbb E W^p\le M`$,
as $`x=t(C_4,W)-1\downarrow0`$,

```math
t(H,W)\ge1+5x-O_{M,\delta}(x^{1+\kappa/4}).
```

Thus $`t(H,W)\ge1+4x`$ at sufficiently small $`x`$ depending only
on $`M,\delta`$. The third moment may be infinite. The unrestricted
Sidorenko inequality for $`H_0`$ remains open.

**Proof.** Use the quantitative cubic estimate with exponent $`1/15`$.
In the subcubic-moment proof take

```math
\epsilon=x^{1/4},\qquad \lambda=\frac{32}{15(1+\delta)},\qquad
 T=\epsilon^{-\lambda}.
```

Then $`\lambda\delta+\kappa=1/15`$,
$`\lambda(1-\delta)/2=1+\kappa`$, and
$`\lambda(2-\delta)=4+4\kappa+\lambda\delta`$.
Thus with $`V=W1_{\{W\le T\}}`$ and $`\eta=\mathbb E(W-V)`$,
the bounds (2) there hold with the present $`\kappa`$. The local
fixed point, changes of laws and comparison in (3)–(4) there apply
unchanged, giving a normalized $`W'`$ with

```math
\epsilon'=(t(C_4,W')-1)^{1/4}
          =\epsilon+O_{M,\delta}(\epsilon^{1+\kappa}),
 \qquad
 t(H,W)\ge (1-O_{M,\delta}(\epsilon^{4+4\kappa}))\,t(H,W').
```

Also

```math
(\epsilon')^{1/15}\mathbb E_{\rm new}(W')^3
 \lesssim_{M,\delta}\epsilon^{1/15}T^\delta=\epsilon^\kappa .
```

Consequently the quantitative estimate applies for small positive
$`\epsilon`$, with both $`(\epsilon')^{1/15}\le1/2`$ and the last
moment product at most one. Its conclusion
$`t(H,W')\ge1+5(\epsilon')^4-O_{M,\delta}(\epsilon^{4+\kappa})`$
gives the claim. When $`x=0`$, $`W=1`$ almost everywhere.

## Dependencies

Dependencies: the [quantitative cubic improvement](quantitative-cubic-15.md) and [local normalization](subcubic-moment-local.md).
