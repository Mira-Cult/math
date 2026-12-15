# A contrast exponent of three eighths for the five-rung inequality

Use the graph $`H`$, laws and notation of the
[one-third contrast proof](contrast-third.md) for $`H_0`$.

**Theorem.** Suppose $`0\le W\le C<\infty`$ is a measurable rectangular
kernel with both degree functions one almost everywhere.
Put $`x=t(C_4,W)-1,\ z=Cx^{3/8}`$. Then

```math
z\le 1/100 \quad\Longrightarrow\quad t(H,W)\ge1+4x.
\qquad\text{(1)}
```

Moreover $`t(H,W)\ge1+(5-O(z^{2/3}))x`$ uniformly as $`z\to0`$.
There is no rank or transitivity hypothesis. The unrestricted
Sidorenko inequality for $`H_0`$ remains open.

## Splitting the rungs

First take finite data with $`x=\epsilon^4>0`$ and $`z\le1/100`$.
Write $`U=W-1`$, and $`a,b`$ for the integral-kernel diagonals
of $`(UU^*)^2,(U^*U)^2`$. Their means are $`x`$.
On the probability law $`d\pi=W\,d\mu d\nu`$ use the transfer $`T`$
with kernel $`W(u,v')W(u',v)`$ between rungs $`(u,v),(u',v')`$.
Put $`P`$ equal to the constant projection and $`Z=T-P`$.
Equation (1) of the one-third proof gives

```math
t(H,W)\ge1+5x+\mathrm{tr}Z^5 .
\qquad\text{(2)}
```

Let

```math
r=\epsilon^{1/8},\qquad \delta=z/500,\qquad
 D=\{(u,v):a(u)b(v)>\epsilon^6/\delta^2\},\qquad E=D^c .
```

By the dyadic bounds preceding (2) in the one-third proof,
with threshold $`L=\epsilon^6/\delta^2`$,

```math
d=\pi(D)\le7\delta\epsilon^2,\qquad
 \int_E ab\,d\pi\le18\epsilon^8/\delta.
\qquad\text{(3)}
```

Indeed the two terms for $`d`$ are at most
$`2\delta^2\epsilon^2+2\delta\epsilon^2\sum_{k\ge1}2^{-k/2}`$,
and those for the integral are at most
$`4\epsilon^8+(2\epsilon^8/\delta)\sum_{k\le2}2^{k/2}`$.

Use block notation without renormalizing the restrictions. Define

```math
\alpha=z+2r^4,\quad \beta=9000^{1/4}\sqrt z+2r,\qquad
 s=\alpha\epsilon^{1/2},\quad t=\beta\epsilon^{7/8}.
```

Then

```math
\|Z_{DD}\|_{S_4}\le s,\quad
 \|Z_{EE}\|_{S_4}\le t,\quad
 \|Z_{DE}\|_{S_4}\le t.
\qquad\text{(4)}
```

Here $`S_4`$ is the Schatten norm. For the first bound use
$`\|Z\|_{S_4}\le C\epsilon^2+2\epsilon=s`$ as in the
[localized contrast proof](localized-contrast.md).

For the other bounds we estimate the whole operator from the
$`E`$ block to all rungs. The single-coordinate part of $`Z`$
costs at most $`2\epsilon`$ as in the localized contrast proof.
For the quadratic part let $`K`$ have kernel $`U(u,v')U(u',v)`$
on the product law, and let $`M,N`$ be multiplication by
$`\sqrt W,\sqrt{W1_E}`$, respectively. The part to be bounded
identifies up to zeros with $`B=MKN`$. Since $`M^2\le C I`$,
we have $`B^*B\le C NK^2N`$ in operator order. Thus

```math
\|B\|_{S_4}^4
 \le C^2\mathrm{tr}\big((NK^2N)^2\big)
 \le C^3\mathrm{tr}(NK^4N)
 = C^3\int_E ab\,d\pi .
```

The first inequality uses eigenvalue monotonicity for positive
operators and the second uses $`N^2\le C I`$ between the two
factors $`K^2`$. The diagonal of the integral kernel of $`K^4`$
is $`ab`$ because $`K^2=(UU^*)\otimes(U^*U)`$.
Taking fourth roots and adding $`2\epsilon`$ gives $`t`$ as an
upper bound by (3), proving (4).

Consider the 32 cyclically read words of length five in $`D,E`$
in the expansion of $`\mathrm{tr}Z^5`$, with each letter
specifying one rung. Of the 16 words with at least three letters
$`E`$, five have exactly one $`DD`$ edge, and the other eleven
have none. Thus by Schatten Hölder the sum of their absolute
values, divided by $`x`$, is at most

```math
\frac{5s t^4+11t^5}{x}=5\alpha\beta^4+11\beta^5 r^3 .
\qquad\text{(5)}
```

## A path bound for at least three rungs in D

Let $`R=T+P`$, so $`|Z|\le R`$ entrywise and the negative part
of each entry of $`Z`$ is at most one. We use

```math
\|R\|_{\rm op}\le \ell:=21/10,\qquad \|R1-2\|_2\le v:=\sqrt C\,\epsilon^3,
 \qquad
 \|R1_D\|_2\le w:=2d+2\epsilon\sqrt d+2v .
\qquad\text{(6)}
```

The first follows from $`\|Z\|_{\rm op}\le 2\epsilon+C\epsilon^2`$
by (4) and its proof. Indeed $`r^{12}\le z\le1/100`$, so
$`2\epsilon+C\epsilon^2=2r^8+zr^4<1/10`$.
The second uses $`T1-1=UU^*U`$
evaluated at the rung, as in the one-third proof.

For the last bound put $`G=W1_D`$ on the original product space.
We have $`\|G\|_{\rm op}\le2\epsilon`$. Indeed
$`(\mu\otimes\nu)(D)\le\delta^2\epsilon^2`$ by the means of $`a,b`$.
Also $`F=U1_D`$ satisfies $`\|F\|_{S_4}\le\sqrt2\epsilon`$
since the row sections of $`D`$ are nested. On a pair of rows
with the first section contained in the second,
$`FF^*=FU^*`$ entrywise. Splitting pairs into the two orders yields
$`\|F\|_{S_4}^4\le2\|FU^*\|_{S_2}^2  \le2\epsilon^2\|F\|_{S_4}^2`$. Thus $`G=1_D+F`$ has the claimed
bound. Now $`T1_D=WG^*W`$ evaluated at the rung. Expanding both
copies of $`W=1+U`$, the constant term is $`d`$, and each linear
term has $`L^2(\pi)`$ norm at most $`\epsilon\sqrt d`$. Indeed
the two degree functions of $`G`$ lie in $`[0,1]`$ with mean
$`d`$, and both coordinate marginals of $`\pi`$ are the original
laws. The quadratic term has product-law $`L^2`$ norm at most

```math
\|UG^*U\|_{S_2}\le\|U\|_{S_4}^2\|G\|_{\rm op}\le2\epsilon^3 .
```

Its rung norm is at most $`2v`$, proving (6).

For a five-cycle of rungs with negative product of $`Z`$-entries,
delete a negative factor. Its absolute value is at most one and
the product of the remaining four magnitudes is bounded by the
corresponding path product of entries of $`R`$.
If at least three rungs belong to $`D`$, we can sum this upper
bound over the five choices of deleted edge and the ten choices
of three marked positions in $`D`$, leaving the other two positions
unrestricted. This bounds the total negative contribution from all
terms not covered by (5), without counting any positive contributions
against the estimate.

Split such a four-edge path at the middle marked position.
On either side let $`i\ge1`$ be the distance to the other mark on
that side and $`j\ge0`$ the remaining distance to the endpoint.
Writing $`M_D`$ for multiplication by $`1_D`$, the arm contributes
the function $`R^i M_D R^j1`$. Its $`L^2(\pi)`$ norm is at most

```math
\ell^{i+j-1}(w+jv).
```

In fact $`\|R^j1-2^j1\|_2\le j\ell^{j-1}v`$ by telescoping, so (6)
bounds the constant and error terms separately. The two lengths
$`i+j`$ sum to four and each $`j\le2`$. Cauchy–Schwarz at the
middle mark therefore bounds each path integral by $`\ell^2(w+2v)^2`$.
Using (3) and $`v/\epsilon^2=\sqrt z\,r^2`$, the total cost
divided by $`x`$ is at most

```math
50\ell^2\left(14\delta+2\sqrt{7\delta}+4\sqrt z\,r^2\right)^2 .
\qquad\text{(7)}
```

## Conclusion

Since $`r\le z^{1/12}`$, we have
$`\alpha=O(z^{1/3}),\ \beta=O(z^{1/12})`$.
Thus (5) is $`O(z^{2/3})`$ and (7) is $`O(z)`$, proving
the asymptotic bound by (2).

For (1), if $`C\epsilon^{4/3}\le1/10`$, invoke the one-third
theorem directly. Otherwise $`r^{4/3}<10z\le1/10`$, so
$`r<9/50`$. Then $`\alpha<1/80,\ \beta<27/20`$, and the
parenthesis in (7) is less than $`1/25`$ since
$`\delta\le2\cdot10^{-5}`$. The resulting sum of (5) and (7)
is at most

```math
\frac5{80}\left(\frac{27}{20}\right)^4+
 11\left(\frac{27}{20}\right)^5\left(\frac9{50}\right)^3+
 \frac{50}{25^2}\left(\frac{21}{10}\right)^2<1 .
```

This proves (1).

When $`x=0`$, $`W=1`$ almost everywhere. For measurable $`W`$
use the same finite product partitions as in the one-third proof.
They preserve both degrees and the cap, compress the centered
operator in $`S_4`$, and give convergence of both densities by
bounded telescoping in $`L^1`$.

## Dependencies

Dependencies: the [one-third contrast estimate](contrast-third.md) and the [localized contrast proof](localized-contrast.md).
