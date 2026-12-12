# Dependence in every positive-density random projection

[Back to the collection overview](../README.md)


Assume the [abundance infimum](nonattainment.md) is $`c<1/2`$.
Let $`F`$ be a union-closed family on $`n`$ points and $`X`$ a row of any
law on $`F`$. Use natural logarithms. For $`S`$ a set of points let
```math
C(S)=\sum_{i\in S}h(p_i)-H(X_S),\qquad p_i=\Pr(i\in X).
```
Here $`h`$ denotes binary entropy. Take $`S_x`$ by including each point
independently with probability $`x`$, independently of $`X`$, and put
$`f(x)=\mathbb E C(S_x)/n`$.

**Theorem.** Along any sequence with $`n\to\infty`$,
$`\log|F|-H(X)=o(n)`$, $`p_i\le c+o(1)`$ uniformly, and a positive
fraction of the points having $`p_i\ge u`$ for some fixed $`u>0`$,
there is a constant $`k>0`$ such that
```math
\liminf f(x)\ge k x^3 \qquad (0\lt x\le1).                  \tag{1}
```
The same lower bound holds with probability tending to one for
$`C(S_x)/n`$, reducing $`k`$ if needed. In particular this applies
to uniform counting on [regular families](regular-frequencies.md)
of frequencies approaching $`c`$, with $`k`$ depending only on $`c`$.
The result forces extensive dependence even in projections onto
an arbitrarily small fixed fraction of the points.

## A finite inequality

Fix $`0<u\le v<1/2`$. Put
```math
U=\{i:u\le p_i\le v\},\quad D=\log|F|-H(X),\quad
 \Lambda=\sum_i(p_i-c)_+.
```
With $`g,b,r`$ from [the common pattern estimate](common-patterns.md)
for $`u,v`$, and $`m=\sum_t t\beta_t\le1/c`$ from the
[universal inequality](random-families.md), we claim that for every
$`S\subseteq U`$, $`s=|S|`$, and $`\xi>0`$,
```math
\begin{aligned}
 gs\le{}&(m-1)C(S)+b\sqrt{msC(S)/2}+(1+1/\xi)D\\
        &+\frac{(m+1)\log2}{c}
          \left[\Lambda+n\xi+
          \sum_{j\notin S}\sqrt{I(X_j;X_S)/2}\right].
 \end{aligned}
\tag{2}
```

Indeed use the common pattern experiment $`W=(R,X_R)`$, without a
query transcript. Thus $`R`$ is an independent $`r`$-sample of $`S`$.
Conditionally on $`W`$, take $`t`$ independent patterns with the law
of $`X_S`$ given $`W`$, and let $`Y_t`$ be their union. The entropy
estimate there gives
```math
\sum_t\beta_t H(Y_t)-H(X_S)
 \ge gs-(m-1)C(S)-b\sqrt{msC(S)/2}.
```

To bound the left side from above we modify the frequency correction
there. For each $`W`$, write $`a_j=\Pr(j\in X\mid W)`$.
Independently of the row given $`W`$, put each $`j\notin S`$ in an
erasure set $`E`$ with probability
```math
\frac{(a_j+\xi-c)_+}{a_j+\xi}.
```
Sample $`X_S`$ and $`X_E`$ given $`W,E`$. Take the full fibre in $`F`$
with these prescribed bits, apply the
[negative-cylinder bound (15)](equal-readings.md#large-upper-sets-for-laws-of-nearly-full-entropy)
inside the fibre at tolerance $`\xi`$, and erase $`S\cup E`$ from the
resulting subfamily. This is injective within the fibre. At fixed
$`W`$, each point outside $`S`$ has mean frequency at most
$`(a_j+\xi)\Pr(j\notin E\mid W)\le c`$, so we can use the universal
inequality without any further correction.

The mean deficit inside the fibre is at most $`D`$. In fact at fixed
$`R`$ these observations form a channel from the row, which first
reads $`X_R`$, draws $`E`$ from a law depending only on $`R,X_R`$ and
then reads $`X_S,X_E`$. Under the uniform input the posterior is
uniform on the specified fibre. Apply the relative entropy chain
rule. Hence the single-input mean log size is at least
```math
\log|F|-H(X_S)-(\log2)\mathbb E|E|-(1+1/\xi)D,
```
since $`E`$ gives no additional information about $`X`$ given $`R,X_S`$,
and the bits on $`E`$ cost at most $`|E|\log2`$.

In $`t`$ draws with common $`W`$, the pre-erasure outputs have pattern
$`Y_t`$ on $`S`$. Their count has expected logarithm at most
$`\log|F|-H(Y_t)`$ by the cross-entropy bound against the uniform
pattern law. Given one such output we need specify at most the
bits on the union of the $`t`$ erasure sets to know the actual output.
This costs at most $`t(\log2)\mathbb E|E|`$ on average. It remains to
use
```math
c\,\mathbb E|E|\le\Lambda+n\xi+
           \sum_{j\notin S}\mathbb E(a_j-p_j)_+
 \le\Lambda+n\xi+\sum_{j\notin S}\sqrt{I(X_j;X_S)/2}
```
by Pinsker's inequality and data processing. This proves (2).

## The growth of total correlation

The function $`f`$ is a polynomial with
```math
nf'(x)=\sum_j\mathbb E I(X_j;X_{S_x\setminus\{j\}}).
```
Indeed differentiate each inclusion probability separately and use
the entropy chain rule. The derivative is nondecreasing by data
processing, with $`0\le f'(x)\le\log2`$ and $`f(x)\le x f'(x)`$.

Apply (2) to $`S=S_x\cap U`$. Then $`\mathbb E C(S)\le nf(x)`$
by monotonicity, and the expected sum of square roots on the right
is at most $`n\sqrt{f'(x)/2}`$ by data processing and Cauchy--Schwarz.
The same inequality bounds $`\mathbb E\sqrt{s C(S)}`$ by
$`n\sqrt{x f(x)}`$. Divide by $`n`$ and take $`\xi=\sqrt{D/n}`$, using
a limit for $`D=0`$. We obtain, for a constant $`A`$ depending only on
$`c,u,v`$,
```math
x\frac{|U|}{n}\le A\left[
     \sqrt{f'(x)}+\sqrt{D/n}+\frac{\Lambda}{n}\right].        \tag{3}
```
Here $`D/n\le\log2`$. In particular if $`|U|\ge\alpha n>0`$, then
by integrating on $`[x/2,x]`$ we get
```math
f(x)\ge\frac x2\left(
      \frac{\alpha x}{2A}-\sqrt{D/n}-\frac{\Lambda}n
                      \right)_+^2.                         \tag{4}
```
Taking $`v`$ strictly between $`c`$ and $`1/2`$ proves (1), decreasing
$`u`$ if necessary.

Finally a change to one point of $`S_x`$ changes $`C(S_x)`$ by at
most $`\log2`$. The variance is at most $`n(\log2)^2`$, by revealing
the inclusion indicators successively and adding the variances
of the successive martingale differences. Chebyshev's inequality
proves the probability assertion at every fixed $`x>0`$.


---

[References](../references.md) · [Reproducible certificates](../code/README.md)
