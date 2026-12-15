# Entropy loss below the abundance infimum

[Back to the collection overview](../README.md)


Write $`c`$ for the [infimum of abundances](nonattainment.md) in the
[finite model](../README.md#the-conjecture). All logarithms are natural.
This result complements the [large upper sets](large-upper-sets.md)
required near the infimum by controlling lower tails in every family,
regardless of whether Frankl's union-closed sets conjecture holds.

**Theorem.** Put $`Y(x)=-\log(1-x)`$ and
```math
B_c(r)=Y(r)\int_{Y(r)}^{Y(c)} \frac{1-(1-c)e^v}{v^2}\,dv
 \qquad (0\lt r\lt c).
```
Set $`B_c(0)=c`$, the continuous limit. For every such family $`\mathcal F`$ of $`m`$ rows and every probability law $`\nu`$ on it, with **no monotonicity assumption**, if all marginals are at most $`r<c`$ then
```math
H(\nu)\le (1-B_c(r))\log m.\qquad\text{(1)}
```
For every $`0<r<c`$ there is a probability vector $`w`$ on the points such that
```math
\Pr_{X\text{ uniform}}[w\cdot X\le r]\le m^{-B_c(r)}.\qquad\text{(2)}
```
In particular $`B_c(c-\epsilon)\sim\epsilon^2/[2(1-c)^2Y(c)]`$. If $`c=1/2`$ this coefficient is $`2/\log2`$, attained to leading order on a Boolean cube with independent input law of marginal $`1/2-\epsilon`$. Neither bound requires adjoining an empty row in its statement.

The formula is increasing in $`c`$ for fixed $`r<c`$, since the integrand
increases and vanishes at the upper endpoint. Thus the
[two-fifths bound](pair-frequency.md) also gives explicit versions
with $`c`$ replaced by $`0.4000032`$ for $`r<0.4000032`$.

## Mixing the top row with arbitrary symbols

Let $`L=\log m>0`$, $`\mu`$ uniform. Suppose a random nonempty union-closed subfamily $`A\subseteq\mathcal F`$ has average frequencies $`\mathbb E p_i(A)\le t<c`$ at every point. Then
```math
I=\mathbb E[-\log\mu(A)]\ \ge\ \frac{c-t}{1-t}L.\qquad\text{(3)}
```
Indeed if this fails choose $`I/L<\alpha<(c-t)/(1-t)`$. Add a new symbol for the singleton family consisting of the top row, with probability $`\alpha`$, using the old symbols with remaining probability. Frequencies in this mixture are at most $`\alpha+(1-\alpha)t<c`$. Its mean log deficit is $`(1-\alpha)I+\alpha L<(2\alpha-\alpha^2)L`$. The union of any two or more symbols has deficit $`L`$ whenever either of the first two is the new symbol and nonnegative deficit otherwise. Thus the strict deficit separation in the [product construction](nonattainment.md#a-construction-with-union-closed-subfamilies) holds, also after passing to rational masses retaining both strict margins and sampling two positions without replacement. Repeating the construction gives a family of abundance below $`c`$, impossible. The top symbol guarantees nonempty union.

## Negative cylinders

First suppose $`\varnothing\in\mathcal F`$. Fix $`0<t<c`$. For $`\lambda\ge0`$ write $`s=\sum_i\lambda_i`$, $`Z=\mathbb E_\mu e^{-\lambda\cdot X}`$. Minimize $`\log Z+t s`$. This continuous function tends to infinity as $`s\to\infty`$ because $`\log Z\ge-L`$. At a minimizer the tilted law $`\tau(X)=\mu(X)e^{-\lambda\cdot X}/Z`$ satisfies $`\mathbb E_\tau X_i\le t`$, with equality for active $`\lambda_i>0`$. Write
```math
g(t)=L^{-1}\min_{\rho:\ \mathbb E_\rho X_i\le t\ \forall i}D(\rho\Vert\mu)
     =L^{-1}(-\log Z-ts).
```
Indeed $`D(\rho\Vert\mu)=D(\rho\Vert\tau)-\lambda\cdot\mathbb E_\rho X-\log Z`$ and equality holds at $`\tau`$. Thus $`g`$ is convex as a supremum of affine functions, and $`-s/L`$ is a subgradient at $`t`$.

Select $`S`$ from the independent inclusion law $`Q`$ with probabilities $`b_i=1-e^{-\lambda_i}`$. Write $`A_S=\{x\in\mathcal F:x\cap S=\varnothing\}`$. Conditioning independent $`S\sim Q`$, $`X\sim\mu`$ on $`X\in A_S`$ has probability $`Z`$ and gives marginals $`X\sim\tau`$ and
```math
P(S)=Q(S)\mu(A_S)/Z.
```
Since $`X`$ given $`S`$ is uniform on $`A_S`$, (3) applies to this random cylinder. Consequently
```math
\frac{c-t}{1-t}L\le I=-\log Z-D(P\Vert Q).\qquad\text{(4)}
```
Conditional on $`X`$ after this conditioning, each $`i\notin X`$ is still selected with probability $`b_i`$, so $`P[i\in S]=(1-t)b_i`$ (also true when $`b_i=0`$). By subadditivity of entropy, with $`d`$ denoting Bernoulli divergence,
```math
D(P\Vert Q)\ge\sum_i d((1-t)b_i\Vert b_i)\ge [t+(1-t)\log(1-t)]s.
```
For the last bound differentiate $`d((1-t)(1-e^{-u})\Vert1-e^{-u})`$ in $`u>0`$. Its derivative is $`t+v\log(v/(v+t))`$ with $`v=(1-t)e^{-u}`$. This expression decreases in $`v`$ since $`\log x+1-x\le0`$. Its infimum is therefore $`t+(1-t)\log(1-t)`$.

Combining with (4), at differentiability points
```math
g(t)-(1-t)Y(t)g'(t)\ge \frac{c-t}{1-t}.
```
In the variable $`y=Y(t)`$, $`G(y)=g(1-e^{-y})`$ has $`G-yG'\ge1-(1-c)e^y`$. Integrate $`-(G/y)'`$ up to $`Y(c)`$, using $`g(c)\ge0`$ and local Lipschitz continuity of the finite convex function, to obtain $`g(r)\ge B_c(r)`$. The expansion at $`c`$ follows by Taylor expansion of the integrand at its vanishing endpoint. This proves (1). At $`r=0`$ only the empty row is possible.

If the empty row is missing, apply (1) to the $`N`$th Cartesian power with one global empty row adjoined and the law $`\nu^{\otimes N}`$ supported on the old rows. Divide by $`N`$ and take $`N\to\infty`$ to prove (1) with the original $`m`$.

For (2), the set of laws with $`D(\nu\Vert\mu)\le u L`$ is compact convex. If $`0<u<B_c(r)`$ then (1) and finite-dimensional minimax give a probability weight vector $`w_u`$ with $`\mathbb E_\nu(w_u\cdot X)>r`$ for every such law. Consider the set $`w_u\cdot X\le r`$ directly. If nonempty its uniform law has deficit $`>uL`$, so its cardinality is $`<m^{1-u}`$. Because only integer cardinalities occur, for $`u`$ sufficiently close to $`B_c(r)`$ this already gives the required bound. This proves (2).


---

[References](../references.md) · [Reproducible certificates](../code/README.md)
