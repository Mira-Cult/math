# Negative fields from partially revealed rows

[Back to the collection overview](../README.md)


Let $`c`$ be the [abundance infimum](nonattainment.md) in the
[finite model](../README.md#the-conjecture). Use natural logarithms,
write $`X_i`$ for the membership bits of a row of $`\mathcal F`$, and
take a law
```math
\mu(X)\propto\exp\left(V(X)-\sum_i\lambda_i X_i\right),
 \qquad \lambda_i\ge0,
```
with $`V`$ increasing. Write $`p_i=\mu(X_i=1)`$ and let $`D,d`$ denote
relative entropy of general and Bernoulli laws, respectively. Put
```math
K=K_\mu(\lambda)=\sup_{\nu\ne\mu}
 \frac{\sum_i\lambda_i d(\mathbb E_\nu X_i\Vert p_i)}
      {D(\nu\Vert\mu)}.
```
In particular $`K\le\sum_i\lambda_i`$. If the bits with positive
weights are independent under $`\mu`$ then $`K\le\max_i\lambda_i`$
by the chain rule.

Say $`\mu`$ transfers at rate $`S>0`$ if for some sequence $`n\to\infty`$
there are union-closed families $`\mathcal A_n`$ on $`n`$ disjoint copies
of the ground set and laws $`\pi_n`$ supported there, satisfying
```math
\log|\mathcal A_n|=nS+o(n),\qquad H(\pi_n)=nS+o(n),
```
with marginal row laws on the individual copies converging uniformly
to $`\mu`$ in total variation. By the
[entropy loss below the infimum](entropy-below-infimum.md),
$`\max_i p_i\ge c`$ for any such law.

**Theorem.** Suppose $`H(\mu)>0`$ and $`p_i\le v<1/2`$ whenever
$`\lambda_i>0`$, for some $`0<v<1/2`$. Define
```math
\gamma=\inf_{0<x\le v}\left(2-\frac{h(x)}{x\log(1/x)}\right),
 \qquad C=4/\gamma ,
```
with $`h`$ binary entropy. If $`K\le1/(16C^2)`$, then $`\mu`$ transfers
at some rate
```math
S\ge H(\mu)-C\sum_i\lambda_i h(p_i)
   \ge(1-CK)H(\mu)>0.
```
Moreover $`\max_i p_i>c`$ if $`c<1/2`$.

Here $`0<\gamma\le1`$. Indeed
$`x\log(1/x)-(1-x)\log(1/(1-x))`$ is strictly concave between its
zeros $`0`$ and $`1/2`$, and the expression defining $`\gamma`$ tends to
one at zero. The second rate inequality follows by testing the
definition of $`K`$ on point masses and averaging with law $`\mu`$.
The smallness assumption uses the field strengths themselves, with
no logarithmic loss or lower bound on positive $`p_i`$.

## A separation criterion for products

Write $`P(X)\propto e^{V(X)}`$. Let $`A`$ be a random nonempty union-closed
subfamily of $`\mathcal F`$, let $`A'`$ be an independent copy, and let
$`A^+`$ be its upper closure within $`\mathcal F`$. Suppose
```math
\mathbb E P(\cdot\mid A)=\mu,\qquad
 S=\mathbb E H(P(\cdot\mid A))>0.
```
Define the costs
```math
I=\mathbb E[-\log P(A)],\qquad
 J=\mathbb E[-\log P(A^+\cap (A')^+)] .
```
If $`J>I`$, then $`\mu`$ transfers at rate $`S`$, with the strictness
conclusion of the theorem. The same holds in the trivial case
$`A=\mathcal F`$ almost surely.

We give the argument, extending the
[product construction](nonattainment.md#a-construction-with-union-closed-subfamilies).
Choose rational approximations to the symbol probabilities of $`A`$.
For each approximation choose a large $`L`$ giving integral symbol
counts in words of length $`L`$. Let $`W`$ consist of all words having
these counts. Use $`n=m|W|`$ disjoint copies of the ground set indexed
by $`(w,h)\in W\times[m]`$. For each $`s\in[L]`$ place symbol $`w_s`$ in
copy $`(w,h)`$ and form the product $`B_s`$ of the indicated subfamilies.
Let $`P_s`$ be the product law with each copy distributed according to
$`P`$ conditioned on its symbol. Write $`I_L,S_L,\mu_L`$ for the quantities
$`I,S,\mu`$ with the approximating symbol probabilities, and put
$`\ell_L=\mathbb E_{\mu_L}\log P(X)`$, so $`S_L=-I_L-\ell_L`$.
All $`s`$ have these same symbol proportions. For any two distinct
positions $`s,t`$ the mean intersection cost per copy, denoted $`J_L`$,
uses two draws without replacement from the symbol counts. Take
$`L\to\infty`$ so that $`J_L-I_L`$ stays bounded away from zero.

Within each $`B_s`$ retain the assignments $`(x_a)_{a=1}^n`$ satisfying
```math
\sum_a\log P(x_a)\ge n(\ell_L-\epsilon).
```
Each resulting product restriction is union-closed since $`P`$ is
increasing. Under $`P_s`$ the restriction has probability tending to
one for fixed $`L`$ and $`\epsilon>0`$ as $`m\to\infty`$, by independence
and boundedness. Every retained assignment has product probability
under $`P^{\otimes n}`$ at least $`\exp(n(\ell_L-\epsilon))`$. Thus the
number retained is at most $`\exp(n(S_L+\epsilon))`$ since
$`P^{\otimes n}(B_s)=e^{-nI_L}`$.

Close the union of all the retained products under unions. An output
using at least two distinct positions $`s,t`$ belongs in each copy
to the intersection of the two upper closures, and satisfies the
same log probability threshold. For each fixed pair the number of
possible such outputs is at most
$`\exp(n(S_L+\epsilon+I_L-J_L))`$. This bounds the whole family by
$`(L+L^2)\exp(n(S_L+\epsilon))`$.

Take as law on the family the uniform mixture over $`s`$ of $`P_s`$
conditioned on retention. It has entropy at least $`nS_L-o(n)`$ by
concavity, since each unconditioned product has entropy $`nS_L`$ and
the discarded event has probability $`o(1)`$ on an alphabet of size
at most $`|\mathcal F|^n`$. Before conditioning this mixture gives
$`\mu_L`$ on every copy by the word counts. First taking $`m`$ large,
then sending $`\epsilon`$ to zero and improving the approximations
along a diagonal sequence proves transfer. In the trivial case use
just one product with every symbol $`\mathcal F`$, omitting all
pair estimates.

If $`c<1/2`$ and $`\max_i p_i=c`$, fix a maximizing $`i`$ and any constant
$`\delta>0`$. Under each $`P_s`$ the probability that the mean of bit
$`i`$ over all copies is at least $`1/2+\delta`$ is exponentially small
in $`n`$, with a uniform exponent for all good approximations, by the
bounded independent summand estimate. The preceding count for a
single retained product therefore improves by this exponential factor
on that event. The pair count already has a uniform exponential saving.
Taking the diagonal sequence with $`\log L=o(n)`$, the event is
exponentially unlikely under uniform counting on the resulting family.
For the $`\delta`$ of [the upper-tail bound](equal-readings.md#large-upper-sets-for-laws-of-nearly-full-entropy),
equation (13), this is impossible. Indeed the mixture has nearly full
entropy, all marginals at most $`c+o(1)`$, and the equal weighting of
copies of $`i`$ uses only marginals $`c+o(1)`$. This proves strictness.

## Revealing a row

Assume some field is positive, since otherwise the trivial case of
the criterion applies. Each active bit has $`0<p_i<1/2`$ and
$`\lambda_i\le K`$ by testing a conditioning on that bit. Write
```math
L_*=\sum_i\lambda_i p_i\log(1/p_i)>0,
 \qquad B=\sum_i\lambda_i p_i\le L_*/\log2 .
```
For any law $`\nu`$ with marginals $`q_i`$, and $`0\le tK\le1`$,
```math
t\sum_i\lambda_i(q_i-p_i)-D(\nu\Vert\mu)
 \le Kt^2 B .                                                \tag{1}
```
Indeed use $`D(\nu\Vert\mu)\ge K^{-1}\sum_i\lambda_i d(q_i\Vert p_i)`$
and the Bernoulli log moment bound
```math
\log\mathbb E e^{z(X_i-p_i)}
 \le p_i(e^z-1-z)\le p_i z^2,\qquad 0\le z\le1,
```
with $`z=tK`$ and $`X_i`$ of mean $`p_i`$. The same proof allows a
different $`t_i\in[0,t]`$ in each term on the left of (1). Taking
the supremum in (1) with $`t=1`$ gives
```math
D(\mu\Vert P)=\log\mathbb E_\mu e^{\sum_i\lambda_i(X_i-p_i)}
 \le KB.                                                    \tag{2}
```

Draw $`X\sim\mu`$. Reveal each bit independently given $`X`$, with
probability of **not** revealing bit $`i`$ given by
$`(1-C\lambda_i)e^{\lambda_i X_i}`$. These probabilities lie in
$`[0,1]`$ since $`e^x\le1/(1-x)`$ for $`0\le x<1`$. Let $`R`$ be the
record of revealed bits and their locations, and let $`A`$ be the
cylinder of rows agreeing with $`R`$. The posterior of $`X`$ is
$`P(\cdot\mid A)`$, since on unrevealed bits the channel exactly
cancels the fields, and the other bits are fixed. Thus
```math
S=H(X\mid R),\qquad I=D(\mu\Vert P)+I(X;R).
```
Writing $`I(\cdot;\cdot)`$ for mutual information, we have
```math
I(X;R)\le C\sum_i\lambda_i h(p_i).
```
Indeed conditional independence gives an upper bound by the sum of
the one-bit mutual informations. Each one-bit channel can first
reveal the bit independently with probability $`C\lambda_i`$, then
erase some of the revealed ones. This proves the rate estimate and
```math
I\le KB+C\sum_i\lambda_i h(p_i).                             \tag{3}
```

## Two sets of positive demands

Let $`Z_i`$ be one if bit $`i`$ is revealed and equals one, and zero
otherwise. Use an independent record to define $`Z'`$ and set
$`T=Z\vee Z'`$. For active $`i`$ write
```math
a_i=1-(1-C\lambda_i)e^{\lambda_i}\in[(C-1)\lambda_i,C\lambda_i],
 \qquad r_i=\Pr(T_i=1)=2p_i a_i-p_i^2 a_i^2.
```
Use $`a_i=r_i=0`$ elsewhere. Every row in $`A^+\cap(A')^+`$ dominates
$`T`$ bitwise. Given $`T`$, draw $`Y`$ from $`P`$ conditioned to dominate
$`T`$ and write $`\nu`$ for its unconditional law, $`q_i=\mathbb E Y_i`$.
Consequently
```math
J\ge \mathbb E[-\log P(X\ge T)]
   =D(\nu\Vert P)+I(Y;T).
```
The probability inside the expectation is evaluated for fixed $`T`$.
By subadditivity of conditional entropy,
```math
I(Y;T)\ge\sum_i I(Y_i;T_i)-\operatorname{TC}(T)
 \ge \sum_i r_i\log(1/q_i)-\operatorname{TC}(T),             \tag{4}
```
where $`\operatorname{TC}(Z)=\sum_i H(Z_i)-H(Z)`$, and similarly for
$`T`$. The last inequality uses the sure inclusion when $`T_i=1`$.

We have $`\operatorname{TC}(T)\le2\operatorname{TC}(Z)`$ by data
processing on the independent pair $`(Z,Z')`$, since total correlation
is divergence from the product of the marginals. In any fixed order,
```math
\begin{aligned}
 \operatorname{TC}(Z)
 &=\sum_i I(Z_i;Z_{<i})
 \le\sum_i a_i I(X_i;Z_{<i})
 \le C\sum_i\lambda_i I(X_i;Z)\\
 &\le CK I(X;Z)\le C^2 K\sum_i\lambda_i h(p_i)
 \le 2 C^2 K L_* .
 \end{aligned}
```
The first inequality uses an independent reveal with probability
$`a_i`$, followed by keeping only positive demands. The second line
uses the definition of $`K`$ on posteriors given $`Z`$, then the record
bound and $`h(p_i)\le2p_i\log(1/p_i)`$ on active bits.

By convexity,
$`\log(1/q_i)\ge\log(1/p_i)-(q_i-p_i)/p_i`$. Also
```math
D(\nu\Vert P)
 =D(\nu\Vert\mu)-\sum_i\lambda_i(q_i-p_i)+D(\mu\Vert P).
```
Since $`r_i/p_i\le2C\lambda_i`$, apply (1) with coefficients
$`t_i=1+r_i/(p_i\lambda_i)`$ on active bits and $`t=1+2C`$. Combining
with (4) yields
```math
\begin{aligned}
 J&\ge\sum_i r_i\log(1/p_i)-K(1+2C)^2 B-4C^2 K L_*\\
 &\ge [2(C-1)-5C^2 K] L_*-K(1+2C)^2B .
 \end{aligned}
```
Here the quadratic terms in $`r_i`$ cost at most $`C^2 K L_*`$ because
$`\lambda_i\le K`$. Subtracting (3) gives
```math
J-I\ge [C\gamma-2-16C^2 K]L_*>0 ,
```
using $`C\ge4`$ and
$`5C^2+(1+(1+2C)^2)/\log2\le16C^2`$. The separation criterion
now proves the theorem.


---

[References](../references.md) · [Reproducible certificates](../code/README.md)
