# Upper sets attached to typical conditional laws

[Back to the collection overview](../README.md)


Let $`F`$ be a nonempty finite union-closed family on a nonempty ground
$`V`$, and let $`P`$ be a positive increasing probability law on $`F`$. Use
natural logarithms. Put $`c`$ for the [abundance infimum](nonattainment.md),
$`\beta`$ for the [universal distribution](random-families.md), and
```math
m=\sum_{t\ge2}t\beta_t,\qquad
 R(u)=\sum_{t\ge2}\beta_t\frac{1-(1-u)^t}{u}\qquad(0<u<1).
```
Thus $`2\le m\le1/c`$ and $`R(u)\uparrow m`$ as $`u\downarrow0`$ by
monotone convergence. This note gives a necessary condition for
sequences approaching $`c`$, in particular if
Frankl's union-closed sets conjecture fails.

For example take $`P`$ uniform, $`L=\log|F|`$ and any law $`\nu`$ on $`F`$
with $`H(\nu)=L-o(L)`$ and maximum marginal at most $`c+o(1)`$, with
$`L\to\infty`$. For $`X\sim\nu`$ we will prove
```math
\log|\{y\in F:y\supseteq X\}|\ \ge\ (1-1/m)L-o(L)
 \qquad\text{with probability tending to one}.                \tag{1}
```
This count also equals $`|\{y\setminus X:y\in F\}|`$, since one
can join any row to $`X`$. The result controls the lower tail.
A bound for the mean alone follows by the chain rule, since each
site of an independent row survives deletion of $`X`$ with probability
at least $`1-c-o(1)`$.

Here is the conditional form for uniform counting. Suppose $`X`$ is
itself uniform on $`F`$ with maximum marginal $`a=c+o(1)`$. Partition
$`F`$ arbitrarily into union-closed cells, and let $`B`$ be the cell
of $`X`$. Write $`\uparrow B`$ for all rows in $`F`$ above some row of $`B`$.
Then
```math
\mathbb E\left(m\log\frac{|F|}{|\uparrow B|}
                 -\log\frac{|F|}{|B|}\right)_+
       =o(H(B))                                               \tag{2}
```
whenever $`H(B)/(\sqrt L+(a-c)L)\to\infty`$. Here $`H(B)`$ is the entropy
of the cell index. In particular one may use the transcripts of
any adaptive sequence of bit tests. For a fixed set $`S`$ of tested
labels, if $`B`$ is the cell with $`X\cap S=z`$, one can replace
$`|\uparrow B|/|F|`$ in (2) by the possibly larger
$`\Pr_P(Y\cap S\supseteq z)`$ for an independent uniform row $`Y`$.

## A finite comparison

Allow any joint law of a finite symbol $`Z`$ and $`X\sim\nu`$ on $`F`$.
For each positive-mass $`z`$, write $`\rho_z`$ for the law of $`X`$ given
$`Z=z`$. Let $`B_z\subseteq F`$ be a union-closed family containing
its support. Put
```math
\begin{aligned}
 I_z&=D(\rho_z\Vert P),&
 J_z&=\min_{\sigma\succeq\rho_z}D(\sigma\Vert P),\\
 d_z&=I_z-\min_{\substack{\sigma\succeq\rho_z\\
                        \operatorname{supp}\sigma\subseteq B_z}}
                         D(\sigma\Vert P).
 \end{aligned}
```
The minima run over laws on $`F`$ subject to the indicated conditions.
The order $`\succeq`$ is stochastic domination, tested on every upper
set. In particular $`0\le J_z\le I_z`$ and
$`0\le d_z\le D(\rho_z\Vert P(\cdot\mid B_z))`$. Since every
dominating law is supported on $`\uparrow B_z`$,
$`J_z\ge-\log P(\uparrow B_z)`$.

Define
```math
C=-\mathbb E_\nu\log P(X),\quad D=D(\nu\Vert P),\quad
 \tau=(\max_i\Pr_\nu(i\in X)-c)_+ .
```
For $`0<u<1`$ and $`\eta>0`$ we have
```math
\boxed{\displaystyle
 u\,\mathbb E\big(R(u)J_Z-I_Z\big)_+
 \ \le\ \frac{\tau+\eta}{c}C+
   (1+1/\eta)(D+\log2)+\frac u\eta\mathbb E d_Z .}             \tag{3}
```
When $`\nu=P`$ one may replace $`D+\log2`$ by $`u^2/[4(1-u)]`$.

Indeed for (1) take $`Z=X`$, $`B_z=\{z\}`$. Then $`I_z=C=L`$, $`d_z=0`$
and $`J_z=-\log P(\uparrow B_z)`$ by conditioning on this upper set.
For fixed $`u`$, use $`\eta=\sqrt{(D+1)/L}`$ in (3), divide by $`L`$
and let $`u\downarrow0`$ after the sequence limit. This gives
$`\mathbb E(mJ_Z-I_Z)_+=o(L)`$ and proves (1) by Markov's inequality.
For (2) take $`Z=B`$ and $`\eta=1/\sqrt L`$. Now $`d_Z=0`$,
$`\mathbb E I_Z=H(B)`$ and
```math
\mathbb E(mJ_Z-I_Z)_+\le
 \mathbb E(R(u)J_Z-I_Z)_+ +(m-R(u))H(B).
```
The same order of limits proves (2). This argument also applies with
$`L=H(P)`$ and $`P(B),P(\uparrow B)`$ in place of the uniform probabilities
when $`X\sim P`$ is increasing on $`F`$.

## A correction preserving stochastic domination

Take a law $`\rho`$ supported on a union-closed subfamily $`B\subseteq F`$,
and use $`I,d`$ as for one symbol above. We construct a random
prescribed law $`\xi`$ increasing on its own union-closed support
such that
```math
\begin{aligned}
 \sigma=\mathbb E\xi&\succeq\rho,\qquad
 \Pr_\sigma(i\in X)\le\Pr_\rho(i\in X)+\eta\quad(i\in V),\\
 \mathbb E D(\xi\Vert P)&\le I+d/\eta.
 \end{aligned}
\tag{4}
```
This adds the domination requirement to the
[negative-cylinder construction](equal-readings.md#large-upper-sets-for-laws-of-nearly-full-entropy).

Minimize $`D(\sigma\Vert P)`$ over laws on $`B`$ satisfying the first
line. We may replace $`B`$ by the upper closure within $`B`$ of the
support of $`\rho`$, since domination forces this support restriction.
The smaller family is still union-closed. There is a feasible law
positive there. Indeed starting with $`\rho`$, move a small amount of
mass up to every missing row from a row of positive mass below it.
The total amount can be made less than $`\eta`$. Hence the minimum
has full support there, by taking a directional derivative towards
that positive law.

The first order conditions on this polytope give
```math
\sigma(x)\ \propto\ P(x)\exp\left(V_0(x)-\sum_i\lambda_i x_i\right),
```
where $`x_i=1_{i\in x}`$, $`V_0`$ is an increasing function from the
active upper-set constraints and $`\lambda_i\ge0`$ can be positive
only at tight marginal caps. In detail, the negative gradient lies
in the cone of the outward normals of the active inequalities plus
the span of the constant vector, by separation from this cone.
Upper sets contribute negative indicators to the outward normals,
and marginal caps positive bit indicators. By convexity,
```math
I-D(\sigma\Vert P)\ge
 \mathbb E_\rho\log(\sigma/P)-\mathbb E_\sigma\log(\sigma/P)
 \ge\eta\sum_i\lambda_i .
```
The left side is at most $`d`$.

Draw a row of law $`\sigma`$ and independently at each absent site
mark it with probability $`1-e^{-\lambda_i}`$. Given the marks the
conditional law $`\xi`$ is proportional to $`P(x)e^{V_0(x)}`$ on
the rows avoiding them, since the unmarked absent sites contribute
the factors cancelling the fields. This law is increasing on that
union-closed support. The expected divergence of $`\xi`$ from $`P`$
is $`D(\sigma\Vert P)`$ plus the mutual information in the marks.
By conditional independence this information is at most the sum
over sites of the single-bit informations, each at most
$`(1-e^{-\lambda_i})\log 2`$ by revealing the bit with the indicated
probability and discarding the distinction between a hidden bit
and a revealed one. This proves (4).

## Selective disclosure

Let $`T=\{z:R(u)J_z>I_z\}`$. If $`Z\in T`$, disclose $`Z`$ with
probability $`u`$, using a fresh coin. Otherwise disclose nothing.
Let $`r=u\Pr(Z\in T)`$, and let $`\rho_0`$ denote the posterior on
no disclosure, using a fresh symbol $`0`$ even if necessary to
distinguish this outcome. Write
```math
D_0=(1-r)D(\rho_0\Vert P).
```
By retaining just the binary disclosure indicator, the mean
posterior divergence from $`P`$ is $`D`$ plus at most $`\log 2`$,
so $`D_0\le D+\log 2`$. If $`\nu=P`$, the density of $`\rho_0`$ relative
to $`P`$ is
```math
\frac{1-u\Pr(Z\in T\mid X)}{1-r}.
```
Relative entropy is at most the mean square deviation of this
density from one under $`P`$, by $`\log x\le x-1`$. The conditional
probability has variance at most $`1/4`$, giving $`D_0\le u^2/[4(1-u)]`$.

Use (4) on each disclosed posterior with its $`B_z`$, and on
$`\rho_0`$ with $`B=F`$, for which the corresponding $`d`$ is at most
$`D(\rho_0\Vert P)`$. For the resulting random prescribed law $`\xi`$ put
$`C'=-\mathbb E\mathbb E_\xi\log P(X)`$. We have $`C'\le C`$ by
domination and monotonicity of $`\log P`$. Its mean entropy is at least
```math
C'-(1+1/\eta)D_0-u\mathbb E[1_{Z\in T}(I_Z+d_Z/\eta)].
```
Keep this prescribed law with probability $`v=c/(c+\tau+\eta)`$,
using the singleton empty row otherwise. The maximum mean marginal
is at most $`c`$.

Apply [the prescribed-law comparison (2)](lift-pressure.md) to
this input. In a list of $`t`$ independent draws consider any feasible
output law, chosen separately for the list. Unless every entry is
the added symbol, the output belongs to $`F`$, and its entropy equals
its cross entropy against $`P`$ minus its divergence from $`P`$.
The output dominates the first retained prescribed law, so the
cross entropy averages to at most $`C'`$ conditional on there being
a retained entry. If there are none, the output has zero entropy.

For the divergence use instead the first retained **disclosure**,
if there is one. Conditional on the position of that disclosure and
its symbol $`z`$, the output law averaged over all other randomness
dominates $`\rho_z`$ by (4). Indeed the selection uses only the
disclosure and retention flags, before drawing the prescribed laws.
Thus the mean divergence under this conditioning is at least $`J_z`$
by convexity. The probability of a retained disclosure in one draw
is $`vr`$. Summed over positions, the contribution subtracted from
the mean entropy for the $`t`$ draws is at least
```math
vu\,\mathbb E[1_{Z\in T}J_Z]\sum_{j=0}^{t-1}(1-vr)^j.
```
Averaging over $`\beta`$, the geometric sum contributes at least
$`R(u)`$ since $`vr\le u`$. Compare with the input entropy lower bound
multiplied by $`v`$, divide by $`v`$ and use
$`(1-v)C'/v\le(\tau+\eta)C/c`$. This gives (3).

## An exceptional probability at the abundance gap scale

Return to uniform $`P`$ with $`L=\log|F|>0`$ and arbitrary $`\nu`$.
For every $`\gamma>0`$ we have
```math
\Pr_\nu\left(\log|\uparrow\{X\}|
       \le (1-1/m-\gamma)L\right)
 \le O_{c,\beta,\gamma}\left(\tau+\sqrt{D/L}+1/L\right).       \tag{5}
```
In particular, if $`c<1/2`$ and $`\nu=P`$ with maximum frequency
$`a\to c`$, the exceptional probability is $`O_{c,\beta,\gamma}(a-c)`$
by the [gap estimate](nonattainment.md).

In the proof of (3) we may use any disclosure set $`T`$ provided the
left side is changed to
$`u\mathbb E[1_{Z\in T}(R(u)J_Z-I_Z)]`$. Write $`p=\Pr(Z\in T)`$
and $`f=\Pr(Z\in T\mid X)`$. For $`0<u\le1/2`$ we have
```math
\begin{aligned}
 D_0
 &= (1-up)D(\rho_0\Vert\nu)+
            \mathbb E_\nu[(1-uf)\log(\nu(X)/P(X))]\\
 &\le 2u^2 p+D+u\sqrt{2pD}\le 2D+3u^2p.
 \end{aligned}
```
Indeed the first term is at most $`u^2\operatorname{Var}_\nu(f)/(1-up)`$
by the same density calculation as before. For the second use
Cauchy--Schwarz on the negative part of the log likelihood ratio
and $`x\log^2x\le2(x\log x-x+1)`$ for $`0<x\le1`$. The latter follows
by differentiation and equality at one. Thus the negative part has
second moment at most $`2D`$ under $`\nu`$.

For $`Z=X`$ and $`B_z=\{z\}`$ let $`T`$ be the event in (5). Choose
$`u>0`$ small and fixed so $`R(u)(1/m+\gamma)>1`$. On $`T`$ the
difference $`R(u)J_Z-I_Z`$ is at least a positive constant times $`L`$.
We can assume $`p>0`$ and take $`\eta=\sqrt{(D+u^2p)/L}`$ in the
comparison, using the bound on $`D_0`$ just proved and $`d_Z=0`$.
Since $`D\le L`$ and $`L\ge\log2`$, this gives
```math
p\le O_{c,\beta,\gamma}(\tau+\sqrt{D/L}+\sqrt{p/L}).
```
Absorbing half of $`p`$ by the arithmetic-geometric mean inequality
proves (5).


---

[References](../references.md) · [Reproducible certificates](../code/README.md)
