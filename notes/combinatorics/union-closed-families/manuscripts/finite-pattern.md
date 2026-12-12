# A finite lower bound on pattern entropy

[Back to the collection overview](../README.md)


We give a quantitative variant of the
[pattern estimate](small-balls.md) for families on a bounded
number of labels per unit of entropy. It uses a short description
of sets of zeros in a hypergraph on sampled rows.

Use natural logarithms. Let $`F`$ be union-closed on $`V`$, let
$`L=\log |F|`$, and let $`X`$ have any law $`\nu`$ on $`F`$, with $`V`$ nonempty. Put
$`a=\max_i\Pr(i\in X)`$, $`D=L-H(X)`$, $`n=|V|`$. Fix $`S\subseteq V`$
and write
```math
\Gamma=L-\log |\{x\setminus S:x\in F\}|.
```
Take $`t\ge2`$ independent rows and any event $`E`$ on this tuple,
of probability $`\alpha`$. Let $`R`$ be the pattern of their union
on $`S`$ if $`E`$ holds, and a separate symbol otherwise.
Thus $`H(R)=h(\alpha)+\alpha H(G_t\cap S\mid E)`$, where
$`G_t`$ denotes their union, the conditional entropy refers to the
event, and $`h`$ is binary entropy.

Use the [abundance infimum and universal law](random-families.md)
$`c,\beta`$. Choose an integer $`k\ge t`$ and $`0<\delta,\lambda,\tau<1`$. Put
```math
u=\frac{(a+\lambda+\tau-c)_+}{a+\lambda+\tau},
 \quad b_k=\frac{(k)_t}{k^t},\qquad
 m_1(\delta)=0,\quad
 m_t(\delta)=\lceil2(t-1)/\delta\rceil(1+m_{t-1}(\delta/2)),
```
where $`(k)_t`$ is the falling factorial. Then
```math
\begin{aligned}
 &\beta_t(1-u)^t\big[b_k\alpha\Gamma-\delta|S|\log2\big]\\
 &\quad\le uL+(1+1/\lambda)
   \left[D+k^{t-1}H(R)+
      |S|\,\frac{m_t(\delta)\log(k+1)}k+n(\log 2)e^{-2k\tau^2}\right].

 \end{aligned}
\tag{1}
```

## Describing forced ones

Let $`H\subseteq[k]^t`$ be a set of ordered tuples with distinct
entries. Give each vertex a bit so every tuple has at least one
one. By transmitting $`m_t(\delta)`$ entries of $`\{0,\ldots,k\}`$
we can specify a subset of actual ones meeting all but at most
$`\delta k^t`$ tuples. The recipient knows $`H`$. At $`t=1`$ every
listed vertex is a one and no transmission is needed. At every
level we mark only vertices appearing in an input tuple at that level.

Otherwise start with all tuples. While some vertex occurs as
the first entry of more than $`\delta k^{t-1}`$ remaining tuples,
choose the least such vertex $`v`$. If its bit is one, mark it
as a one and remove all tuples containing it. If its bit is
zero, form the set of suffixes of the remaining tuples starting
with $`v`$. This is an instance of the problem at $`t-1`$. Apply
recursion at $`\delta/2`$ to mark vertices with bit one meeting all
but $`(\delta/2)k^{t-1}`$ of those suffixes. Remove all tuples
containing any newly marked vertex. Each vertex lies in at most
$`(t-1)k^{t-2}`$ suffixes, so this step marks more than
$`\delta k/[2(t-1)]`$ new vertices.

Consequently at most $`2(t-1)/\delta`$ steps encounter a zero.
Each step marks at least one new vertex, hence there are at most
$`k`$ steps. It suffices to transmit the step numbers encountering
zero and the recursive messages for these steps, padding unused
slots with zeros. This gives the stated length. At termination
summing the bounds by first entry gives at most $`\delta k^t`$
remaining tuples.

## The sample and its conditional laws

Draw $`k`$ independent rows $`X^1,\ldots,X^k`$. Record $`R`$ on every
ordered tuple of $`t`$ distinct indices. For each $`i\in S`$ let
$`H_i`$ consist of the tuples for which $`R`$ is an actual pattern
with bit one at $`i`$. Apply the preceding encoding to $`H_i`$ with
the $`k`$ actual bits of the rows at $`i`$. The full record $`M`$ of
patterns and messages satisfies
```math
H(M)\le k^t H(R)+|S|m_t(\delta)\log(k+1).
```
In particular on a tuple with an actual pattern, all its zero
bits force zeros in all participating rows. With at most
$`\delta k^t`$ exceptions per label, all its one bits force ones
in at least one participating row. These conclusions apply to
every tuple of rows chosen separately from the respective
conditional supports given $`M`$.

For each $`i\in V`$ write
```math
p_i(M)=k^{-1}\sum_j\Pr(i\in X^j\mid M).
```
Erase simultaneously from every row the labels with
$`p_i(M)>a+\tau`$. Each label is erased with probability at most
$`e^{-2k\tau^2}`$, by Jensen applied to the exponential of the
conditional mean of the empirical frequency and the independent
bounded summand estimate. For a fixed record use $`\pi`$ for this
projection. Let $`\rho_j`$ be the conditional law of the projected
$`j`$th row. By the entropy chain rule and subadditivity,
```math
L-\mathbb E\, k^{-1}\sum_j H(\rho_j)
 \le D+H(M)/k+n(\log2)e^{-2k\tau^2}.                        \tag{2}
```
Indeed the joint conditional entropy before erasure is at least
$`kH(X)-H(M)`$, and each erased label costs at most $`\log2`$
per row. We do not require conditional independence given $`M`$.

## Comparing the union counts

At fixed $`M`$ let $`B_j\subseteq\pi F`$ consist of all projected rows
agreeing with the bits forced for row $`j`$ on surviving labels.
This is a nonempty union-closed family containing the support of
$`\rho_j`$. Apply the [negative-cylinder estimate (15)](equal-readings.md#large-upper-sets-for-laws-of-nearly-full-entropy)
on $`B_j`$ with tolerance $`\lambda`$. It gives a random nonempty
union-closed subfamily with mean frequencies at most those of
$`\rho_j`$ plus $`\lambda`$ and mean log size at least
```math
H(\rho_j)-(\log |B_j|-H(\rho_j))/\lambda
 \ge L-(1+1/\lambda)(L-H(\rho_j)).
```
Choose $`j`$ uniformly, use this random family, and mix in the
singleton family of the empty row with probability $`u`$.
The mean frequencies are at most $`c`$, so the universal inequality
applies separately at each record.

In any number of independent draws the union count is at most
$`e^L`$, by containment in $`\pi F`$ unless all draws are added empty
symbols, when the count is one. In $`t`$ independent draws consider
the case when no added empty symbol occurs, of probability $`(1-u)^t`$.
If the indices are distinct and have an actual pattern in the record,
the log count on surviving labels off $`S`$ is at most $`L-\Gamma`$.
On the surviving labels in $`S`$ the log count is at most $`\log2`$
times the number of exceptional bits of that tuple. Averaging over
the indices and the record, the probability of distinct indices
with an actual pattern is $`b_k\alpha`$, and the mean number of
exceptional bits counted on this event, taking zero off it, is at
most $`\delta|S|`$. Thus the mean gain over the trivial log count
bound is at least $`(1-u)^t(b_k\alpha\Gamma-\delta|S|\log 2)`$.
Compare the $`\beta`$-average to the input log size, use (2), and
substitute the entropy bound on $`M`$. This proves (1).

## An explicit bound for two rows

For example, suppose $`t=2`$, $`n\le KL`$ with $`K\ge1`$,
$`\Gamma\ge\gamma L`$ with $`0<\gamma\le1`$ and $`\alpha>0`$.
Set $`w=\alpha\gamma`$. Then
```math
a\le c+w/100,\quad D\le w^2 L/2000
 \quad\Longrightarrow\quad
 H(R)\ge\frac{w^5 L}{2^{33}K^2\log(2K/w)}.                   \tag{3}
```
In particular, taking $`E`$ to be the event that the union is
within distance $`r`$ of one of $`M`$ prescribed patterns on $`S`$,
the quantity
```math
h(\alpha)+\alpha\left[\log M+
             \log\sum_{\ell=0}^r \binom{|S|}{\ell}\right]
```
is at least the right side of (3).

Indeed take
```math
\lambda=\tau=w/100,\quad \delta=w/(10K),\quad
 z=\log(2K/w),\qquad k=\lceil 2^{22}K^2 w^{-3}z\rceil.
```
The [two-fifths bound](pair-frequency.md) and the mean bound
give $`c\ge2/5`$ and $`\beta_2\ge3-1/c\ge1/2`$. Thus
$`u\le3w/40`$, $`b_k\ge9/10`$, and the left side of (1) is at least
$`(1/2)(37/40)^2(4/5)wL`$. Subtracting $`uL`$ and dividing by
$`1+1/\lambda\le101/w`$ leaves at least $`w^2L/400`$.
Also $`m_2(\delta)\le21K/w`$ and $`\log(k+1)\le30z`$,
using $`k+1\le2^{23}K^2 w^{-3}z`$, $`z\ge\log2`$ and $`\log z\le z`$.
Hence the message cost divided by $`k`$ is at most
$`630w^2L/2^{22}<w^2L/2000`$. The erasure term is bounded by
$`KL e^{-12z}\le w^2L/2000`$, since $`2k\tau^2\ge12z`$.
It follows that $`kH(R)\ge w^2L/1000`$.
Use $`k\le2^{23} K^2 w^{-3} z`$ to finish.


---

[References](../references.md) · [Reproducible certificates](../code/README.md)
