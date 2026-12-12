# An obstruction to the sharp entropy profile by causal unions

[Back to the collection overview](../README.md)


We consider a possible route to Frankl's union-closed sets conjecture.
All logarithms and entropies are in bits, and $`h`$ denotes binary
entropy. If a random set $`X`$ belongs to a union-closed family
$`\mathcal F`$ and has all inclusion probabilities at most $`r<1/2`$,
one can try to couple several copies so their union $`U`$ satisfies
```math
H(U)\ge H(X)/h(r).                                          \tag{1}
```
This would give $`H(X)\le h(r)\log|\mathcal F|`$, as in the
[sharp sparse bound](sparse-tenth.md). We give an obstruction to
(1) for arbitrary input laws, even allowing a choice of coordinate
order and an unbounded number of copies. It concerns the entropy
of the union itself.

For a fixed order, a coupling of $`n`$ copies is **causal** if,
given the joint past of all the copies, the next bit of each copy
has the law prescribed by its own past. Their joint update may
depend arbitrarily on the joint past. More generally, in an
**adaptive order** the next position is a deterministic function
of the union bits already seen, choosing an unread position each
time. The same causal rule uses the individual conditional law
on the positions actually read.

**Theorem.** Let $`0<r<1/2`$ satisfy
```math
a:=\frac{\log(1/r)}{h(r)}<2.                               \tag{2}
```
There is $`\xi>0`$ and, for arbitrarily large $`N`$, a law $`X`$ on
subsets of $`[N]`$ with every inclusion probability equal to $`r`$,
such that the following hold.

* For **every order**, including adaptive orders as above, every
  finite $`n\ge1`$, and every causal coupling of $`n`$ copies in that
  order,
  $`H(U)\le H(X)/h(r)-\xi N`$.
* A mixture of causal couplings of two copies using different
  orders gives $`H(U)\ge H(X)/h(r)+\xi N`$, with the random choice
  of order hidden in the output entropy.

Condition (2) holds on $`[3/10,1/2)`$, since $`a`$ decreases and
$`a(3/10)<2`$ is equivalent to $`7^7<3^2\,10^5`$. Also (2) implies
$`r>1/4`$, by $`h(r)\le1`$. Thus in the first assertion the order may
be optimized for the input law. In the second it is sampled before
generating the copies. Any such mixture attaining (1) on these examples
must spend at least $`\xi N`$ bits of entropy on the hidden choice,
by conditioning on that choice in the first assertion.
The theorem does not disprove the
sharp entropy profile for laws on a union-closed family. The
[final section](#strict-entropy-increase) distinguishes the question
of strict entropy increase in [Peng26](../references.md), Theorem 9.1.

## Label sets

The law will use an auxiliary label $`Z`$, uniform on $`[M]`$. With
each label $`z`$ we associate a set $`C_z`$ of positions forced to one
in a row with that label. The other positions are independent given
the label. We will arrange that after any small fixed proportion of
the bits are read, the posterior label of each row is still likely
to explain some of its ones as forced positions. A truncation in
the construction bounds the effect of exceptional labels.

Choose a sufficiently small $`\epsilon>0`$ with
```math
2(1-2\epsilon)(1-\epsilon)>a+4\epsilon,
 \qquad 1+4\epsilon\lt a.
```
This is possible since $`1<a<2`$. Fix $`0<p<2-1/(2r)`$.
We next choose small constants $`\eta,\alpha,\delta>0`$, in that order.
Put
```math
M=\lceil 2^{\eta\delta N}\rceil,\quad
 d=\lfloor\alpha N\rfloor,\quad
 s=\lceil 2/\delta\rceil,\qquad
 F(j)=1-(1-\delta)^j .
```
All limits below take $`N\to\infty`$ with the constants fixed.

Choose the $`C_z`$ independently, using independent Bernoulli bits
of mean $`\delta`$ within each set. Write
```math
\delta_i=\frac1M\big|\{z:i\in C_z\}\big|,\qquad
 t_i=\frac{r-\delta_i}{1-\delta_i}.
```
Conditional on $`Z=z`$, set the bits of $`X`$ in $`C_z`$ to one and
sample all others independently with their respective means $`t_i`$.
This gives the required marginals if $`0\le\delta_i<r`$. We now show
that, for all sufficiently large $`N`$, the label sets can be chosen
with the following properties.

1. $`|\delta_i-\delta|\le N^{-2}`$ for all $`i`$.
2. For any $`j`$ distinct labels with $`1\le j\le s+1`$ their sets
   have union of size at least $`(1-\epsilon)N F(j)`$.
3. For any $`S\subseteq[N]`$ of size $`d`$, write $`x=X\cap S`$.
   Call a label good for $`S`$ if
   $`|C_z\cap S|\le 2\delta d/r`$. Let
   $`b_S(x)=\Pr(Z\text{ is not good}\mid X\cap S=x)`$.
   Uniformly in $`S`$, $`\mathbb E b_S(X\cap S)=o(1)`$, and the law of
   $`X\cap S`$ differs by $`o(1)`$ in total variation from the Bernoulli
   product law of mean $`r`$. For every $`D\subseteq x\subseteq S`$,
   ```math
   \Pr(Z\text{ is good},\ C_Z\cap D\ne\varnothing\mid X\cap S=x)
   =(1-b_S(x))\left[1-(1-\delta/r)^{|D|}+o(1)\right].       \tag{3}
   ```
   The error is uniform over all these choices.

4. Let $`P\subseteq[N]`$ be a random set of positions, chosen
   independently of the row and label with independent inclusion
   probabilities $`p`$. With probability $`1-o(1)`$, $`Z`$ is the unique
   label $`z`$ satisfying $`C_z\cap P\subseteq X\cap P`$.

For the first property use the variance bound $`1/M`$ and a union
bound. For the second take $`\delta<1/4`$. We have
$`j\delta\le3`$ when $`j\le s+1`$, and
```math
F(j)\ge 1-\exp(-\delta j)\ge \delta j/4.
```
For any $`j`$ distinct labels the union size is binomial with mean
$`N F(j)`$. The probability of falling below the required size is
at most $`\exp(-\epsilon^2 N F(j)/2)`$. Indeed apply Markov's
inequality to the exponential of $`-\epsilon`$ times the size, using
$`\exp(-\epsilon)\le 1-\epsilon+\epsilon^2/2`$.
The bound summed over the at most $`M^j`$ choices and $`1\le j\le s+1`$
tends to zero if $`\eta`$ is sufficiently small depending on
$`\epsilon`$. Require also $`\eta<\min(\epsilon/8,\epsilon h(r)/2)`$.

For the remaining properties temporarily use the probability
$`t=(r-\delta)/(1-\delta)`$ in place of every $`t_i`$. Require
$`t>1/4`$, $`p<2-1/(2t)`$ and $`t\ge r/2`$ by taking $`\delta`$
sufficiently small.

Consider the fourth property first. Given the index $`Z`$ and
averaging also over the choice of label sets, $`X`$ now has independent
bits of mean $`r`$. Another label's set is independent of $`X`$ and
$`P`$. Thus the probability of any other consistent label is at most
```math
(M-1)(1-p\delta(1-r))^N,
```
by a union bound. Require $`\eta<p(1-r)/2`$ so this tends to zero
exponentially. By Markov's inequality, with probability tending to
one over the label sets, the conditional failure probability for the
fourth property is $`o(1)`$.

For the third property, for fixed $`S,x`$ let $`L_z(x)`$ be the
likelihood ratio of the observed pattern $`x`$ given label $`z`$ to
the probability under the product law on $`S`$ of mean $`r`$. Thus
```math
L_z(x)=1_{C_z\cap S\subseteq x}\ t^{-|C_z\cap S|}
           (t/r)^{|x|}\big((1-t)/(1-r)\big)^{d-|x|}.
```
Its expectation over the random choice of $`C_z`$ is one. Under the
law of $`C_z`$ tilted by $`L_z(x)`$, the forced positions in $`S`$ are
independent on $`x`$ with probability $`\delta/r`$, and absent off
$`x`$. This follows directly by Bayes' rule, one bit at a time.
Consequently
```math
\begin{aligned}
 \mathbb E[L_z(x)1_{z\text{ good}}]&=1+o(1),\\
 \mathbb E[L_z(x)1_{z\text{ good}}1_{C_z\cap D\ne\varnothing}]
   &=1-(1-\delta/r)^{|D|}+o(1).
 \end{aligned}
\tag{4}
```
Indeed the probability of a label failing the cutoff under this
tilt is $`o(1)`$ uniformly by Chebyshev's inequality.

Both variables in (4) lie in $`[0,2^{A\delta d}]`$, where
$`A=(2/r)\log(2/r)+3`$ suffices since $`(1-t)/(1-r)=1/(1-\delta)`$.
Choose $`\alpha<\eta/(4A)`$. Then with probability tending to one
their averages over all labels differ from their expectations by
at most $`1/N`$ simultaneously for all $`S,x,D`$. For detail, the
probability of such a deviation for one choice is at most
```math
2\exp\left(-\frac{M}{4 N^2\,2^{2A\delta d}}\right),
```
which suffices by a union bound over at most $`2\cdot4^N`$ tests.
To see the deviation inequality, scale the variables to $`[0,1]`$.
For a centered scaled variable $`W`$, $`\mathbb E\exp(uW)\le
\exp(u^2)`$ for $`|u|\le1`$ by the exponential series and $`|W|\le1`$.
Apply Markov's inequality to the sum with $`|u|`$ half the scaled
deviation in the average, with each sign.

Choose label sets for which all these bounds and the first two
properties hold. Now replace $`t`$ by the actual probabilities
$`t_i=t+O(N^{-2})`$. Each nonzero likelihood changes by a factor
$`1+O(1/N)`$, uniformly, even for entire rows. This preserves the fourth property,
and (4) still holds for the empirical
averages of the actual likelihoods. The first average says that
the probability of the pattern together with a good label equals
$`1+o(1)`$ times its product probability. Summing gives the asserted
bound on the mass of other labels and the total variation estimate.
Taking the ratio of the two averages proves (3), including the
factor $`1-b_S(x)`$. In particular every pattern has positive mass.

## Entropy of one copy and a hidden choice of order

Conditioning on $`Z`$ gives
```math
H(X\mid Z)=\sum_i(1-\delta_i)h(t_i),\qquad
 H(X\mid Z)\le H(X)\le H(X\mid Z)+\log M.
```
The function $`h(r)-(1-v)h((r-v)/(1-v))`$ vanishes at zero and has
derivative $`\log(1/r)=a h(r)`$ there. Hence, for $`\delta`$
sufficiently small and $`N`$ large,
```math
N-(a+\epsilon)\delta N\le H(X)/h(r)
    \le N-(a-2\epsilon)\delta N .                           \tag{5}
```
Here we used the bound on $`\eta`$ and the first label property.

Sample $`P`$ as in the fourth property. Read its positions first,
then all others, in each case in index order. Couple the two rows
identically on $`P`$. If no unique label is identified, continue
identically to the end. Otherwise the common observations determine
the same label $`z`$ for both rows. The remaining bits in $`C_z`$ are
ones and the other remaining bits are conditionally independent
within each row, with means $`t_i`$. At each such position $`i`$ couple
the two bits to have union probability
```math
u_i=\frac{1/2-p t_i}{1-p}.
```
This is possible since $`t_i\le u_i\le2t_i`$, using
$`p<2-1/(2t_i)`$ for large $`N`$. Use mass $`2t_i-u_i`$ on $`11`$,
$`u_i-t_i`$ on each mixed pair and $`1-u_i`$ on $`00`$, independently
over these positions. For each fixed $`P`$ this is a causal coupling
in the indicated order.

Compare to an ideal experiment. First sample a common label and the
independent set $`P`$, make the same identical observations on $`P`$
under this label, and use the indicated updates off $`P`$ even if
the observations do not identify the label. This changes the output
law by $`o(1)`$ in total variation by the fourth property, since the
experiments can agree whenever the label is identified. The output
entropy changes by $`o(N)`$, by recording a disagreement indicator and
using at most $`N`$ bits when the two outputs differ.

In the ideal experiment, given the label alone, the union has
independent fair bits at all unforced positions. Indeed the flags
for membership in $`P`$ are independent and
$`p t_i+(1-p)u_i=1/2`$. Thus the actual output has entropy at least
```math
N-\sum_i\delta_i-o(N)=N-\delta N-o(N).
```
This and (5) prove the second assertion with $`\xi=\epsilon\delta`$.

## Why a causal coupling needs several labels

First fix a nonadaptive order and any finite number $`n`$ of copies.
Let $`S`$ consist of the first $`d`$ positions, let $`x_l`$ be the pattern of copy $`l`$
there, and write $`y=\bigcup_l x_l`$. Suppose that
```math
H(U)\ge N-(a+2\epsilon)\delta N.                            \tag{6}
```
Fix $`r<b_0<b<1/2`$. With probability at least $`1-\epsilon-o(1)`$
the joint history satisfies
```math
|y|\ge bd,\qquad |x_1|\le b_0d .                           \tag{7}
```
Indeed the second assertion holds with probability $`1-o(1)`$ by
the third label property. For the first, there are at most
$`2^{d h(b)}`$ strings of weight below $`bd`$, by summing their
Bernoulli product probabilities at mean $`b`$, each at least
$`2^{-d h(b)}`$. Recording whether the event of low weight occurs
and bounding entropy on each part by log size shows that its
probability is at most
```math
\frac{1+(a+2\epsilon)\delta N}{d(1-h(b))}.
```
Choose $`\delta`$ sufficiently small after $`\alpha`$ so its limit
is below $`\epsilon`$.

After generating the coupled rows, extend them by drawing a label
for each from its conditional law given that entire row. Each row
then contains its label set. Given the joint history on $`S`$, the
posterior label law of copy $`l`$ is exactly the posterior given
$`x_l`$ alone. Indeed causality implies that the conditional law of
its remaining row given the joint history is the usual one given
$`x_l`$, by iterating the one-step condition. No independence of the
posterior labels is assumed.

On a joint history satisfying (7), start with row 1 and greedily
choose additional rows whose patterns add a previously unseen one,
until $`s`$ additions have been made or the patterns cover $`y`$.
Use a fixed tie rule. We will retain at most $`s+1`$ labels from
these rows. Write $`J`$ for the number of distinct retained labels.
Off (7) retain no labels. We claim that, conditionally on each
history satisfying (7),
```math
\mathbb E[F(J)\mid\text{history}]
 \ge 2\delta-\delta^2-\delta b_S(x_1)-o(1).                 \tag{8}
```
All errors are uniform in the number of copies and the order.

If fewer than $`s`$ additions were needed, one of the added patterns
$`x_l`$ has $`|x_l\setminus x_1|\ge (b-b_0)d/s`$. Retain its label
and the first label. By (3), with $`D=x_l\setminus x_1`$, except
with conditional probability $`o(1)`$ the added label is either not
good or has a forced position in $`D`$. In the latter case it differs
from the first label, since row 1 is zero on $`D`$. In the former
case it differs whenever the first label is good. Hence the
conditional probability of distinct labels is at least
$`1-b_S(x_1)-o(1)`$, proving (8) by $`F(1)=\delta`$,
$`F(2)=2\delta-\delta^2`$.

If $`s`$ additions were made retain all $`s+1`$ labels. Write $`I`$ for
the indicator that the first label is good, $`B`$ for the indicator
that some added label is not good, and $`T`$ for the number of
additions with a good label forcing a one in a position unseen
by all earlier chosen patterns. Every such label differs from
every earlier chosen label, so $`J\ge I+B+T`$. With
$`w=\max_l b_S(x_l)`$ over the additions, the conditional expectations
satisfy
```math
\mathbb E I=1-b_S(x_1),\qquad \mathbb E B\ge w,\qquad
 \mathbb E T\ge s(1-w)(\delta/r-o(1))
```
by (3) on the nonempty new positions of each addition. By the
identity for $`F`$ and its concavity on $`[0,\infty)`$,
```math
F(I+B+T)\ge \delta I+(1-\delta)\delta B
             +(1-\delta)^2 F(s)T/s.
```
Since $`F(s)\ge1-\exp(-2)`$ and $`\delta<1/4`$, we have
$`(1-\delta)F(s)>r`$. Taking expectations gives (8) also in this
case. This is the step that keeps the bound independent of $`n`$.

## Counting the forced positions

Recording $`J`$ and the distinct retained labels costs at most
$`\log(s+2)+\mathbb E J\log M`$ bits of entropy. Given this record
the union includes all their forced positions. By the second label
property and $`F(j)\ge \delta j/4`$ for $`j\le s+1`$,
```math
\begin{aligned}
 H(U)&\le N+\log(s+2)+\mathbb E J\log M
                -(1-\epsilon)N\mathbb E F(J)\\
     &\le N-(1-2\epsilon)N\mathbb E F(J)+o(N),
 \end{aligned}
```
where $`4\eta<\epsilon`$ absorbs the cost of recording the labels.
By (7), (8) and $`\mathbb E b_S(x_1)=o(1)`$,
```math
\mathbb E F(J)\ge (1-\epsilon)(2\delta-\delta^2)-o(1).
```
Take $`\delta`$ small enough that
$`(1-2\epsilon)(1-\epsilon)(2-\delta)>a+3\epsilon`$.
This contradicts (6) for large $`N`$. Together with (5) this proves
the first assertion for fixed orders with $`\xi=\epsilon\delta`$.

## Adaptive orders

The first assertion extends to the indicated adaptive orders.
Here $`S`$ is the random set of positions read by time $`d`$.
The string of union bits in reading order determines the original
union and conversely, by following the order rule. Thus the counting
bound for $`|y|`$ used in (7) still follows from (6).

Given any joint history, the remaining row of each copy still has
its prescribed law given its own values on the positions read.
This follows by backward induction on the number of unread bits.
The next index is fixed at the given history. After its update use
the induction assertion, then average over the next bit of the
individual copy, which has the prescribed conditional law. This
also establishes the posterior formula when labels are drawn
afterwards as before.

It remains to justify the two estimates involving the first copy
for random $`S`$. At each of the first $`d`$ steps replace the law
of the first bit in the joint update by a fresh Bernoulli bit of
mean $`r`$, retaining the conditional law of all the other bits
given it and the past. Both outcomes for the first bit always
have positive probability at these steps, since every pattern
on every $`d`$ positions has positive probability. The ratio of
the original to the modified probability of each joint history
at time $`d`$ is
```math
\frac{\Pr(X\cap S=x_1)}{r^{|x_1|}(1-r)^{d-|x_1|}},
```
where $`S,x_1`$ in the numerator are evaluated as the fixed values
of that history. Indeed the product of the one-bit likelihood
ratios telescopes along the positions actually chosen.

The first empirical estimate in (4) for the actual likelihoods
says that this ratio times $`1-b_S(x_1)`$ is $`1+o(1)`$ uniformly.
Consequently under the original law $`\mathbb E b_S(x_1)=o(1)`$,
and the original and modified history laws differ by $`o(1)`$ in
total variation. In the modified law $`|x_1|`$ is binomial of mean
$`rd`$, giving the remaining estimate in (7). All subsequent bounds
are pointwise given the history or use just these estimates, which
proves the extension.

## Strict entropy increase

For completeness, consider the question of obtaining just
$`H(U)>H(X)`$. For any law $`X`$ on a finite ground set, the following
are equivalent.

1. There is a coupling of some finite number of copies whose union
   has entropy strictly greater than $`H(X)`$.
2. There is an order admitting a causal coupling of two copies with
   that property.
3. The support fails to be union-closed, or some two support rows
   $`x\subsetneq y`$ have $`\Pr(X=x)>\Pr(X=y)`$.

Peng's Theorem 9.1 proves that the frequency statement at each
$`0<\theta\le1/2`$ is equivalent to strict entropy increase
under some coupling of two copies for every nonconstant law whose
marginals are strictly below $`\theta`$. Its proof also gives
the per-law obstruction in item 3: an unrestricted two-copy coupling
cannot increase entropy exactly when the support is union-closed and
the weights are nondecreasing under inclusion
([Peng26](../references.md), §9, proof of Theorem 9.1, pp. 14–15).
The additional conclusion here is that the same per-law obstruction
characterizes whether a gain can be achieved causally by two copies
after choosing a suitable order; this is equivalent to a gain from any
finite number of copies.

Clearly 2 implies 1. When 3 fails, write $`\mu`$ for the law of $`X`$.
Every union is in the support and
$`H(U)\le\mathbb E[-\log\mu(U)]\le H(X)`$, by nonnegative relative
entropy and the increasing masses since $`U`$ contains the first copy.
This proves 1 implies 3.

If the support fails to be union-closed, mix the identical and
independent couplings with a small weight $`v>0`$ on independence.
Both couplings follow the causal rule in every order, so their
mixture does as well, by conditioning on the choice. The union
acquires probability proportional to $`v`$ on a new row. Its entropy
contribution of order $`v\log(1/v)`$ dominates the $`O(v)`$ change on
the old support, giving 2.

Otherwise, given 3, choose such a pair $`x\subsetneq y`$ with no
support row strictly between, by taking a decreasing step on a
saturated chain of inclusions. First read all positions outside
$`y\setminus x`$ identically for the two copies. The common pattern
of $`x,y`$ on those positions has precisely these two completions.
Given that pattern let $`w<1/2`$ be the conditional probability of
$`y`$. At the next bit put mass $`w-v`$ on $`11`$, $`v`$ on each mixed
pair and $`1-w-v`$ on $`00`$, with $`0<v<\min(w,1/2-w)`$. Each row is
then determined. On all other patterns continue identically. This
is causal, and the conditional union entropy on the chosen pattern
rises from $`h(w)`$ to $`h(w+v)`$ with no loss elsewhere. This proves 2.


---

[References](../references.md) · [Reproducible certificates](../code/README.md)
