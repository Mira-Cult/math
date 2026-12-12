# A bound uniform in the number of labels

[Back to the collection overview](../README.md)


Assume the [abundance infimum](nonattainment.md) is $`c<1/2`$.
Let $`F`$ be union-closed on $`V`$, $`L=\log |F|>0`$, and $`X`$ have
any law on $`F`$ of maximum marginal $`a`$ and entropy $`L-D`$.
All logarithms are natural. Fix $`0<\theta<1/2`$ and an integer
$`t\ge2`$ of positive mass $`\beta_t`$ in the
[universal distribution](random-families.md), in particular $`t=2`$.

Take $`S\subseteq V`$, let $`\Gamma=L-\log|\{x\setminus S:x\in F\}|`$,
and fix $`M\ge1`$ target patterns on $`S`$. Let $`\alpha`$ be the
probability that the union of $`t`$ independent rows restricted to
$`S`$ differs from some target on at most $`r`$ labels.
Then with $`v=r+\log(2M)`$,
```math
\boxed{\displaystyle \alpha\,\frac{\Gamma}{L}
 \le C_{c,t,\beta_t,\theta}\left((a-c)_++\sqrt{D/L}
       +\frac1{[\log(e+L/v)]^\theta}\right).}                 \tag{1}
```
In particular for two rows of a uniform law, the probability of
covering all but $`r`$ of the labels is
$`O_{c,\theta}\big(a-c+[\log(e+L/(r+1))]^{-\theta}\big)`$.

We use [compression](compression.md) keeping its component laws
separate, and then the [finite pattern bound](finite-pattern.md)
with a final sample of those components.

## Rates in the compression argument

Keep the notation $`A,Y,F_A,\rho_A,H_*,K_j,d,\Psi`$ and the
positive coefficient $`\gamma`$ from [the refinement estimates](compression.md#tracking-possible-unions).
In particular a state has a mixture of rows $`Y`$ on the original
ground, a component label $`A`$, conditional law $`\rho_A`$ on a
union-closed $`F_A\subseteq F`$, and
```math
H_*=H(Y\mid A),\qquad
 K_j=\mathbb E\log |F_{A_1}\vee\cdots\vee F_{A_j}|,\qquad
 d=K_1-H_*,\qquad \Psi=\sum_{j\ge2}\beta_j K_j-H_*.
```

Fix a sufficiently large stopping parameter $`B_0`$, and put
```math
s=(a-c)_++\sqrt{D/L}+B_0^{-\theta}.
```
Suppose $`s`$ is sufficiently small depending on $`c,\theta`$.
Choose fixed exponents
```math
2\theta\lt f\lt b\lt h<1.
```
At a stage with parameter $`x>B_0`$, use sample size
$`\lceil x^f\rceil`$, flagging increment $`x^{-\theta}`$, mark
threshold $`e^{-x^h}`$, entropy threshold $`x^b`$ and logarithmic
penalty $`4\log x`$. Use $`m`$ greedy refinements for a fixed
integer $`m`$ with $`m(h-b)>5`$, then one refinement using all remaining
marks. Replace $`x`$ by $`x^{(1+h)/2}`$ for the next stage. These
changes have the following effects.

* The bound for the retained label count in (8) of the compression
  proof is now $`m\lceil x^f\rceil C_0xL e^{x^h}`$, at most
  $`e^{x^{(1+h)/2}}L`$ for large $`x`$. For each fixed $`u>0`$ the
  sum of $`x^{-u}`$ is $`O_{u,h}(B_0^{-u})`$. Thus the cumulative
  increase in the marginal cap is $`O(B_0^{-\theta})`$ and the
  same flagging argument applies. In the entropy cost (9) there
  the exponential factor is at most
  $`\exp(-x^{f-2\theta}/2)`$, so the cost is $`O(x^{-2}L)`$
  per stage, with constants allowed to depend on our fixed exponents.
* Write $`P`$ for the current record, $`M_0`$ for the mean size of
  the selected marks and $`h_R`$ for their conditional entropy
  as in the compression proof. At a greedy refinement
  $`h_R\ge x^b M_0`$ by the selection rule. Thus terms in the last
  line of (3) there proportional to
  $`(\lceil x^f\rceil+4\log x+1)M_0`$ are absorbed into
  $`\gamma h_R/2`$ since $`f<b`$. At the last refinement
  $`\mathbb E M_0=O(x^{-4}L)`$, by iterating (7) there $`m`$ times
  with factor $`x^{b-h}`$ and starting with at most $`C_0 xL`$ marks.
* In the second line of (3) the total error per stage is
  $`O(x^{-2\theta}L)`$ since $`M_0\le x^{-b}L`$ at a greedy step.
  For the last line the remaining error is $`O(x^{-\theta}L)`$
  since $`f/2>\theta`$. In the first line the term proportional
  to sample size times $`M_0`$ is at most $`h_R`$ at a greedy
  refinement, with expected cost $`O(x^{-2}L)`$ at the last one.

Let $`T`$ be the sum of the expectations of $`h_R`$. In the final
state let $`J`$ be the retained labels, $`g=H(Y\mid A,Y\cap J)`$.
The reconstruction argument and the three estimates above give
```math
\begin{aligned}
 |J|&\le e^{B_0} L,\qquad
 \max_{i\in J}\Pr(i\in Y)\le c+O(s),\\
 \mathbb E(d+g)&=O(s^2 L),\\
 \mathbb E H_*&\ge L-2T-O(s^2 L),\\
 \mathbb E\Psi&\le -\gamma T/2+O(sL).
 \end{aligned}                                               \tag{2}
```
The conditional probabilities in the first line refer to each
realized state. Apply [the last step of compression](compression.md#one-application-of-the-universal-inequality)
with negative-cylinder tolerance $`s`$ and added empty symbol of
probability $`O(s)`$. It gives $`\mathbb E\Psi\ge-O(sL)`$ since
$`\mathbb E(d+g)/s=O(sL)`$. Consequently
```math
T=O(sL),\qquad L-\mathbb E H_*=O(sL).                      \tag{3}
```
Also the expected probability of the original event in a product
of $`t`$ independent rows from the final mixture is at least
$`\alpha-O_t(B_0^{-f})`$, by the distinct-index calculation in
[the event preservation argument](small-balls.md#keeping-a-positive-probability-event).

## A last sample with component labels retained

Fix the final state. Use the projected event that the union on
$`W=J\cap S`$ is within radius $`r`$ of some projected target.
Its probability $`\alpha'`$ under the product of the projected
mixtures satisfies $`\mathbb E\alpha'\ge\alpha-O_t(B_0^{-f})`$.
Record this union pattern on $`W`$ on success, and a separate
symbol otherwise, writing $`R`$ for this record.

Repeat the proof of [the finite estimate (1)](finite-pattern.md)
on $`J`$, with parameters $`k,\delta`$ to be chosen and both
tolerances equal to $`s`$. Put
```math
Q=k^{t-1}H(R)+|J|\frac{m_t(\delta)\log(k+1)}{k}
                   +|J|(\log 2)e^{-2ks^2}.
```
In addition to its record of the $`k`$ samples, keep the $`k`$
component labels. Erase labels with conditional mean frequency
over the $`k`$ rows above the marginal cap on $`J`$ plus $`s`$.
As in that proof the conditional mean is the posterior average
of an empirical mean, so the same erasure estimate applies.

Let $`\xi_j`$ be the resulting conditional law of row $`j`$ after
erasure. Its family $`B_j`$ is the projection of $`F_{A_j}`$ with
all surviving forced bits imposed. Before recording anything
except the component labels, the mean joint entropy of the $`k`$
projected rows is $`k(H_*-g)`$ by conditional independence.
Therefore
```math
\begin{aligned}
 \mathbb E\, k^{-1}\sum_j H(\xi_j)&\ge H_*-g-Q,\\
 \mathbb E\, k^{-1}\sum_j\big[\log|B_j|-H(\xi_j)\big]
     &\le d+g+Q.
 \end{aligned}                                               \tag{4}
```
The second line uses $`\log|B_j|\le\log|F_{A_j}|`$ and the
definition of $`d`$. These expectations are at the fixed state.

The added empty symbol now has probability $`u=O(s)`$, taken
common to all states by the first line of (2). The mean log
input count after the negative-cylinder step and this addition
is at least
```math
H_*-g-Q-(d+g+Q)/s-uL
```
by (4). All output counts are at most $`e^L`$, and outside $`W`$
on the surviving labels the counts are at most $`e^{L-\Gamma}`$
since the corresponding original labels lie outside $`S`$.
Consequently the same comparison at $`t`$ as in the finite proof
gives
```math
\beta_t(1-u)^t
 \big[b_k\alpha'\Gamma-\delta|J|\log2\big]
 \le L-H_*+g+Q+(d+g+Q)/s+uL,                               \tag{5}
```
where $`b_k=(k)_t/k^t`$. It is important here to divide $`d+g`$,
not the total entropy loss in (3), by $`s`$.

## Choosing the parameters

It suffices to take $`L/v`$ large, since otherwise (1) is immediate
by increasing its constant. Choose
```math
B_0=\frac{\log(L/v)}{10(t+1)^2},\qquad
 \delta=e^{-2B_0},\qquad k=\lceil e^{(2t+2)B_0}\rceil .
```
Assume $`s`$ is sufficiently small, again increasing the constant
otherwise. We have $`\delta|J|\le e^{-B_0}L`$ and
$`m_t(\delta)=O_t(e^{2(t-1)B_0})`$ by its recurrence. Hence the
last two terms in $`Q`$ are $`O_t(s^2 L)`$. For the first, the
volume bound for a Hamming ball gives
```math
H(R)\le \log(2M)+r\log(e^{B_0+1}L/r)
 \le v[2+B_0+\log(L/v)]
```
with the zero term interpreted by continuity. Indeed $`r\le v\le L`$,
and one may embed the patterns in a cube of dimension
$`\lfloor e^{B_0}L\rfloor`$. Our choice of $`B_0`$ gives
$`k^{t-1}H(R)=O_t(e^{-B_0}L)`$, so $`Q=O_t(s^2 L)`$ uniformly
over the final states. Average (5), use (2), (3) and the event
probability bound. Since $`b_k`$ and $`(1-u)^t`$ are bounded below
and $`\Gamma\le L`$, we obtain $`\alpha\Gamma=O_{c,t,\beta_t,\theta}(sL)`$,
as claimed in (1).

For $`1\le t'\le t`$ and a union of $`t'`$ rows, raising the success
probability to the power $`t-t'+1`$ gives the same bound with a
possibly larger constant. Indeed, [testing with common initial rows](small-balls.md#a-partition-with-small-rectangle-discrepancies)
gives a lower bound by that power on the success probability for
$`t`$ rows with radius $`(t-t'+1)r`$ and $`M^{t-t'+1}`$ targets.


---

[References](../references.md) · [Reproducible certificates](../code/README.md)
