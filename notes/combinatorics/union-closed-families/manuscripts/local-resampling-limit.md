# A limit of local entropy comparisons for resampled pairs

[Back to the collection overview](../README.md)


This note concerns Frankl's union-closed sets conjecture and the
[resampling argument](../paper/paper.pdf). It gives a restriction on
a proof method. The examples are laws on the Boolean cube. They make
no assertion about a counterexample to the union-closed sets conjecture.

## The local comparison

Use omission bits and natural logarithms. Fix a coordinate order and a
distinguished coordinate $`i`$. Let $`X`$ be a random subset, and take two
independent samples $`X^{11},X^{12}`$. Let $`G`$ be their union, so its
omission bits are the products of their bits. In one sample put
```math
P=\Pr(X_i=1\mid X_{\lt i}),\qquad e=H(X_i\mid X_{\lt i}).
```
Here and below $`X_i=1`$ means omission. A signal $`M`$ at $`i`$ is drawn by
an arbitrary finite channel whose inputs are the two forecasts $`P`$ and
the two current bits. There are no other signals. Draw $`X^{21},X^{22}`$
by independently repeating the first pair conditional on $`(G,M)`$.

Write $`F`$ for all four histories, $`S_r=(X^{r1}_i,X^{r2}_i)`$ for the
current bits in pair $`r`$, and $`U_{st}=X^{1s}\cup X^{2t}`$. Put
```math
\begin{aligned}
 L&=\tfrac14\sum_{s,t=1}^2 H(U_{st,i}\mid U_{st,\lt i}),\\
 R&=4e+2H(M\mid X^{11},X^{12})-H(M\mid G)-H(S_1,S_2,M\mid F).
 \end{aligned}\qquad\text{(1)}
```
These local quantities dominate the ones used in the resampling
argument. Indeed conditioning on $`F`$ can only decrease each entropy
in $`L`$, and $`H(M\mid G)\le\log|\mathcal M|`$ for the signal alphabet
$`\mathcal M`$. The symmetry of the signal is immaterial to the average
in (1). For a signal symmetric in the two arms, all four terms are equal.

**Proposition.** Let $`0<q\le q_*=0.59838`$. For every $`\kappa\ge0`$
there is a law $`X`$ on a finite ground set, with omission probability
$`q`$ at every coordinate, and a distinguished coordinate with $`e>0`$,
such that for every signal as above
```math
L+\kappa R<(1+\kappa)e,\qquad H(G_i\mid G_{\lt i})< e.
\qquad\text{(2)}
```
Also, for each given channel on the indicated inputs there is such a law with both
$`L<e`$ and $`R<e`$. In both assertions the only forecasts at $`i`$ are
$`0`$ and $`x=0.643`$.

Thus a local comparison of the form used in the resampling argument,
oblivious to the signals elsewhere, cannot give a contradiction at
omission probability $`0.59838`$ (membership probability $`0.40162`$),
or at any smaller positive omission probability. A comparison across coordinates could
use additional information. The proposition concerns a single
coordinate and does not give an upper bound on the sum of the local
gains.

## Relation to other entropy-method ceilings

Moffat's Theorem 3.1 gives a different, single-letter ceiling of
$`0.383099\ldots`$ when each allowed coupling class contains product
laws. Chen and Zhang report a bound above $`0.38318`$ by using
constraints across coordinates, so that ceiling does not apply to
their argument ([references](../references.md), [Chen--Zhang,
Theorem 1.1 and §1.4](../references.md)). The December 2026
Eriksson and Blue preprints state further ceilings for specified
$`C_3`$ and symmetric-marginal two-copy protocols. These are
protocol-specific barriers; they do not bound $`c_{\rm UC}`$ and
do not cover the multi-coordinate experiment in the accompanying
paper. The present proposition concerns its own single-coordinate
comparison and likewise makes no claim about the total gain across
coordinates.

## Parameters and a finite experiment

Put
```math
\lambda=q/q_*,\quad p=q_*/x,\quad g=x^2,\quad
 a=p^2(1-g),\quad b=(1-p)^2,\quad u=0.84263,\quad e_*=p h(x),
```
where $`h`$ is binary entropy. We have $`a<u<u+b<p^2`$. A parameter
$`v\in[u,u+b]`$ will be chosen later.

Each arm has an eligibility bit $`B`$ with probability $`\lambda`$ of
being one. An eligible arm is active with probability $`p`$, and an
ineligible arm is inactive. Write $`J`$ for the activity bit. Given
these flags, the current omission bit $`Y`$ is Bernoulli with parameter
$`xJ`$. The arms in a pair are independent copies. Denote their
ordered flags by $`I=((B_1,J_1),(B_2,J_2))`$ and their current bits
by $`S=(Y_1,Y_2)`$. Put
```math
D=(B_1+B_2,J_1\mathbin{\mathrm{xor}} J_2),\qquad T=Y_1Y_2.
```
Draw the given signal $`M`$ using forecasts $`xJ_1,xJ_2`$ and bits $`S`$.
Finally draw a bit $`E`$ independently conditional on $`T`$, with
```math
\Pr(E=1\mid T=0)=0,\qquad
 \Pr(E=1\mid T=1)=\frac{p^2-v}{p^2 g}.
```
In the experiment take two conditionally independent copies $`(I_r,S_r)`$
given $`(D,T,M,E)`$. As $`E`$ adds no information given $`T`$, its parameter
does not affect the distribution of $`(I_1,I_2,S_1,S_2)`$.

The class $`D=(2,0)`$ consists of two possible flags, denoted $`A`$
for both active and $`O`$ for both eligible and inactive. Conditional
on both arms being eligible, the masses of $`A,T=0`$ and $`O,T=0`$ are
$`a,b`$. Define $`d`$ by
```math
\Pr(I_1=A,I_2=O,T=0)=\lambda^2 d.
```
By exchangeability the reverse event has equal probability, and
$`0\le d\le b`$. In the class $`D=(2,0),T=0`$, the four joint masses
for $`I_1,I_2`$, before normalization and after division by $`\lambda^2`$,
are $`a-d,d,d,b-d`$. Write $`f(z)=z\log z`$, including $`f(0)=0`$, and
```math
C(d)=f(a-d)+2f(d)+f(b-d)+f(a+b)-2f(a)-2f(b).
```
The contribution of this class to $`I(I_1;I_2\mid D,T)`$ is exactly
$`\lambda^2 C(d)`$. Here $`I(\,;\,\mid\,)`$ denotes mutual information.

The only way $`T`$ can be uncertain given $`(I_1,I_2,E)`$ is when
$`I_1=I_2=A`$ and $`E=0`$. This has probability $`\lambda^2(v-d)`$, and
the part with $`T=0`$ has mass $`\lambda^2(a-d)`$. It follows that
```math
\begin{aligned}
 2H(T\mid I)-H(T\mid I_1,I_2,E)-I(I_1;I_2\mid D,T)
 &\le \lambda^2 R_0(v,d),\\
 R_0(v,d)&=2p^2h(g)-(v-d)h\left(\frac{a-d}{v-d}\right)-C(d).
 \end{aligned}\qquad\text{(3)}
```

The construction below realizes the following bounds as limits of
actual resampling experiments, uniformly over the channel. They are
```math
\begin{aligned}
 e&=\lambda e_*,\\
 R&\le\lambda^2R_0(v,d)+o(1),\\
 L&\le L_0(v,d)+o(1),\qquad
 L_0(v,d)=\left[\lambda^2(v-d)+\tfrac12\lambda p(1-\lambda p)\right]\log 2,\\
 H(G_i\mid G_{\lt i})&\le\lambda^2(p^2+b)\log 2 .
 \end{aligned}\qquad\text{(4)}
```
The reason for the bound on $`L`$ is that a crossed history will
identify whether its two selected arms are both active and whether
$`E=1`$, with error tending to zero. An inactive arm forces the
crossed omission bit to be zero, and $`E=1`$ forces it to be one.
If $`D=(2,0)`$, the remaining event has mass $`\lambda^2(v-d)`$.
If each pair has just one active arm, just one of the four choices
can have two active arms. The mass of this class is
$`2\lambda p(1-\lambda p)`$. In the other classes there are no
active arms. This accounts for the coefficient of $`\log 2`$ in (4).

## Choosing the parameter

First take $`v=u+d`$. Then
```math
\begin{aligned}
 R_0(u+d,d)&=2p^2h(g)-\Phi(d),\\
 \Phi(d)&=f(u)-f(u-a+d)+f(b-d)+2f(d)+f(a+b)-2f(a)-2f(b).
 \end{aligned}
```
For $`0<d<b`$,
```math
\Phi'(d)=\log\frac{d^2}{(u-a+d)(b-d)},\qquad
 \Phi''(d)=\frac2d-\frac1{u-a+d}+\frac1{b-d}>0.
```
The tangent at $`d_0=0.004749`$ gives $`R_0(u+d,d)<0.606444`$ on
$`[0,b]`$. For this test and the other terms in (4), we use
the following rational bounds.
```math
\begin{gathered}
 b<0.005,\qquad e_*>0.6064507,\\
 (u+p(1-p)/2)\log2<0.6064477,\qquad (p^2+b)\log2<0.605,\\
 2p^2h(g)<1.1744894,\qquad \Phi(d_0)>0.5680462,\qquad
 |\Phi'(d_0)|<0.0000841.
 \end{gathered}\qquad\text{(5)}
```
For example these bounds follow by reducing each logarithm to
$`[1,2]`$ by powers of two. At $`z`$ in this interval, $`w=(z-1)/(z+1)`$
gives the bounds
```math
0\le \log z-2\sum_{j=0}^{15}\frac{w^{2j+1}}{2j+1}
 \le \frac{2w^{33}}{33(1-w^2)}.
```
Also
```math
L_0(u+d,d)=\lambda^2 (u+p(1-p)/2)\log2+
 \lambda(1-\lambda)p\log2/2.
```
Thus each of the three upper bounds in (4) has positive slack below $`\lambda e_*`$
before the $`o(1)`$ term. This proves the assertion for a given channel
once (4) is established.

For the uniform assertion set $`Q(v,d)=L_0(v,d)+\kappa\lambda^2 R_0(v,d)`$.
If $`\kappa=0`$ take $`v=u`$. Otherwise $`Q`$ is strictly convex in $`v`$ and
strictly concave in $`d`$. Indeed the part of $`R_0`$ depending on $`v,d`$ is
```math
f(v-a)-f(v-d)-f(b-d)-2f(d).
```
For each fixed $`d`$, the minimizing $`v(d)\in[u,u+b]`$ is unique and
continuous, and for fixed $`v`$ the maximizing $`d(v)\in[0,b]`$ is
unique and continuous. Continuity follows by compactness and uniqueness.
The continuous map $`d\mapsto d(v(d))`$ of $`[0,b]`$ has a fixed point
$`d_*`$. Take $`v_*=v(d_*)`$. For every $`d`$,
```math
Q(v_*,d)\le Q(v_*,d_*)\le Q(u+d_*,d_*)<(1+\kappa)\lambda e_*.
```
This choice is independent of the channel. The construction now needs
only the uniform error bounds in (4).

## Coding symbols with fixed omission probabilities

We give the details because equality of the complete union of the
two pairs is required in the resampling experiment. Every auxiliary
coordinate below also has omission probability $`q`$.

A random symbol with a finite alphabet and probabilities $`\pi_j`$
can be encoded by a random binary word, provided
$`\max_j\pi_j<\min(q/2,1-q)`$. Use one coordinate for each triple of
distinct symbols $`(j,k,l)`$. The omission bit is one at symbols $`j,k`$,
zero at symbol $`l`$ and, for the remaining symbols, independently
Bernoulli with parameter
```math
\frac{q-\pi_j-\pi_k}{1-\pi_j-\pi_k-\pi_l}.
```
The parameter lies in $`[0,1]`$ and the unconditional omission
probability is $`q`$. In the union of two words the omitted coordinates
reveal the unordered pair of symbols, allowing equality. In fact a
symbol $`l`$ is absent from the pair precisely when some omitted
coordinate ends in $`l`$. The same argument decodes one word.
The law of the union word given the symbols depends only on the
unordered pair.

We use two consequences.

* An eligibility flag $`B`$ can be encoded by choosing a symbol in
  the class for that flag. Split the probability mass of each
  possible flag among sufficiently many private symbols to meet
  the preceding condition. Two encoded flags reveal their sum in
  the union, and the law of the union given the flags depends only
  on that sum.
* To encode a bit $`Z`$, use $`n\ge2`$ independent uniform symbols on
  an even alphabet with two equally sized color classes, conditioned
  on the XOR of the $`n`$ colors being $`Z`$. Encode each symbol by the
  preceding word. Choose the alphabet large enough for the symbol probability bound.
  Each single symbol is uniform whatever $`Z`$.
  The union of two such blocks recovers the XOR of the two bits.
  Call the block good if at some position the two symbols differ
  in color. The probability of failure given the bits is at most
  $`2^{1-n}`$. On the good event the distribution of the union given
  the bits depends only on their XOR. Indeed, given all unordered
  symbol pairs, interchanging the symbols at one differing position
  flips both parities and preserves their XOR. This is a bijection
  of equally likely ordered symbol lists. The extra random bits in
  the binary encoding have union law invariant under the same swap.

Use independent coding randomness in all arms and blocks.

## A law on the cube

Choose a positive integer $`n\ge2`$. Generate the single-arm flags
$`B,J`$ and current bit $`Y`$ as above. The history consists of the
eligibility flag code, a parity code for $`J`$, and three independent
vectors of $`n`$ independent Bernoulli$`(q)`$ bits $`W^{(1)},W^{(2)},W^{(3)}`$,
independent of the flags and current bit. At $`i`$ use $`Y`$. Thus $`J`$ is
known from the history and the forecast is $`xJ`$.

The future coordinates are parity codes for signs $`Z^{(j)}_t`$,
$`1\le j\le3`$, $`1\le t\le n`$, identifying signs with bits so that
the XOR corresponds to the product. To specify their laws put
```math
m=\frac{q}{1+q},\qquad c=1-2m\in(0,1).
```
For $`j=1,2`$, write $`w=W^{(j)}_t`$. The conditional mean of
$`Z^{(j)}_t`$ is $`c`$ when $`w=1`$. When $`w=0`$ its mean is given by
```math
\begin{array}{c|rr}
  & J=1 & J=0\\\hline
 j=1 & c & -1\\
 j=2 & -1 & c
 \end{array}\qquad\text{(6)}
```
For the third vector take a private Bernoulli bit $`K`$ independent
of everything generated so far with
```math
\Pr(K=1)=\sqrt{(p^2-v)/(p^2g)}.
```
The conditional mean of $`Z^{(3)}_t`$ is $`K Y(1-W^{(3)}_t)`$.
Conditional on all the flags, vectors, $`Y`$ and $`K`$, the signs are
independent. This finishes the law of $`X`$. It is finite, and the
coding construction ensures the required omission probabilities,
including $`\Pr(Y=1)=\lambda p x=q`$.

For the first pair let $`E=K_1K_2T`$. It has the law specified in the
finite experiment. For each vector position write $`H`$ for the
product of the two $`W`$ bits in the pair and $`V`$ for the product of the
two signs. Use $`\mathcal V`$ for all these $`(H,V)`$ observations. They
are recovered from $`G`$, along with $`D,T`$. Moreover $`D`$ is known
from $`G_{<i}`$ and $`T=0`$ unless $`D=(2,0)`$. This proves the last
inequality of (4).

## What the crossed histories recover

First analyze the experiment that conditions the two independent
returns on
```math
(D,T,M,\mathcal V,E).\qquad\text{(7)}
```
For now retain the flag values in place of their codes. We check below
that the codes and the extra bit $`E`$ in (7) change the relevant entropy
bounds by $`o(1)`$.

At one position of the first or second vector $`H=1`$ has probability
$`q^2`$ and forces both $`W`$ bits to be one. Given $`H=0`$, the
probabilities of $`(1,0),(0,1),(0,0)`$ are $`m,m,c`$. Denote by
$`z_1,z_2`$ the entries of (6) for the two flags $`J_1,J_2`$ in this vector.
Then
```math
\mathbb E(V\mid H=1,I)=c^2,\qquad
 \mathbb E(V\mid H=0,I)=m c(z_1+z_2)+c z_1 z_2=:\delta.
```
For $`z_1=z_2`$ this last expression equals $`c^2`$, both for $`c,c`$
and for $`-1,-1`$. For unequal entries it equals
$`\delta_m=m c^2-(1-m)c`$. Thus the law of $`(H,V)`$ depends only on
the activity XOR. In the third vector $`V`$ is uniform given the
two $`W`$ bits if $`E=0`$, and if $`E=1`$ its mean given them is the
indicator that both are zero. The observations are independent over
positions and vectors given $`(D,E)`$, with no further dependence on
$`(I,S,M,T)`$. In particular $`(I_1,S_1),(I_2,S_2)`$ in (7) have the
joint law in the finite experiment. Conditional on $`(I_1,I_2,E)`$
the four history vectors reveal no further information on
$`(S_1,S_2,M,T)`$.

Now consider a fixed crossed union. At a position of the first or
second vector, given $`H=0`$, $`V=\sigma\in\{-1,1\}`$ and the flags,
the selected arm has omission probability
```math
m\frac{1+\sigma c z}{1+\sigma\delta},
```
where $`z`$ is the entry of (6) for its partner in its original pair.
For the other selected arm let the partner's entry be $`z'`$. Since
the two pairs are independent in (7), averaging their product gives
the omission probability in the crossed history as
```math
q^2+(1-q^2)m^2
 \left[1+\frac{(cz-\delta)(cz'-\delta)}{1-\delta^2}\right].
\qquad\text{(8)}
```
The two original pairs have the same activity XOR, so $`\delta`$ is
the same for both. The bits across the $`n`$ positions are independent
with this common probability given the flags and $`E`$.

Let the two corrections inside the brackets of (8), beyond $`1`$, be
read in vector order. With equal activities within each pair, these
corrections are respectively zero and positive if both selected
arms are active, positive and zero if both are inactive, and both
zero if just one is active. With unequal activities within each
pair, both corrections are nonzero. Indeed $`\delta_m`$ lies strictly
between $`-c`$ and $`c^2`$. In the first vector an active selected arm
has partner entry $`-1`$, giving $`-c-\delta_m`$, whereas an inactive
one gives $`c^2-\delta_m`$. The former is negative with strictly
smaller magnitude, since $`m<1/2`$. Thus in this case too the first
correction distinguishes two active arms from the other possibilities.

In the third vector the crossed omission probability is
$`q^2+(1-q^2)m^2`$ for $`E=0`$. For $`E=1`$ it is
$`q^2+(1-q^2)m^2/(1-c^2)`$. In fact conditional on $`H=0`$ then
$`\mathbb E V=c`$, and the selected arm has probability
$`m/(1+\sigma c)`$ of omission given $`V=\sigma`$.
All these distinct alternatives have fixed positive separation for
fixed $`q`$. Empirical averages in the crossed history therefore
identify whether both arms are active and whether $`E=1`$, with error
tending to zero. This is uniform over the channel, by Chebyshev's
inequality for each of the finitely many cases. The entropy of the
two binary answers given these averages tends to zero, by conditioning
on the event of a decoding error. Conditioning on the answers costs
at most this entropy. The case count after (4) proves the asserted
bound for $`L`$ in this experiment.

## The entropy of the joint labels

In (7), conditional on $`I_1,I_2,E`$ the history vectors convey no
further information about $`S_1,S_2,M`$. Therefore
```math
\begin{aligned}
 H(S_1,S_2,M\mid F)
 &\ge H(T,M\mid I_1,I_2,E)+2H(S\mid T,M,I).
 \end{aligned}
```
For the equality after conditioning further on $`E`$ we used that
$`T`$ is determined by each $`S_r`$ and the two statuses are then
conditionally independent given the flags, $`T,M,E`$. We have
$`H(M\mid D,T,\mathcal V,E)=H(M\mid D,T)`$ and
```math
2e+H(M\mid S,I)=H(S,M\mid I)=H(T,M\mid I)+H(S\mid T,M,I).
```
Substitution in (1), using $`H(M\mid D,T)`$ for $`H(M\mid G)`$ for
now, gives
```math
R\le 2H(T,M\mid I)-H(M\mid D,T)-H(T,M\mid I_1,I_2,E).
```
Since $`D`$ is determined by either $`I_r`$ and $`E`$ is independent
of $`(M,I_1,I_2)`$ given $`T`$, the terms involving $`M`$ on the right
sum to $`-I(I_1;I_2\mid D,T)`$. This uses the elementary identity
```math
2H(M\mid T,I)-H(M\mid T,D)-H(M\mid T,I_1,I_2)
 =-I(I_1;I_2\mid D,T)
```
obtained by expanding the entropies and using conditional independence
of $`I_1,I_2`$ given $`D,T,M`$. Equation (3) now gives the desired bound.

## Passing to the actual record

We justify the replacements in (7), with errors uniform over finite
channels. First ignore $`E`$ in (7) and write
$`Z_0=(D,T,M,\mathcal V)`$. In the first pair the third vector of $`V`$
has conditional mean zero for $`E=0`$ and $`(1-q)^2`$ for $`E=1`$.
Thresholding its empirical mean halfway between gives error
$`O_q(n^{-2})`$. For example the fourth moment of the sum of $`n`$
independent centered variables of magnitude at most two is $`O(n^2)`$
by expanding the product, so Markov's inequality suffices. Given
$`Z_0`$, two conditionally independent draws of $`E`$ disagree with
probability at most twice the conditional error of any estimator
of $`E`$ from $`Z_0`$. Hence the two-return laws obtained with and
without $`E`$ differ in total variation by $`O_q(n^{-2})`$. To couple
them, keep the first value of $`E`$ for both returns in (7), and
in the other experiment use a fresh conditional value in the second
return, keeping the same samples when they agree.

It remains to account for all coding blocks in $`G`$. On the event
that all $`3n+1`$ parity blocks are good, their union words given the
encoded bits have law depending only on the corresponding
XORs. The same holds for the eligibility union word given the flag
sum. The probability of a bad block is in total at most
$`(3n+1)2^{1-n}`$. The probability of goodness given the source bits
depends only on their XORs. Consequently, on a good record the
conditional law of the noncoding source variables given $`(G,M)`$
equals their conditional law given $`Z_0`$. The law of the record
$`Z_0`$ restricted to good records changes by at most the bad-event
probability in total variation.

For clarity, include the actual past coding words in the ideal
experiment as follows. Given $`D`$, draw the two past union words
for eligibility and activity, using their conditional laws with
the parity block good. Independently for each returning pair,
draw its own past words given these union words and its own flags.
This extension is possible by the coding properties above. It
agrees with the actual conditional sampling on good records and,
given $`I_1,I_2`$, adds no information on $`S_1,S_2,M,E`$.
The estimates for (7) are unchanged by this extension.
Thus the total variation error for $`(F,S_1,S_2,M)`$ relative to
(7) with this extension is $`O_q(n^{-2}+n2^{-n})`$.

Also $`H(M\mid G)=H(M\mid D,T)+o(1)`$ uniformly. Indeed $`(D,T,\mathcal V)`$
is read from $`G`$ and is independent of $`M`$ given $`D,T`$. Conditional
on these observations the good-event indicator carries no information
on $`M`$ and, on the good event, neither do the extra union words.
Even on the bad event their information on $`M`$ is at most
$`\log|\mathrm{range}(I,S)|`$, by the Markov property of the signal.
Multiplying by the bad-event probability proves the estimate.

To see uniformity for the remaining entropies, the finite variable
$`F`$ has log alphabet size $`O_q(n)`$. The coding alphabet per symbol
is fixed once $`q`$ is fixed. For joint laws of $`(A,B)`$ at total
variation distance $`\varepsilon`$, the difference in $`H(A\mid B)`$
is at most $`h(\varepsilon)+\varepsilon\log|\mathrm{range}(A)|`$.
This follows by splitting off their common mass and conditioning
on the binary mixture indicator. Apply this to the crossed current
bits and to
```math
H(S_1,S_2,M\mid F)=H(M)+H(F,S_1,S_2\mid M)-H(F).
```
The marginal of $`M`$ is unchanged, and no error bound depends on
its alphabet size. The errors tend to zero uniformly, proving (4)
and the proposition.


---

[References](../references.md) · [Reproducible certificates](../code/README.md)
