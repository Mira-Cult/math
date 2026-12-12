# Sharp entropy bounds for sparse laws

[Back to the collection overview](../README.md)


Let $`X`$ have **any** law supported on a finite union-closed family
$`\mathcal F`$ of $`m`$ distinct finite sets with nonempty union. Write
$`h(r)=-r\log r-(1-r)\log(1-r)`$ with $`0\log 0=0`$, and
$`h_2(r)=h(r)/\log 2`$. Entropies and logarithms use natural units
unless a base is specified.

**Theorem.** The sharp bound
```math
H(X)\le h_2(r)\log m
```
holds under either hypothesis.

1. $`0<r\le 1/2`$ and $`\mathbb E|X|\le r\log_2 m`$.
2. $`0<r\le 1/100`$ and $`\Pr[i\in X]\le r`$ at every point.

For $`r<1/2`$ in the first case equality means that the family is
a power set with the independent Bernoulli$`(r)`$ law. In the second
case equality allows a power set of **disjoint nonempty blocks**,
with the blocks included independently with probability $`r`$, and
there are no other cases. For example, a law on the unions of large
disjoint blocks can attain equality in the second case with arbitrarily
large $`\mathbb E|X|/\log_2 m`$.

Extending the second case to every $`r<1/2`$ would imply
Frankl's union-closed sets conjecture by taking $`X`$ uniform. The
[entropy-loss estimate](entropy-below-infimum.md) gives a weaker
conclusion for all $`r`$ below the abundance infimum. The two proofs
below are independent of that estimate and the numerical frequency
bounds.

## I. Monotonicity of biased measure and a bound on mean size

Let $`\mathcal F`$ be a nonempty union-closed family of subsets of
$`[n]`$. Fix positive rates $`a_i`$, and let $`\nu_s`$ be the product
law with inclusion probabilities $`p_i(s)=1-\exp(-s a_i)`$ for $`s>0`$.
Then
```math
s\longmapsto \frac{\log \nu_s(\mathcal F)}{s}             \tag{1}
```
is nondecreasing. Its derivative is strictly positive everywhere unless
$`\mathcal F=2^U`$ for some $`U\subseteq[n]`$, in which case (1) is
constant.

Equivalently, let $`Z(\boldsymbol t)=\sum_{A\in\mathcal F}\prod_{i\in A}t_i`$.
For every positive vector $`\boldsymbol t`$ and every $`r\ge1`$,
```math
Z\big((1+t_i)^r-1:i\in[n]\big)\ge Z(\boldsymbol t)^r.    \tag{2}
```
There is equality for $`r>1`$ precisely for the power sets above. For
positive integers $`r`$ the probability inequality follows immediately
by taking independent unions. The argument below gives all real
$`r\ge1`$.

### Proof

Use natural logarithms. Fix $`s>0`$, abbreviate $`p_i=p_i(s)`$,
$`q_i=1-p_i`$, $`t_i=p_i/q_i`$, and write
$`p(S)=\prod_{i\in S}p_i`$, with analogous notation for $`q,t`$.
The conditional law $`\mu=\nu_s(\,\cdot\,\mid\mathcal F)`$ has masses
$`\mu_A=t(A)/Z`$, where $`Z=Z(\boldsymbol t)`$. Put
$`b_i=\Pr_\mu(i\in A)`$ and $`L(u)=-\log(1-u)`$.

Write $`A\prec B`$ if $`A,B\in\mathcal F`$, $`A\subsetneq B`$, and
there is no member strictly between them. For $`A\in\mathcal F`$, take
the event that a product sample contains $`A`$ but contains no immediate
successor $`B`$ of $`A`$. These events are disjoint. Indeed, if a sample
contained two distinct maximal original subsets, their union would also
be an original subset of the sample. The event indexed by $`A`$ has
probability at least
```math
w_A=p(A)\prod_{B:\,A\prec B}\bigl(1-p(B\setminus A)\bigr).
```
After requiring $`A`$, the excluded events amount to simultaneous
decreasing conditions on the remaining independent coordinates, which
are positively associated. For completeness, two decreasing functions
of one bit have nonnegative covariance. Conditioning on the last bit,
induction gives nonnegative conditional covariance, and the conditional
means are again decreasing in the last bit. This proves the two-function
inequality, and applying it successively to indicator products gives
the stated bound.

Since $`\sum_A w_A\le1`$, the log-sum inequality gives
```math
\begin{aligned}
 H(\mu)
 &\le \sum_i b_i(-\log p_i)
       +\sum_{A\prec B}\mu_A L\bigl(p(B\setminus A)\bigr)\\
 &=\sum_i b_i(-\log p_i)
       +\sum_B\mu_B\sum_{A:\,A\prec B}
              \frac{L(p(B\setminus A))}{t(B\setminus A)}.
 \end{aligned}                                                  \tag{3}
```
For a fixed $`B`$, the gaps $`S=B\setminus A`$ are pairwise disjoint.
Indeed any two distinct immediate predecessors of $`B`$ have union $`B`$.
For any $`i\in S`$, convexity of $`L`$ and $`L(0)=0`$ give
```math
\frac{L(p(S))}{t(S)}
 \le q(S\setminus\{i\})\frac{L(p_i)}{t_i}
 \le \frac{L(p_i)}{t_i}.
```
Consequently the inner sum in (3) is at most
$`\sum_{i\in B}L(p_i)/t_i`$. We conclude
```math
H(\mu)\le \sum_i b_i\,\frac{h(p_i)}{p_i},
 \qquad
 \log Z\le\sum_i b_i\,\frac{-\log q_i}{p_i},              \tag{4}
```
where $`h`$ denotes binary entropy. The two inequalities are equivalent
since $`H(\mu)=\log Z-\sum_i b_i\log t_i`$.
Now $`t_i=\exp(s a_i)-1`$, so
```math
s\frac{d}{ds}\log Z
 =\sum_i b_i\frac{s a_i}{p_i}
 =\sum_i b_i\frac{-\log q_i}{p_i}\ge\log Z.
```
Since $`\log\nu_s(\mathcal F)=\log Z-s\sum_i a_i`$, this proves (1)
and hence (2).

Equality in the last estimate on (3) requires each $`i\in B`$ to occur
in a singleton gap at $`B`$, for every $`B\in\mathcal F`$, since all
masses are positive. Thus the family is downward closed. It contains
its union $`U`$, so it is $`2^U`$. Conversely these families give equality.

### Equal rates and projections

Taking all rates one gives monotonicity on the whole interval
$`0<t<\infty`$ of
```math
\frac{\log Z_{\mathcal F}(t)}{\log(1+t)},\qquad
 Z_{\mathcal F}(t)=\sum_{A\in\mathcal F}t^{|A|}.
```
In particular $`Z_{\mathcal F}(t)\le N^{\log_2(1+t)}`$ for $`0<t\le1`$
and the inequality reverses for $`t\ge1`$, where $`N=|\mathcal F|`$.
The derivative at $`t=1`$ recovers Reimer's average set size theorem
([BS13](../references.md), Theorem 21). In fact, writing $`B`$ for a
uniform member and $`R(B)=\{i\in B:B\setminus\{i\}\in\mathcal F\}`$, we get
```math
\mathbb E|B|\ge \tfrac12\log_2 N+
 \tfrac14\log_2 3\;\mathbb E|B\setminus R(B)|.
```
Indeed at $`t=1`$ a singleton gap costs $`\log 2`$ in (3). All gaps of
size at least two cost at most $`\log(4/3)`$ each and are pairwise
disjoint subsets of $`B\setminus R(B)`$. Thus (3) gives
$`\log N\le2\log(2)\,\mathbb E|B|-
\tfrac12\log(3)\,\mathbb E|B\setminus R(B)|`$.

For any random $`X`$ supported on $`\mathcal F`$, any $`I\subseteq[n]`$
and $`0<t\le1`$, the variational entropy bound on the projected family,
which is union-closed and has size at most $`N`$, gives
```math
H(X_I)+(\log t)\mathbb E|X_I|\le\log_2(1+t)\log N.
```
In any order, writing $`e_i=H(X_i\mid X_{<i})`$ and $`b_i=\Pr(i\in X)`$,
we obtain
```math
\sum_i (e_i+b_i\log t)_+\le\log_2(1+t)\log N
```
by taking $`I`$ to be the coordinates where the summand is positive.
Taking $`I=[n]`$ and $`t=r/(1-r)`$ in the variational bound gives
the theorem under hypothesis 1. For $`r<1/2`$ equality requires equality
in the generating function estimate and in the variational bound.
Thus the family is a power set and $`X`$ has mass proportional to
$`t^{|X|}`$, giving exactly the stated product law. At $`r=1/2`$ the
entropy bound just says $`H(X)\le\log m`$.

Finally, for $`0<u\le1/2`$, setting $`t=u/(1-u)`$ yields
```math
|\{A\in\mathcal F:|A|\le u\log_2N\}|\le N^{h(u)/\log2}.
```
The same bound at $`u=0`$ is immediate. Power sets attain the exponent
asymptotically by the binomial coefficient estimate.

## II. A bound on each marginal

Under hypothesis 2 we prove
```math
H(X)\le h_2(r)\log m. \tag{1}
```
The equation numbers in this part start anew.

### Coupling a nonintegral number of samples

First suppose all omissions have common probability $`q=1-r`$. Set
```math
d=-\log q,\qquad k=\lfloor(\log2)/d\rfloor.
```
Then $`q^{k+1}\le1/2\le q^k`$. Choose $`\eta\in[0,1]`$ so that
```math
M(x,y)=(1-\eta)xy+\eta\min(x,y),\qquad M(q,q)q^{k-1}=1/2.
```
Fix a coordinate order. Generate two copies of $`X`$ sequentially, using their separate omission forecasts $`x,y`$ given their respective pasts. At each step, independently of the past, use one common uniform random number with probability $`\eta`$, or two independent uniforms otherwise, and compare them with the respective forecasts. Thus each copy has the prescribed law and the probability both omit the current coordinate is $`M(x,y)`$ given their pasts. The two copies are conditionally independent with identical law given the common coins and common uniforms.

Take $`k-1`$ further independent copies of $`X`$, independent also of the first pair. Let $`U`$ be the union of all $`k+1`$ copies. At a coordinate write $`x,y,x_1,\ldots,x_{k-1}`$ for the forecasts, all with the same marginal law, and $`Z=x_1\cdots x_{k-1}`$. We will prove
```math
\mathbb E h(M(x,y)Z)\ge \frac{\log2}{h(q)}\mathbb E h(x), \tag{2}
```
with strict inequality if $`\mathbb E h(x)>0`$ and $`x`$ is nonconstant. The entropy chain rule, conditioning each output bit on all input histories, gives $`H(U)\ge H(X)/h_2(r)`$ on summing (2). Since $`U\in\mathcal F`$, this proves (1) under the common-mean assumption.

### Low variance

Write $`V=\operatorname{Var}x`$, $`\rho=V/(qr)`$ and $`e=\mathbb E h(x)`$. First,
```math
1-\frac{e}{h(q)}\ \ge\ \frac{\log(q/r)}{(2q-1)h(q)} V\ \ge\ .82\rho. \tag{3}
```
Indeed the Bernoulli divergence $`D(u\|q)`$ is at least $`C(u-q)^2`$ for $`C=\log(q/r)/(2q-1)`$. Their difference has derivative $`\log(u/(1-u))-C(2u-1)`$ and is symmetric about $`1/2`$. On $`(1/2,1)`$ the ratio $`\log(u/(1-u))/(2u-1)`$ increases strictly by the series for $`\operatorname{arctanh}`$. Hence the difference is minimized at $`u=q,r`$, where it vanishes. Average to get the first inequality. For the second use $`h(q)\le r(1+\log(1/r))`$, $`q/(2q-1)\ge1+r`$ and $`(1+r)\log(q/r)\ge\log(1/r)`$, the last by $`-\log q\le r/q`$ and $`\log(1/r)\ge\log100>4.6`$. Now $`4.6/5.6>.82`$.

For $`0<\rho\le .21`$, the entropy series about $`1/2`$, with all nonconstant terms of $`\log 2-h(w)`$ even powers of $`w-1/2`$ with positive coefficients, gives
```math
\log 2-h(w)\le 4(\log 2)(w-1/2)^2.
```
Put $`M=M(x,y)`$ and $`M_0=M(q,q)`$. We have $`\mathbb E(M-M_0)^2\le4V`$ because $`|M-M_0|\le |x-q|+|y-q|`$. By independence of $`M`$ and $`Z`$,
```math
\begin{aligned}
 4\mathbb E(MZ-1/2)^2
 &=4\mathbb E M^2\operatorname{Var} Z+4q^{2k-2}\mathbb E(M-M_0)^2\\
 &\le q^{-4}\left[\left(1+\frac{\rho r}{q}\right)^{k-1}-1+4\rho q r\right]\\
 &\le \rho(.99)^{-4}\left[\frac{2^{.21}-1}{.21}+.04\right]<.82\rho .
 \end{aligned}
```
Here $`4q^{2k-2}\le q^{-4}`$ and $`(k-1)r/q\le(\log2-r)/q\le\log2`$, and $`(2^u-1)/u`$ increases for $`u>0`$. The final comparison uses $`2^{.21}<1.1567`$. This proves strict (2) by (3). At $`\rho=0`$ we have equality.

### Higher variance

Now let $`\rho>.21`$, so $`e/h(q)\le .8278`$ by (3). Assume $`e>0`$ since otherwise (2) is immediate. Set
```math
A(s)=\frac{h(e^{-s})}{e^{-s}}=s+(e^s-1)\log(1/(1-e^{-s}))\qquad(s>0),\quad A(0)=0.
```
This is increasing and strictly concave, as $`A'(s)=e^s\log(1/(1-e^{-s}))=\sum_{j\ge1} e^{-(j-1)s}/j`$. Also $`0<-A''(s)\le1/(e^s-1)\le1/s`$. Define $`b`$ by $`A(b)=e/q`$. With $`a=.828`$, concavity implies $`0<b\le ad`$.

We use an iteration of the independent product estimate in [YZ26](../references.md), Lemma 3.4, p. 6, attributed there to Pebody. For $`l=k-1`$ it gives
```math
\mathbb E h(Z)\ge q^l A(lb).
```
Indeed, multiply the law of a forecast $`x`$ by the density $`x/q`$ and under that law put $`s=-\log x`$. Then $`\mathbb E A(s)=e/q`$, and $`\mathbb E h(Z)/q^l`$ equals the expectation of $`A(s_1+\cdots+s_l)`$ under independent tilted laws. For fixed $`c\ge0`$, the map $`v\mapsto A(A^{-1}(v)+c)`$ is convex since its derivative $`A'(s+c)/A'(s)`$ increases in $`s`$ by log-convexity of $`A'`$ (Hölder's inequality applied to the positive series above). Jensen's inequality successively in each variable proves the estimate.

The ratio $`A(ls)/A(s)`$ decreases on $`0<s\le ad`$. To see this, set $`z=e^{-s}`$ and write the ratio as $`R(z)=h(z^l)/(z^{l-1}h(z))`$. As in [Ho26](../references.md), §2, (7)–(8), the sign of $`zR'(z)/R(z)`$ is the sign of $`D(z)-D(z^l)`$ where $`D(u)=\log u\log(1-u)/h(u)`$. Indeed $`uh'(u)-h(u)=\log(1-u)`$. The reciprocal
```math
1/D(u)=\int_0^1 [u^t+(1-u)^t] \,dt
```
is symmetric and strictly concave. Since $`1/2<z^l<z<1`$, the claimed monotonicity follows.

Conditional independence with identical conditional laws given the common randomness gives $`\mathbb E M\ge\mathbb E xy\ge q^2`$. Using $`h(MZ)\ge M h(Z)`$ and the estimates above yields
```math
\frac{h(q)}e\mathbb E h(MZ)
 \ge q^{l+2} A(d)\frac{A(lb)}{A(b)}
 \ge q^{l+2} A(lad)\frac{A(d)}{A(ad)} . \tag{4}
```
As $`-A''(s)\le1/s`$, we have $`A'(as)\le A'(s)+\log(1/a)`$. Integrating and using $`A(d)\ge d(1+\log(1/r))`$ gives
```math
A(ad)/A(d)\le a(1+\log(1/a)/5.6).
```
Put $`u=ld\in[\log 2-2d,\log 2]`$. Thus $`1/2<e^{-au}<.573`$ and
```math
q^{l+2} A(lad)=q^2 e^{-(1-a)u}h(e^{-au})
 \ge .99^2\, 2^{a-1}h(.573)
 > .99^2\cdot .8875\cdot .6823
 > .828\,(1+.1888/5.6)\cdot .69315 .
```
Here $`\log(1/a)<.1888`$ and $`\log2<.69315`$. Substitution in (4) proves strict (2). All displayed numerical comparisons can be checked by the elementary expansion for $`1\le x\le2`$,
```math
0\le\log x-2\sum_{j=0}^{12}\frac{v^{2j+1}}{2j+1}
 \le\frac{2v^{27}}{27(1-v^2)},\qquad v=\frac{x-1}{x+1},
```
after extraction of powers of two. Exponential comparisons are read after taking logarithms.

### Unequal marginals and equality

For completeness, let the coordinate omission probabilities be $`q_i\ge q`$ and take $`N`$ independent copies $`X_b`$ of $`X`$. For each $`i`$ take $`J`$ independent gates $`B_{ij}`$ with omission probability $`q/q_i`$, all independent of the copies and reused across $`b`$. Replace the $`i`$th bit of each copy by the $`J`$ bits $`(X_{b,i}\lor B_{ij})_{1\le j\le J}`$. The resulting law $`Y`$ has omission probabilities $`q`$ and is supported on the image of $`\mathcal F^N\times\{0,1\}^{nJ}`$ under a union-preserving map, where $`n`$ is the ground size. Thus
```math
H(Y)\le h_2(r)(N\log m+nJ\log2).
```
Conditioned on the gates, $`Y`$ determines all copies if there is at least one omitted gate for every $`i`$, an event of probability at least $`1-nr^J`$. Hence $`H(Y)\ge (1-nr^J)NH(X)`$. Letting $`N\to\infty`$ and then $`J\to\infty`$ proves (1).

An unused element under the law $`X`$ makes the inequality strict by restricting to the strictly smaller union-closed subfamily avoiding it, with the zero entropy case immediate. Suppose some $`q_i`$ is strictly between $`q`$ and $`1`$. In the common-mean proof for $`Y`$, order the $`N`$ bits at the single fixed gate $`(i,1)`$ first. Before the $`b`$th such bit, an earlier omission reveals that this gate is omitted, yielding forecast $`q_i`$. Otherwise the forecast is
```math
\frac{(q/q_i)q_i(1-q_i)^{b-1}}{1-q/q_i+(q/q_i)(1-q_i)^{b-1}} .
```
Thus its marginal forecast law tends to masses $`q/q_i`$ at $`q_i`$ and $`1-q/q_i`$ at zero. This limit has positive entropy moment and positive variance, so (2) gains a positive constant at every sufficiently late such bit, uniformly in $`J,N`$. Indeed any sequence of joint forecast laws has a convergent subsequence on the compact cube, and the proof of (2) uses only the common marginal, independence of the last $`k-1`$ forecasts from each other and the pair, and $`\mathbb E xy\ge q^2`$, all preserved in the limit. This gives a linear gain in $`N`$ in the entropy bound for $`Y`$ before taking the same two limits. Hence equality requires every marginal to be $`r`$.

In this case every forecast in the common-mean proof is either constant $`q`$ or almost surely in $`\{0,1\}`$, by strictness in (2). The constant forecasts give independent Bernoulli$`(r)`$ inclusion bits, and the other bits are determined by their predecessors. If the number of independent bits is $`j`$, then $`H(X)=j h(r)`$, the support has size $`2^j`$ and equality forces $`m=2^j`$. Thus the entire family projects bijectively onto the Boolean cube on those $`j`$ bits. Its inverse preserves unions by uniqueness. Every further coordinate is consequently the logical OR of a subset of the independent bits, unless it is constant one. The common marginal $`r`$ forces that subset to be a singleton and rules out constant coordinates. This is precisely the asserted block structure. The converse follows directly.

### A lower tail with point weights

Under no restriction on $`\mathcal F`$ beyond the theorem, for each
$`0<r\le 1/100`$ there is a probability vector $`w`$ on its points with
```math
|\{A\in\mathcal F:w\cdot\mathbf1_A\le r\}|\le m^{h_2(r)} .
```
Indeed put $`b=\lfloor m^{h_2(r)}\rfloor+1`$. Every law of entropy at
least $`\log b`$ has some marginal greater than $`r`$. If this compact
convex set of laws is nonempty, finite-dimensional minimax gives
one vector $`w`$ for which the mean score is strictly greater than $`r`$
for every law in the set. The uniform law on any $`b`$ rows of score
at most $`r`$ would be a contradiction. If $`b>m`$ the conclusion holds
for any $`w`$. The exponent cannot be decreased uniformly, as seen on
growing Boolean cubes. For fixed $`0<s<r`$ take the independent law of
marginal $`s`$. The low-score event has probability at least $`1-s/r`$ by
Markov's inequality for every $`w`$. On a cube of dimension $`j`$, all
but $`o(1)`$ of the probability lies on rows of size $`js+o(j)`$ by the
law of large numbers (for example within $`j^{2/3}`$). Each such row
has probability $`\exp(-j h(s)+o(j))`$. The resulting exponent is
at least $`h_2(s)`$, and $`s`$ can tend to $`r`$.


---

[References](../references.md) · [Reproducible certificates](../code/README.md)
