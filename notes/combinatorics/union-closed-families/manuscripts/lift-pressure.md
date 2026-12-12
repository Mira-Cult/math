# Entropy bounds for random families with prescribed input laws

[Back to the collection overview](../README.md)


Use $`c`$ for the [abundance infimum](nonattainment.md) and natural
logarithms. Let $`(A,\rho)`$ be a random nonempty union-closed family on
a fixed finite nonempty ground, together with an increasing probability
law on its rows. Thus $`\rho(x)\le\rho(y)`$ whenever $`x\subseteq y`$
in $`A`$. We allow several choices of law on the same family. Put
```math
a=\max_i\mathbb E\rho\{x:i\in x\},\qquad S=\mathbb E H(\rho).
```
For a **fixed** list $`(A_j,\rho_j)_{1\le j\le t}`$ let
```math
m((A_j,\rho_j)_j)=\max H(X_1\cup\cdots\cup X_t),            \tag{1}
```
where the joint law is arbitrary subject to $`X_j\in A_j`$ and
```math
\Pr(X_j\in D)\ge\rho_j(D)
 \quad\text{for every upper subset }D\subseteq A_j .
```
In particular, these marginal constraints impose stochastic domination
of the prescribed laws. Write $`M_t`$ for the expectation of (1) on
$`t`$ independent copies of $`(A,\rho)`$. The constraints apply for each
realization of the **whole** list, before taking this expectation.

**Theorem.** $`M_1=S`$. The same distribution $`\beta`$ as in
[the random family theorem](random-families.md) satisfies
```math
\sum_{t\ge2}\beta_t M_t\ge S\qquad(a\le c),\qquad
 \sum_{t\ge2}t\beta_t\le1/c.                                \tag{2}
```
The two explicit pair bounds in
[equation (4)](random-families.md#a-pair-bound-without-the-unknown-distribution)
hold with $`M_2/S`$ on the left when $`S>0`$ and $`a<2c`$. Moreover
Frankl's union-closed sets conjecture is equivalent to
```math
M_2\ge2(1-a)S                                                \tag{3}
```
for all these random inputs.

Even for uniform laws this imposes extra restrictions compared to
counting all possible outputs. For example take $`A_1=\{\varnothing,
\{1,2\}\}`$ and $`A_2=\{\varnothing,\{1\}\}`$ with uniform laws. An
admissible union takes value $`\{1,2\}`$ with probability at least
$`1/2`$. Of the three possible outputs, the entropy maximum is
$`\tfrac32\log 2<\log3`$, attained by independent inputs.

## Finite powers

The following approximation also describes the meaning of the
constraints in (1). On $`n`$ disjoint copies of the ground, let
$`B_n(A,\rho)\subseteq A^n`$ consist of the assignments with empirical
row law stochastically dominating $`\rho`$. This gives a nonempty
union-closed family, since all the inequalities persist when rows
increase, and the all-top assignment satisfies them.

For any fixed list as in (1),
```math
\lim_{n\to\infty}\frac1n
   \log|B_n(A_1,\rho_1)\vee\cdots\vee B_n(A_t,\rho_t)|
 =m((A_j,\rho_j)_j).                                        \tag{4}
```
Indeed each output has empirical law coming from a feasible joint
empirical law of the inputs. There are polynomially many output
types, and a type of law $`Q`$ has log size $`nH(Q)+O(\log n)`$ by the
multinomial formula. In the other direction take a maximizing joint
law and round the count of every tuple down from $`n`$ times its
probability, filling the remaining positions with the tuple of top
rows. This preserves every domination inequality and changes the
joint law by $`o(1)`$. All permutations of the resulting output occur,
so the whole output type is attained. This proves (4).

For a single input, $`\rho`$ is the unique entropy maximizer subject
to domination. Indeed its support is upper, so every dominating
law $`\nu`$ is supported there. On that support $`\log\rho`$ is
increasing. Thus
```math
H(\nu)\le-\mathbb E_\nu\log\rho
             \le-\mathbb E_\rho\log\rho=H(\rho),
```
with equality only at $`\rho`$. This proves $`M_1=S`$. By compactness
the log count of assignments whose empirical law is bounded away
from $`\rho`$ has a strict linear loss compared to (4). Therefore
under uniform counting on $`B_n(A,\rho)`$, the marginal law on
every copy tends to $`\rho`$, using permutation symmetry.

Apply the random family theorem to the law of $`B_n(A,\rho)`$. The
maximum mean frequency $`a_n`$ tends to $`a`$ by bounded convergence.
When $`a\le c`$, use the family with probability
$`\min(1,c/a_n)`$ and the singleton empty row otherwise, with
probability one on the family if $`a_n=0`$. This enforces the required
bound on frequency, with a modification of probability tending to
zero. For fixed $`t`$, (4) and bounded convergence give $`M_t`$ as the
limit of the normalized expected log counts. This also verifies
measurability in case the row laws have infinite support as random
parameters, since each finite-power family uses finitely many
measurable comparisons. The normalized log counts are bounded by
the ground size times $`\log2`$, independently of $`n,t`$. Thus we
can also pass to the limit against the universal $`\beta`$, giving
(2). Applying the explicit pair bounds to the original $`B_n`$ and
passing to the limit proves their extensions, since the two formulas
agree at $`a=c`$.

If $`c=1/2`$, apply the unrestricted pair inequality of the linked
theorem to $`B_n`$ and take the limit to obtain (3). Conversely, on
a deterministic family $`A`$ with uniform law, $`M_2=S=\log|A|`$ by
closure and identical inputs. Thus (3) implies abundance at least
half when $`|A|>1`$, and a single nonempty row has abundance one.

## A weighted counting formula

For a fixed list the value in (1) also equals
```math
\inf_{W_1,\ldots,W_t}
 \left[
 \log\sum_{y\in A_1\vee\cdots\vee A_t}
 \exp\left(\max_{x_1\cup\cdots\cup x_t=y}
                    \sum_j W_j(x_j)\right)
 -\sum_j\mathbb E_{\rho_j} W_j
 \right],                                                   \tag{5}
```
where $`W_j`$ runs through increasing real functions on $`A_j`$.
Thus (2) and (3) have equivalent formulations using weighted counts,
with the functions chosen separately for every list.

Indeed add $`\sum_j(\mathbb E W_j(X_j)-\mathbb E_{\rho_j}W_j)`$ to
the entropy in (1) and allow all joint laws on the product of
the families. The infimum over increasing functions is the original
objective on feasible laws and $`-\infty`$ on others, by scaling a
violated upper-set indicator. The order of maximizing over laws
and taking the infimum can be reversed by finite-dimensional
concave-convex minimax, since the simplex of laws is compact and
the augmented objective is continuous, concave in the law and
linear in the functions. Alternatively restrict the coefficients of
upper-set indicators to $`[0,R]`$, apply compact minimax and let
$`R\to\infty`$ using compactness of the simplex. For fixed functions
and output law one may choose a maximizing tuple at each output.
Maximizing over the output law gives the log sum in (5) by the
relative entropy inequality.

## One weight vector for many entropy inequalities

Let $`G(u)=\sum_{t\ge2}\beta_t u^t`$ for the distribution in
[the random family theorem](random-families.md). Put $`m=G'(1)`$,
so $`2\le m\le1/c`$. Fix a union-closed family $`F`$ of abundance
$`a`$ with $`L=\log |F|>0`$ and uniform law $`U`$. Write
$`q=1-c`$, $`\epsilon=a-c`$. Consider all laws $`\rho`$ on $`F`$ increasing
on their own support, with that support union-closed. Define
```math
I(\rho)=L-H(\rho),\qquad
 J(\rho)=\min_{\nu\succeq\rho} D(\nu\Vert U),
```
where $`\nu`$ ranges over laws on $`F`$ stochastically dominating
$`\rho`$. Thus $`0\le J\le I`$. When $`\rho`$ is increasing on all of
$`F`$ we have $`J=I`$ by [the one-input entropy calculation](#finite-powers).

**Proposition.** Put
```math
v(s)=\frac q{q+s},\qquad A(s)=1-\frac{G(v(s))}{v(s)},\qquad
 \kappa=\frac{s_0+\epsilon}{A(s_0)}
 \quad\left(0<s_0\le\frac q{2(m-1)}\right).
```
There is a probability vector $`w`$ on the ground such that, with
$`W=w\cdot X`$,
```math
\mathbb E_\rho W\ge c+\kappa\,\frac{J(\rho)-I(\rho)}L        \tag{6}
```
for every indicated law. In particular $`\mathbb E_\rho W\ge c`$
for every increasing law on all of $`F`$. No empty row is needed.

As $`a\to c`$ we may take $`\kappa\to q/(m-1)`$, and for small positive
$`\epsilon`$ we may simultaneously take $`\kappa\le(\sqrt q+\sqrt\epsilon)^2`$.
Indeed $`A(s)/s`$ is decreasing to the right of zero with limit
$`(m-1)/q`$ at zero, by
```math
\frac{A(s)}s=\frac1{q+s}\sum_{t\ge2}\beta_t
                                  \sum_{j=0}^{t-2}v(s)^j .
```
Also $`A(s)\ge 1-v(s)`$, so take $`s_0=\sqrt{q\epsilon}`$ for small
positive $`\epsilon`$. The same weights in this asymptotic statement
can be chosen so every law increasing on all of $`F`$ satisfies
```math
\mathbb E_\rho W
 \ge c+c(m-1)\left(1-\frac{H(\rho)}L\right)-o(1),              \tag{7}
```
with error uniform over the laws. This includes the uniform laws
on all nonempty upper sets, in particular every principal upper set.

### The comparison with the uniform law

Take any finite mixture of the indicated $`\rho`$ and put
$`b=\max_\ell\mathbb E_\rho X_\ell`$, averaging here over the choice of
law too. Write $`i=I(\rho)/L`$, $`j=J(\rho)/L`$ for the random
deficits. It suffices to prove
```math
b-c+\kappa\,\mathbb E(i-j)\ge0 .
```
Indeed the convex hull of the vectors with entries
$`\mathbb E_\rho X_\ell-c+\kappa(i-j)`$ then misses the open negative
orthant. A separating functional has nonnegative coefficients,
which we normalize to obtain $`w`$.

Only $`b<c`$ needs proof. Write $`x=c-b`$ and put
```math
B=\frac{m-1}{q(1-A(s_0))},\quad
 s=\min\left(s_0,\frac{x}{1+B(x+\epsilon)}\right),\quad
 u=\frac{s+\epsilon}{x+\epsilon},\quad v=v(s).
```
Here $`Bs_0\le1`$ since $`A(s_0)\le(m-1)s_0/q\le1/2`$.
With probability $`1-v`$ use the point mass at the top of $`F`$.
Otherwise use the random $`\rho`$ with probability $`u`$ and the
baseline $`U`$ with probability $`1-u`$. The maximum mean frequency
is at most $`1-v+v[(1-u)a+ub]=c`$.

To apply (2), write $`P_r=\Pr(j>r)`$ and
```math
R(v,p)=\sum_{t\ge2}\beta_t v^{t-1}\sum_{h=0}^{t-1}(1-p)^h .
```
Any occurrence of the top fixes the output. In its absence the
output is in $`F`$ and stochastically dominates every prescribed
input. Its entropy divided by $`L`$ is therefore at most one minus
the largest $`j`$ among the sampled $`\rho`$, taking zero when there
is none. For $`t`$ draws conditional on no top the expected maximum
is $`\int_0^1 [1-(1-uP_r)^t]\,dr`$. The input entropy divided by
$`L`$ is $`v(1-u\mathbb E i)`$. Thus (2) gives
```math
\mathbb E i\ge \frac{A(s)}u+
                   \int_0^1 R(v,uP_r)P_r\,dr .
```
Since $`u\le1-Bs`$ and $`A(s)/(1-A(s))\le Bs`$, we have
$`R(v,uP_r)\ge (2-u)(1-A(s))\ge1`$. The integral is consequently
at least $`\mathbb E j`$. Also $`A(s)/u\ge x/\kappa`$. For $`s=s_0`$
this is immediate. Otherwise use $`A(s)/s\ge A(s_0)/s_0`$ and
$`s/u=x/(1+B\epsilon)\ge xs_0/(s_0+\epsilon)`$.
This proves (6).

### Retaining the gain on upper sets

Here is a finite refinement giving the simultaneous assertion (7).
Take $`\eta\ge\sqrt\epsilon`$ sufficiently small and positive,
$`s_0=\sqrt{q\epsilon}`$ if $`\epsilon>0`$, and $`s_0=\eta\sqrt q`$
otherwise. Put $`R_*=R(1-2\eta,2\eta)`$, tending to $`m`$ by dominated
convergence, and $`h=\epsilon/\eta^3`$. We claim
```math
b-c+\kappa\,\mathbb E(i-j)
 \ \ge\ [c(R_*-1)-\eta]\,\mathbb E(j-h)_+ .
```
The same separation with the right side subtracted gives one $`w`$
satisfying (6) and the corresponding refinement for each law, since
the coefficient is positive. For (7) let $`\eta\to0`$ with $`h\to0`$
and use $`i=j`$ on increasing laws.

In addition to the comparison above, we will sometimes use
probability $`u`$ for the random $`\rho`$ and $`1-u`$ for $`U`$, then keep
this choice with probability $`v=\min(1,c/[(1-u)a+ub])`$, using the
singleton empty row otherwise. Take $`v=1`$ if the denominator vanishes. The output belongs to $`F`$ unless
every draw uses this extra symbol, when it is constant. The same
maximum argument, now with exposure probability $`vu`$, gives
```math
\mathbb E i\ge
 \int_0^1 R(1,vuP_r)P_r\,dr-\frac{1-v}{uv}.
```
Here $`c(1-v)/(uv)=(b-c+(1-u)\epsilon/u)_+`$.

If $`\mathbb E j\le\epsilon/\eta^2`$, use the original comparison
for $`b<c`$ and the empty-row comparison with $`u=1`$ for $`b\ge c`$.
In either integral the coefficient is at least one everywhere and
at least $`R_*`$ on $`r\ge h`$, since $`P_r\le\eta`$ there for $`r>0`$
and $`v(s_0)\ge1-2\eta`$. This suffices since $`\kappa\ge c`$.

Otherwise, for $`b<c`$ reduce the earlier $`u`$ to $`\eta`$ if larger,
setting $`s'=u(x+\epsilon)-\epsilon`$. When $`s'>0`$ use the original
top comparison with $`v=v(s')`$. Its integral coefficient is now
at least $`R_*`$ everywhere. If $`u`$ was reduced, the new first term
satisfies $`\kappa A(s')/u\ge s'/u\ge x-\epsilon/\eta`$ by
$`s'\le s_0`$. If it was unchanged we already have the bound $`x`$
after multiplying by $`\kappa`$. In all remaining cases use the
empty-row comparison with $`u=\eta`$, again with coefficient at least
$`R_*`$ everywhere. Then $`b-c-c(1-v)/(uv)\ge-\epsilon/\eta`$
since either $`b\ge c`$ or $`s'\le0`$. Here we also use $`\kappa\mathbb E(i-j)\ge c\mathbb E(i-j)`$. The error $`\epsilon/\eta`$
is at most $`\eta\,\mathbb E j`$, proving the claim.

### Entropy below the infimum along near-minimizing families

For the $`w,\kappa`$ in (6), every $`0<r<c`$ and every law $`\sigma`$
on $`F`$ with $`\mathbb E_\sigma W\le r`$ satisfy
```math
1-\frac{H(\sigma)}L\ge
 \frac{Y(r)}{\kappa}
 \int_{Y(r)}^{Y(c)}\frac{e^{-v}-(1-c)}{v^2}\,dv,
 \qquad Y(x)=-\log(1-x).                                    \tag{8}
```
In particular this applies if all marginals are at most $`r`$.
Taking the uniform law on the rows with $`W\le r`$ gives a lower-tail
estimate for all $`r`$ with a single choice of weights.
For a sequence with $`a\to c`$ and $`\kappa\to q/(m-1)`$ the
asymptotic lower bound in (8) is strictly stronger than
[the general bound](entropy-below-infimum.md) at every fixed $`0<r<c`$.
Indeed the integrand there is multiplied in the limit by
$`(m-1)e^{-v}/(1-c)>1`$ in the interior.

Let $`d=\min_{x\in F}w\cdot x`$ and suppose $`d<c`$. Applying (6)
to $`U`$ gives $`\mathbb E_U W\ge c`$. For $`d<t<c`$ let $`g(t)`$ be
the least possible $`1-H(\sigma)/L`$ under $`\mathbb E_\sigma W\le t`$.
It is attained at the exponential tilt $`\mu_s(x)\propto e^{-s w\cdot x}`$
with $`\mathbb E_{\mu_s}W=t`$. Indeed the mean decreases from
$`\mathbb E_U W`$ to $`d`$ with derivative $`-\operatorname{Var}_{\mu_s}W<0`$,
and nonnegative relative entropy gives optimality. Writing
```math
g(t)=\frac{-st-\log\mathbb E_U e^{-sW}}L
```
thus gives $`g'(t)=-s/L`$.

Apply the [marker representation](endpoint-deficit.md#exact-projections-of-a-tilted-law)
with fields $`s w_i`$. Given the marks, the law is uniform on a
union-closed subfamily. Its deficit $`I`$ in (6), averaged over the
marks, satisfies
```math
\begin{aligned}
 \frac{c-t}{\kappa}\le\frac{\mathbb E I}L
 &\le g(t)+\frac sL\sum_iw_i(1-p_i)Y(p_i)\\
 &\le g(t)-(1-t)Y(t)g'(t),
 \end{aligned}
```
where $`p_i`$ are the tilted frequencies. For the lower bound use
(6) and $`J\ge0`$. For the upper bound the mean deficit is $`Lg(t)`$
plus the information in the marks. Use the bit estimate (5) of that
representation and concavity of $`x\mapsto (1-x)Y(x)`$, with value
zero at one. In the variable $`v=Y(t)`$ put $`f(v)=g(1-e^{-v})`$. Thus
```math
-(f(v)/v)'\ge \frac1{\kappa}\frac{e^{-v}-(1-c)}{v^2}.
```
Integration up to $`Y(c)`$, using nonnegativity, proves (8) for
$`d<r<c`$. If $`0<r=d`$ take a limit from above, and if $`r<d`$ there
is no such law.

The same weights satisfy a finite moment inequality. Let
$`Z_k=\mathbb E_U(1-W)^k`$ for integers $`k\ge0`$. Whenever $`Z_k>0`$,
```math
\frac{Z_{k+1}}{Z_k}\le 1-c-\frac{\kappa}{L}\log Z_k .         \tag{9}
```
In fact draw a uniform row and $`k`$ independent points of law $`w`$,
independent of that row. Condition jointly on all sampled points
being absent, an event of probability $`Z_k`$. The new row law is
weighted by $`(1-W)^k`$, so its mean of $`W`$ is $`1-Z_{k+1}/Z_k`$.
Given the sampled points the row is uniform on a union-closed
subfamily. Its mean deficit $`\mathbb E I`$ is at most $`-\log Z_k`$
by the relative entropy chain rule, since the latter is the deficit
of the joint law from the original independent law. Apply (6) again
and discard $`J\ge0`$ to obtain (9). In particular taking $`k=1`$ gives,
for $`b=\mathbb E_U W<1`$,
```math
\operatorname{Var}_U W\le
 (1-b)\left(b-c+\frac{\kappa}{L}Y(b)\right).
```

### The gap for increasing laws and their mixtures

Assume now that $`c<1/2`$. The quantitative gap and
[large upper sets](large-upper-sets.md) extend from uniform counting
to increasing laws, with the entropy of the law as the size parameter.
Let $`P`$ be increasing on a union-closed support $`F`$ with
$`H=H(P)>0`$. Redefine $`a=\max_i P(X_i=1)`$ and $`\epsilon=a-c`$.
Then $`a>c`$, and as $`a\to c`$,
```math
H\longrightarrow\infty,\qquad
 \epsilon H=\Omega_c(\log H).                               \tag{10}
```
In addition, there exist $`\delta,C_1>0`$ depending only on $`c`$ such
that for $`\epsilon`$ sufficiently small, every probability vector
$`w`$ supported on points of $`P`$-frequency at least $`c-\delta`$ satisfies
```math
-\log P(w\cdot X\ge1/2+\delta)\le C_1(1+\epsilon H).           \tag{11}
```
There is one law increasing on $`F`$ giving all these points frequency
at least $`1/2+\delta`$ at relative entropy cost at most $`C_1(1+\epsilon H)`$
from $`P`$. Indeed condition $`P`$ on each indicated upper event, then
apply finite-dimensional minimax and convexity of relative entropy.

More generally let $`\rho`$ be a random law on $`F`$, increasing on its
own union-closed support. Let $`\mu=\mathbb E\rho`$ be its mixture
law and put
```math
d=\mathbb E D(\rho\Vert P),\quad C=-\mathbb E_\mu\log P(X),
 \quad \tau=(\max_i\mathbb E_\mu X_i-c)_+ .
```
Uniformly over all such choices, as $`a\to c`$,
```math
d+\tau C=\Omega_c(\log(1/\epsilon)).                        \tag{12}
```
Thus for uniform $`P`$ and mixture frequencies at most $`c`$, every
such representation incurs the mean entropy deficit
$`\log|F|-\mathbb E H(\rho)=\Omega_c(\log(1/\epsilon))`$.

First $`a\ge c`$ follows from [the finite powers](#finite-powers)
since the marginal law on each copy tends to $`P`$. Fix a set $`S`$ of
labels. Write $`P_S,\mu_S`$ for the pattern laws, $`H_S=H(\mu_S)`$,
and $`D_k`$ for the expected negative log probability under $`P_S`$
of the OR of $`k`$ independent patterns of law $`\mu_S`$.

In (2) draw $`\rho`$, sample a pattern according to $`\rho`$ and use
the conditional law in its fibre. Its support is union-closed and
the law is increasing there. Use this input with probability
$`v=c/(c+\tau)`$ and the singleton empty row otherwise. The average
bit frequencies are at most $`c`$. In $`t`$ independent draws let $`N_t`$ count the original
inputs, so $`N_t`$ has binomial law with parameters $`t,v`$. If
$`N_t=k\ge1`$, any feasible output $`Y`$ belongs to $`F`$ and its pattern
is the OR of the $`k`$ sampled patterns. Thus
```math
H(Y)=-\mathbb E\log P(Y)-D(\mathcal L(Y)\Vert P),
```
where the law is for the fixed list. The second term being subtracted
is at least the negative log probability of the output pattern.
The first term averages to at most $`C`$ conditional on $`N_t=k`$.
Indeed the output stochastically dominates the first original
prescribed law, $`\log P`$ is increasing, and that prescribed law
averages back to $`\mu`$. When $`N_t=0`$ the output is constant, even if
$`F`$ lacks the empty row. The single-input entropy is
$`v(C-d-\mathbb E H(\rho_S))\ge v(C-d-H_S)`$ by concavity. Since
$`D_1\ge H_S`$, (2) gives
```math
\begin{aligned}
 \sum_{t\ge2}\beta_t
   \sum_{k=2}^t\Pr(N_t=k)(D_k-H_S)
 &\le (1-G(1-v)-v)(C-H_S)+vd\\
 &\le (1-v)C+vd .
 \end{aligned}
\tag{13}
```

First take $`\rho=P`$. For $`S`$ a single most frequent point and $`a<1/2`$,
```math
D_k-H_S\ge a(1-a)\log((1-a)/a)>0\qquad(k\ge2).
```
Since $`\Pr(N_t\ge2)\ge v^2`$, this rules out $`a=c`$ and gives
$`\epsilon H=\Omega_c(1)`$ as $`a\to c`$.

Now take $`\delta`$ from the [exact-pattern estimate](large-upper-sets.md#sampling-exact-patterns).
Whenever $`w`$ uses labels of $`\mu`$-frequency within $`\delta`$ of $`c`$,
put $`K=-\log P(w\cdot X\ge1/2+\delta)`$. If $`K`$ exceeds a fixed
constant, sample the list of $`\lfloor K/(1+b_T)\rfloor`$ labels
independently with weights $`w`$ as in that estimate and let $`S`$ be
its distinct labels. As in the [two-law argument](equal-readings.md#large-upper-sets-for-laws-of-nearly-full-entropy),
the estimate gives $`\mathbb E_S(D_k-H_S)\ge\gamma' K`$ for all
$`k\ge2`$ and some fixed $`\gamma'>0`$. The exponential moment uses $`P`$
and the independent input patterns use $`\mu`$. Repetitions do not
change the pattern entropy or probability, and for $`k\ge T`$ the
output pattern has weight at least that of the first $`T`$ inputs.
Averaging (13) gives $`K=O_c(1+d+\tau C)`$ since $`v\ge c`$.
Taking $`\rho=P`$ proves (11).

For (12) we construct weights giving a rare upper event. Use any
finite mixture of the prescribed laws with probability half,
otherwise using $`P`$. For the new mixture the cross entropy and
mean relative entropy are $`C_0=(H+C)/2`$ and $`d_0=d/2`$.
If its maximum mean frequency $`b`$ is below $`c`$, keep it with
probability $`v=q/(1-b)`$ and use the top singleton otherwise.
Unless this last symbol was drawn, output entropy averages to at
most $`C_0`$, again by domination of the first prescribed law
and monotonicity of $`\log P`$. Hence
```math
v(C_0-d_0)\le G(v)C_0,\qquad
 d_0\ge(1-v)C_0\ge(c-b)H/2 .
```
Thus $`b\ge c-d/H`$ in either case. The maximum mean frequency before
mixing with $`P`$ was at least $`c-\epsilon-2d/H`$. As in (6), separation
gives one probability vector $`w`$ such that for $`W=w\cdot X`$
```math
\mathbb E_\rho W\ge c-\epsilon-2D(\rho\Vert P)/H
```
for every individual prescribed law.

Near $`c`$ all $`P`$-frequencies are below one half. Apply this bound
to $`P(\cdot\mid X_i=0)`$ for each $`i`$, with relative entropy at most
$`Y(a)`$. Multiplying by $`w_i P(X_i=0)`$ and summing gives
```math
\operatorname{Var}_P W
 \le(1-\mathbb E_P W)(\mathbb E_P W-c+\epsilon+2Y(a)/H)
 =O_c(\epsilon),
```
using $`\epsilon H=\Omega_c(1)`$. In particular the top row has
$`P`$-probability $`O_c(\epsilon)`$ by Chebyshev and has largest
probability by monotonicity. Thus $`C\ge\log(1/\epsilon)-O_c(1)`$.

It suffices in (12) to treat $`d\le\log(1/\epsilon)`$ and sufficiently
small $`\tau`$. We have $`\mathbb E_\mu W\ge c-\epsilon-2d/H`$.
The weight of labels of $`\mu`$-frequency below $`c-\delta`$ is at
most $`(\tau+\epsilon+2d/H)/\delta`$. Removing these labels and
renormalizing changes $`W`$ uniformly by less than $`\delta/2`$ for
small enough $`\tau,\epsilon`$. The new weights use only labels of
$`\mu`$-frequency within $`\delta`$ of $`c`$. Chebyshev gives upper-event
probability $`O_c(\epsilon)`$ under $`P`$, so the bound for $`K`$ proves
(12). Specializing to $`\rho=P`$ gives
$`\epsilon H=\Omega_c(\log(1/\epsilon))`$. This implies (10),
as is seen by considering $`\epsilon\le H^{-1/2}`$ and its complement.


---

[References](../references.md) · [Reproducible certificates](../code/README.md)
