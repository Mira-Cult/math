# Projections and sparse records near the abundance infimum

[Back to the collection overview](../README.md)


We prove restrictions on families and laws approaching the frequency
infimum in Frankl's union-closed sets conjecture. The proof uses the
[universal distribution](random-families.md) and the
[negative-cylinder estimate (15)](equal-readings.md#large-upper-sets-for-laws-of-nearly-full-entropy).
Logarithms are natural.

Assume the abundance infimum $`c`$ is below one half. Set
```math
u=1-2c,\qquad p=c+u/16,\qquad q=1-p=1/2+7u/16.
```
Use the [bound](../paper/paper.pdf) $`c\ge2/5`$. Let $`X`$ have law $`\nu`$ on a
finite union-closed family $`\mathcal F`$ with $`L=\log|\mathcal F|\to\infty`$.
Assume
```math
H(X)=L-o(L),\qquad \max_i\Pr(i\in X)\le c+o(1).
```
The next two conclusions still hold when the maximum marginal condition is relaxed to
```math
\sum_{i:\Pr(i\in X)>c+\delta} H(X_i\mid X_{\lt i})=o(L)
 \quad\text{for every fixed }\delta>0                                \tag{1}
```
in a fixed order of the ground set, allowed to vary with $`\mathcal F`$. Here $`X_i`$
denotes the membership bit. In particular any fixed number of exceptional labels
are allowed.

**Projections.** Take any ordered subset $`S`$ of labels with marginals at most
$`p`$. Under the original hypotheses this includes all labels eventually. Use the
order of $`S`$ to define
```math
Z_i=\Pr(X_i=0\mid X_j,\ j\text{ earlier in }S),\qquad
 d_i=\sum_{k\ge2}\frac{(\mathbb E[Z_i-Z_i^k])^2}{k(k-1)}.
```
Then
```math
\frac u4 H(X_S)\le 15\sum_{i\in S} d_i+o(L).                      \tag{2}
```
Consequently $`S`$ has a subset $`A`$ of at most $`O_c(L)`$ labels with
$`H(X_A)\ge b_c H(X_S)-o(L)`$ for a constant $`b_c>0`$. No bound on the cardinality
of the projection is needed.

**Sparse records.** For a finite index set $`I`$ let $`B(x)\subseteq I`$ satisfy
```math
B(x\cup y)=B(x)\cup B(y),\qquad \Pr(i\in B(X))\le p\quad(i\in I).
```
Suppose a record $`R(x)\subseteq I\setminus B(x)`$ satisfies
```math
R(x)\setminus B(y)\subseteq R(x\cup y)\qquad(x,y\in\mathcal F).     \tag{3}
```
Require either $`|R(x)|\le C L`$ for every $`x`$ and some fixed $`C`$, or
$`R(x\cup y)\subseteq R(x)\cup R(y)`$ for every $`x,y`$. Then
```math
\mathbb E|R(X)|=o(L)\quad\Longrightarrow\quad H(R(X))=o(L).        \tag{4}
```
For example, with $`I`$ a list of pairs $`(J_i,K_i)`$ of subsets of the ground, take
$`B(x)=\{i:x\cap K_i\ne\varnothing\}`$ and
$`R(x)=\{i:x\cap J_i\ne\varnothing,\ x\cap K_i=\varnothing\}`$. The second
alternative always holds. This handles sparse failures of implications, with no
size restriction on $`I`$ or the largest possible number of failures.

## Comparing the entropies of records

Let $`\beta`$ be the probability distribution from the universal theorem. We need
only the first five masses, since
```math
\sum_{t=2}^6\beta_t t q^{t-1}\ge 1+u/4.                             \tag{5}
```
Indeed $`t q^{t-1}\ge 2q-(t-2)/4`$ for $`2\le t\le6`$. For $`3\le t\le5`$ the
difference increases with $`q\ge1/2`$ and is nonnegative at $`1/2`$. For $`t=6`$ use
$`6/32\ge2q-1`$ since $`q\le47/80`$. The right side is nonpositive for $`t\ge7`$. Thus
the sum is at least $`2q-(1/c-2)/4\ge 1+u/4`$, using $`\sum t\beta_t\le1/c`$.

We give a common construction for both assertions. In (2) use $`R(x)=x\cap S`$ with
$`B(x)=\varnothing`$. In (4) when $`R(x\cup y)\subseteq R(x)\cup R(y)`$ use the given
record. In these two cases write $`r(x)=R(x)`$ and $`F_z=\{x\in\mathcal F:R(x)=z\}`$.
These fibres are union-closed by (3) and the extra inclusion.

In the remaining case of (4) choose integers $`s=o(L)`$ with $`\Pr(|R(X)|>s)=o(1)`$,
possible by Markov's inequality. Put $`r(x)=R(x)`$ if $`|R(x)|\le s`$ and
$`r(x)=\varnothing`$ otherwise. This costs at most $`o(L)`$ in entropy by specifying
the exceptional event and then the entire exceptional row. For $`|z|\le6s`$ use
```math
F_z=\{x\in\mathcal F:z\subseteq R(x)\}.
```
These families are union-closed by (3). A row lies in at most
```math
\sum_{j=0}^{6s}\binom{\lfloor CL\rfloor}{j}=\exp(o(L))
```
such families, by the binomial entropy bound. In all cases $`x\in F_{r(x)}`$ and
$`\sum_z |F_z|\le\exp(L+o(L))`$.

For $`t`$ independent rows $`X_1,\ldots,X_t`$ of law $`\nu`$ define
```math
Q_t=\left(\bigcup_{j=1}^t r(X_j)\right)\setminus
       \left(\bigcup_{j=1}^t B(X_j)\right).
```
Within this construction subscripts on $`X`$ index independent rows. We claim
```math
\sum_{t=2}^6 \beta_t H(Q_t)\le H(r(X))+o(L).                         \tag{6}
```

Sample $`k`$ independent rows, with $`k`$ large and fixed for now. Write $`r_j=r(X_j)`$
and observe the data $`W`$ consisting of all $`r_j`$ together with the bits of each
$`B(X_j)`$ on $`T=\bigcup_{j=1}^k r_j`$. In the projection case the extra bits are
constant. In the sparse cases their mean number is at most
$`k^2\mathbb E|R(X)|=o(L)`$. Given $`W`$ the rows are independent with laws $`\rho_j`$,
since the extra conditions act separately once the records are fixed. Intersect
$`F_{r_j}`$ with the conditions on the extra bits for row $`j`$, calling the
resulting family $`A_j`$. It is union-closed by the union identity for $`B`$ and
contains the support of $`\rho_j`$.

For each $`j`$ we have
```math
L-\mathbb E H(\rho_j)\le H(r(X))+o(L),\qquad
 \mathbb E[\log |A_j|-H(\rho_j)]=o(L).                               \tag{7}
```
Fix the records of the other rows. The record and extra bits of row $`j`$ partition
the $`j`$th row space into cells of probabilities $`w_{z,b}`$, with $`z`$ the record
and $`b`$ the extra bits. The other rows' extra bits give no further information on
$`X_j`$. The entropy of the partition after averaging over other records is at most
$`H(r(X))+o(L)`$, giving the first estimate. Write $`A_{z,b}`$ for the corresponding
families $`A_j`$. For given $`z`$ the extra bits index disjoint families. Thus the
conditional expectation of the second difference is
```math
\sum_{z,b} w_{z,b}\log\frac{|A_{z,b}|}{w_{z,b}}-H(\nu)
 \le\log\sum_{z,b}|A_{z,b}|-H(\nu)\le L+o(L)-H(\nu).
```
This proves (7).

### Controlling frequencies

Fix $`0<\delta<1`$ with $`k\ge2/\delta`$. For the given data project away, for all
$`j`$ together, those labels $`i`$ with
```math
k^{-1}\sum_{j=1}^k\Pr_{\rho_j}(i\in X)>c+2\delta.
```
Denote the projection by $`\pi`$. For each $`j`$,
```math
\mathbb E[H(\rho_j)-H(\pi\rho_j)]\le e^{-k\delta^2/2}L+o(L).        \tag{8}
```
Indeed, for a label of original marginal at most $`c+\delta`$, even conditional on
the entire $`X_j`$ the probability of erasure is at most $`e^{-k\delta^2/2}`$.
Erasure implies
```math
\mathbb E\left[\sum_{h\ne j}(1_{i\in X_h}-\Pr(i\in X))\mid W,X_j\right]
 > k\delta-1\ge k\delta/2
```
by conditional independence. Conditional on $`X_j`$, Jensen for the exponential
bounds this tail by the Chernoff bound for the sum of the $`k-1`$ independent
centered bits, at most $`\exp[-2(k\delta/2)^2/(k-1)]`$. The centered log moment
generating function of a bit is at most $`v^2/8`$ at argument $`v`$, since its second
derivative is a Bernoulli variance.

Projection loses at most the sum of the erased chain entropies under $`\rho_j`$, in
the order of (1). Each term is bounded by the expectation given $`W`$ of the
corresponding negative log conditional probability under $`\nu`$, evaluated at
$`X_j`$, by the cross-entropy inequality. Multiply by the erasure indicator and use
the preceding bound conditional on $`X_j`$. For high marginal labels use
probability one instead. Summing and applying (1) proves (8).

For fixed $`W`$, choose $`j`$ uniformly. Apply (15) of the negative-cylinder argument
to $`\pi A_j`$ and law $`\pi\rho_j`$ with accuracy $`\delta`$. We obtain a random
nonempty union-closed subfamily $`C`$ of $`\pi A_j`$. Its mean frequencies given $`W`$
are at most $`c+3\delta`$ after averaging over $`j`$. If necessary view all projected
families as families on the original ground with erased labels absent. By
(7)–(8),
```math
\begin{aligned}
 \mathbb E[\log|\pi A_j|-H(\pi\rho_j)] &\le e^{-k\delta^2/2}L+o(L),\\
 L-\mathbb E\log|C| &\le H(r(X))+(2+1/\delta)e^{-k\delta^2/2}L+o(L).
 \end{aligned}
```
Choose $`\delta\downarrow0`$ and $`k\to\infty`$ sufficiently slowly along a diagonal,
first taking $`k`$ large for each fixed $`\delta`$ and then taking $`L`$ large. Mix in
the singleton family $`\{\varnothing\}`$ with probability $`3\delta/(c+3\delta)`$.
This gives a random family $`D`$ with all mean frequencies at most $`c`$ conditional
on $`W`$ and
```math
L-\mathbb E\log|D|\le H(r(X))+o(L).                                 \tag{9}
```

### Restrictions on the possible outputs

Take $`t`$ independent copies of $`D`$ given the same data $`W`$. Unless all draws are
the added singleton family, every possible union lies in $`\pi\mathcal F`$. Thus
```math
D_t=L-\mathbb E_W L_t(D\mid W)\ge0
```
for all $`t`$, in the notation of the universal theorem. For $`2\le t\le6`$, with
probability $`1-o(1)`$ all draws use original symbols and distinct indices $`j`$.
This event is independent of the sampled rows. Relabel the selected indices
$`1,\ldots,t`$. Then every possible output lies in $`\pi F_{Q_t}`$. Indeed the extra
bits determine the surviving indices in $`Q_t`$, and (3) ensures they persist in
every possible union before projection. In the exact fibre cases no new indices
arise. Thus even if the record is unreadable after projection, the number of
possible outputs is at most $`|F_{Q_t}|`$.

Averaging on this event gives mean deficit at least
```math
L-\mathbb E\log|F_{Q_t}|\ge H(Q_t)-o(L)
```
by $`\sum_z |F_z|\le\exp(L+o(L))`$ and the log-sum inequality. Since
$`H(Q_t)\le tL`$, we obtain $`D_t\ge H(Q_t)-o(L)`$. Apply the universal inequality
given $`W`$ and then average. The common choice of $`\beta`$ gives
$`\sum_{t=2}^6\beta_t D_t\le D_1`$, so (9) proves (6).

## The projection and sparse estimates

For projections $`Q_t`$ is the coordinatewise OR of $`t`$ independent patterns. In
the chain rule condition on all $`t`$ input prefixes in $`S`$, giving at label $`i`$ a
lower bound $`\mathbb E h(Z_1\cdots Z_t)`$ for independent copies of $`Z=Z_i`$, with
$`h`$ binary entropy. Put $`v=\mathbb E Z\ge q`$, $`b_k=\mathbb E Z^k`$ and
$`e_i=\mathbb E h(Z)`$. Expanding $`h(z)=-z\log z+z-\sum_{k\ge2}z^k/[k(k-1)]`$,
```math
t v^{t-1}e_i-\mathbb E h(Z_1\cdots Z_t)
 =\sum_{k\ge2}\frac{(t-1)v^t-tv^{t-1}b_k+b_k^t}{k(k-1)}
 \le \binom t2 d_i.
```
The last inequality is Taylor's bound for the second derivative of $`x^t`$ on
$`[0,1]`$. Sum over sites and apply (5)–(6) to obtain (2).

For $`D(z)=2z h(z)-h(z^2)`$, the same identity with $`t=2`$ and constant $`Z=z`$ shows
$`D(z)\ge0`$. The triangle inequality in the square summable sequence norm gives
$`d_i\le(\mathbb E\sqrt{D(Z_i)})^2`$. We have $`D(z)\le2h(z)`$ and $`D(z)/h(z)\to0`$ at
both endpoints, using $`h(v)=v\log(1/v)+O(v)`$ as $`v\downarrow0`$. Hence
$`d_i=o(e_i)`$ uniformly as $`e_i\to0`$. Indeed on sufficiently small endpoint
neighborhoods $`\mathbb E\sqrt{D(Z_i)}`$ restricted there is at most
$`\epsilon\sqrt{e_i}`$ and away from them it is $`O_\epsilon(e_i)`$. Take $`A`$ to be
the sites with $`e_i\ge\eta(c)`$ for a sufficiently small constant $`\eta(c)>0`$.
Then $`|A|\le L/\eta(c)`$ and since $`d_i\le2e_i`$ everywhere, (2) gives
$`H(X_A)\ge\sum_{i\in A} e_i\ge b_c H(X_S)-o(L)`$.

For sparse records set $`M=\mathbb E|r(X)|=o(L)`$. Write
$`S_j=r(X_j)\setminus\bigcup_{h\ne j} B(X_h)`$, so $`Q_t=\bigcup_j S_j`$. Each $`S_j`$
restricts $`r(X_j)`$ to an independent random mask retaining each index with
probability at least $`q^{t-1}`$. Condition on the mask and use the entropy chain
rule in a fixed order to get $`H(S_j)\ge q^{t-1}H(r(X))`$. Moreover
$`H(S_j\mid r(X_j))\le M\log2`$ and $`H(S_j\mid Q_t)\le tM\log2`$ as $`S_j`$ is a
subset of either record. By independence of the input records,
```math
\begin{aligned}
 H(Q_t)&\ge\sum_{j=1}^t I(r(X_j);Q_t)\\
 &\ge\sum_{j=1}^t [H(S_j)-H(S_j\mid r(X_j))-H(S_j\mid Q_t)]\\
 &\ge t q^{t-1} H(r(X))-t(t+1)M\log2 .
 \end{aligned}
```
Together (5)–(6) now give $`H(r(X))=o(L)`$ and hence (4).

## Compression under a bound on prediction errors

Return to the original maximum marginal assumption. In some order of all labels
suppose either of the following holds.

* Each bit is predicted by the OR of any prescribed earlier bits, possibly an
empty OR. The expected total number of errors is at most $`CL`$.
* There is a record $`P(x)`$ of omitted labels with $`|P(x)|\le CL`$ on all rows and
$`P(x)\setminus y\subseteq P(x\cup y)`$. Each bit $`X_i`$ is determined by the
earlier bits and $`1_{i\in P(X)}`$.

Then for every $`\epsilon>0`$ there is $`K=K(C,c,\epsilon)`$ such that for all
sufficiently late terms some projection onto at most $`KL`$ labels carries a law of
entropy at least $`(1-\epsilon)L`$ with maximum marginal at most $`c+\epsilon`$. The
law may differ from the original projected law.

For example, the first hypothesis applies to any spanning forest of the labels
with $`O(L)`$ roots and $`O(L)`$ total disagreement probability on its edges,
predicting each nonroot from its parent. The second holds for families of height
$`O(L)`$, as shown below.

### Thinning the record

Suppose to the contrary we have a sequence failing the conclusion at bounds $`KL`$
with $`K\to\infty`$ and $`K\le L`$. Write $`a=\max_i\Pr(i\in X)`$. In the OR case set
aside as roots all sites whose error probability exceeds $`(p-c)/2`$, numbering
$`O(L)`$. On the remaining sites use a record $`R_i`$ specifying agreement or one of
the two orientations of error. This is the pair of implication failures between
the label and the predictor. The two blocker events have probabilities at most
$`p`$ eventually. In the omitted-label case use $`R_i=1_{i\in P(X)}`$ and no roots,
with blocker $`X_i=1`$. In both cases $`R_i=0`$ means no error or mark. The sum of
probabilities of nonzero records is at most $`CL`$. On any set of sites with this
sum $`o(L)`$ the entire record has entropy $`o(L)`$ by (4), using the two oriented
implication indices at each OR site.

Put $`s=1/\sqrt{\log K}`$. For some set of record sites $`S`$,
```math
\sum_{i\in S}\Pr(R_i\ne0)\le3CsL,\qquad
 \sum_i H(R_i\mid R_S)\le 3L/s.                                      \tag{10}
```
Indeed, select each record site independently with probability $`t`$, writing $`S_t`$
for the selected sites. Differentiating the finite polynomial
$`g(t)=\mathbb E H(R_{S_t})`$ gives
$`g'(t)=\sum_i\mathbb E H(R_i\mid R_{S_t\setminus\{i\}})`$, decreasing by
conditioning. Thus
$`\mathbb E\sum_i H(R_i\mid R_{S_s})\le g'(s)\le g(s)/s\le L/s`$. Markov's
inequality for both sums gives (10), so $`Z=R_S`$ has entropy $`o(L)`$.

### A mixture of conditional laws

Write $`\rho_z`$ for the conditional law of $`X`$ given $`Z=z`$,
$`b_i(z)=\Pr_{\rho_z}(R_i\ne0)`$. Put $`k=\lceil K^{1/4}\rceil`$, $`\eta=K^{-1/4}`$ and
$`\delta=K^{-1/16}`$. Sample $`k`$ independent copies $`Z_1,\ldots,Z_k`$ of $`Z`$ and let
$`\tau=k^{-1}\sum_j\rho_{Z_j}`$, $`v_i=\Pr_\tau(i\in X)`$. Mark a record site if
$`b_i(Z_j)>\eta`$ for some $`j`$. The expected number marked is at most
$`kCL/\eta=o(KL)`$. For the unmarked sites,
```math
\mathbb E\sum_{i\text{ unmarked}}\Pr_\tau(R_i\ne0)
 \le \sum_i\mathbb E[b_i(Z)1_{b_i(Z)\le\eta}]
 \le \frac{\sum_i H(R_i\mid Z)}{\log(1/\eta)}
 \le\frac{3L}{s\log(1/\eta)}=o(L).                                  \tag{11}
```

In the prediction order put $`e_i(\tau)=H_\tau(X_i\mid X_{<i})`$. We have
```math
\mathbb E[L-H(\tau)]=o(L),\qquad
 \mathbb E\sum_{i:v_i>a+\delta}e_i(\tau)=o(L).                        \tag{12}
```
The first follows from concavity and $`H(Z)=o(L)`$. For the second, the nonnegative
differences $`e_i(\tau)-k^{-1}\sum_j e_i(\rho_{Z_j})`$ sum to at most $`\log k=o(L)`$
by conditioning on the mixture index. Given one $`Z_j`$, the probability that
$`v_i>a+\delta`$ is at most $`e^{-k\delta^2/2}`$ for large $`K`$ by the same Chernoff
bound as in (8) on the other $`k-1`$ independent variables in $`[0,1]`$. Their
centered log moment generating functions satisfy the same bound by convexity of
the exponential. Multiply by $`e_i(\rho_{Z_j})`$ and sum. This proves (12). Fix
samples satisfying all four estimates on losses and counts simultaneously, by
Markov applied to the sum of the corresponding normalized quantities.

### Retaining the sites

Call a site good if it is unmarked, is not a root and has $`v_i\le a+\delta`$. Its
probability of nonzero record under $`\tau`$ is at most $`\eta`$. Hence in the OR
case its predictor has mean at most $`a+\delta+\eta\le p`$ for large terms. All
blockers on good sites have probability at most $`p`$ under $`\tau`$. The relaxed
hypothesis (1) for $`\tau`$ follows from (12) since $`a+\delta\le c+o(1)`$. Thus (4)
under $`\tau`$ and (11) give entropy $`o(L)`$ for all good records together.

Retain precisely the marked labels and roots with $`v_i\le a+\delta`$, numbering
$`o(KL)`$. Reveal their bits and the good records, then read all coordinates in
order. Every good bit is determined by its record and the earlier bits. The
remaining sites with $`v_i>a+\delta`$ together cost $`o(L)`$ by (12), since further
conditioning only decreases the chain entropies. Thus the retained projection
under $`\tau`$ has entropy $`L-o(L)`$ with all marginals at most $`c+o(1)`$, a
contradiction.

### Bounded height

For any fixed label order take
```math
P(x)=\{i\notin x:\exists y\in\mathcal F,\ y_{\lt i}=x_{\lt i},\ i\in y\}.
```
Union of a witness with a row missing $`i`$ proves
$`P(x)\setminus y\subseteq P(x\cup y)`$. A prefix admitting a one uses a zero
exactly when marked, giving the sequential decoding. Also $`|P(x)|`$ is at most the
maximum strict length of a chain in $`\mathcal F`$. Indeed after each prefix take
the largest row missing all labels absent from $`x`$ in that prefix. It exists by
unions and the presence of $`x`$ among the candidates. At a marked site a witness
was available before imposing that absence, so the largest row strictly shrinks.
This proves the stated bounded-height example.


---

[References](../references.md) · [Reproducible certificates](../code/README.md)
