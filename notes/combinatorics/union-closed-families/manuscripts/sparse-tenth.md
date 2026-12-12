# Sharp entropy for inclusion probabilities at most one tenth

[Back to the collection overview](../README.md)


This extends the [analytic bound for r ≤ 1/100](sparse-laws.md)
by constructing dependent unions. The [integer verifier](../code/README.md#sparse-entropy-bound)
covers the finite inequalities. The unrestricted threshold in
Frankl's union-closed sets conjecture remains open.

Let $`h(u)=-u\log u-(1-u)\log(1-u)`$, with natural logarithms and continuous
endpoint conventions. Write $`C=\log2`$.

**Theorem.** Let $`\mathcal F`$ be a finite union-closed family of finite sets with
nonempty union and $`X`$ any probability law on $`\mathcal F`$. Suppose every element
of the union belongs to $`X`$ with probability at most $`r`$, where $`0<r\le 1/10`$.
Then
```math
H(X)\le \frac{h(r)}C\log|\mathcal F|. \tag{1}
```
Equality holds precisely when $`\mathcal F`$ consists of all unions of disjoint
nonempty blocks and $`X`$ includes those blocks independently with probability $`r`$.

The empty union of blocks is included. By the [same minimax argument](sparse-laws.md#a-lower-tail-with-point-weights), the sharp weighted
lower-tail exponent $`h(r)/C`$ also holds up to $`1/10`$. If (1) were known for every
$`0<r<1/2`$, the half threshold would follow by taking $`X`$ uniform. The argument
below leaves this extension open.

## Forecasts and products

First suppose all omission probabilities equal $`q=1-r`$ with $`.9\le q\le.95`$.
Write $`d=-\log q`$ and $`k=\lfloor C/d\rfloor`$, so $`6\le k\le13`$. Order the
coordinates. The omission forecast at one coordinate is the probability $`x`$ of
omission given the preceding bits of one sample. Put $`e=\mathbb E h(x)`$. Define
```math
A(v)=e^v h(e^{-v}),\qquad A(0)=0.
```
As $`0\le e\le h(q)`$, there is a unique $`v\in[0,d]`$ with $`e=qA(v)`$. Set $`z=e^{-v}`$.

We will construct a union $`U`$ of dependent samples of $`X`$ for which the
conditional entropy contribution at this coordinate is at least
```math
\frac C{h(q)}e=C\frac{A(v)}{A(d)} . \tag{2}
```
It will be strictly larger for $`0<v<d`$, uniformly on closed subintervals of
$`(0,d)`$ with $`q`$ fixed. We may condition each union bit on all preceding bits of
all input samples, as they determine the preceding union bits. We can condition
also on fresh auxiliary variables at the coordinate. Thus (2) sums by the entropy
chain rule to $`H(U)\ge C H(X)/h(q)`$, which proves (1) since $`U\in\mathcal F`$.

Here are the scalar facts we use. For $`u>0`$,
```math
A'(u)=e^u\log(1/(1-e^{-u}))=\sum_{j\ge0}\frac{e^{-ju}}{j+1},\qquad
 0<-A''(u)=\frac1{1-e^{-u}}-A'(u)\le\frac{1}{e^u-1}\le\frac1u.
```
In particular $`A`$ is increasing and concave, and $`A'`$ is log-convex by Hölder's
inequality. Also $`B(u)=uA'(u)/A(u)`$ decreases strictly on $`(0,C]`$. Indeed, as in
[Ho26](../references.md), §2, (7)–(8), for $`p=e^{-u}`$ one has
```math
1/B(u)=\frac{h(p)}{\log p\log(1-p)}
       =\int_0^1[p^a+(1-p)^a]\,da,
```
which is symmetric and strictly concave in $`p`$.

We use the independent product estimate of [YZ26](../references.md), Lemma 3.4,
p. 6, attributed there to Pebody. In the form needed here, if $`Z`$ is the product
of $`l`$ independent copies of $`x`$ independent of $`M\in[0,1]`$, then
```math
\mathbb E h(MZ)\ge(q/z)^l\mathbb E h(z^l M). \tag{3}
```
To see this, tilt the law of each $`x`$ by the density $`x/q`$, and write $`b=-\log x`$
under the tilted law. Thus $`\mathbb E A(b)=A(v)`$ under this law. For fixed $`M>0`$,
the original expectation of $`h(MZ)/(Mq^l)`$ equals the tilted expectation of
$`A(-\log M+\sum b_j)`$. For $`c\ge0`$ the function $`u\mapsto A(A^{-1}(u)+c)`$ is
convex, since $`A'(b+c)/A'(b)`$ increases in $`b`$ by log-convexity. Apply Jensen's
inequality in each variable. The argument includes $`M=0`$ by continuity and holds
for any positive mean $`q`$.

## A correlated pair and independent extra samples

Define $`\lambda(q)=-q h'(q)/h(q)`$. First assume $`\lambda(q)\ge k`$. Generate two
samples with separate forecasts $`x,y`$ sequentially. At each coordinate use a
common uniform random number with probability $`\eta`$, and independent uniforms
otherwise, comparing with the respective forecasts. The parameters $`\eta`$ are
deterministic functions of $`q,v`$ specified below. All new coins and uniforms are
independent of the past. Each sample has the required law. The conditional
probability that both omit is
```math
M=(1-\eta)xy+\eta\min(x,y).
```
Conditional on the past common coins and shared uniforms, the two histories are
independent with identical law. Take $`l=k-1`$ further independent samples
independent of this pair. Their product forecast is $`Z`$ in (3).

### Calibration when $`z^{k+1}\le1/2`$

Choose $`\eta\in[0,1]`$ so that $`z^{k-1}M(z,z)=1/2`$. This is possible since
$`z^k\ge q^k\ge1/2`$. Write $`D(a\Vert b)`$ for binary relative entropy and
$`L_b=-\log(1-b)`$. The normalized divergence estimate proved below gives
```math
C-h(z^{k-1}M)\le \frac C{L_z}\big[D(x\Vert z)+D(y\Vert z)\big]. \tag{4}
```
Indeed $`M/M(z,z)`$ is a convex combination of $`(x/z)(y/z)`$ and $`\min(x/z,y/z)`$, so
(4) follows by convexity from that estimate and its one-variable case.

Since $`e=(q/z)h(z)`$, the mean divergence in either variable is $`(1-q/z)L_z`$.
Combining (3) and (4), the ratio of the lower bound to (2) is at least
```math
(q/z)^{k-2}(2q/z-1)\frac{h(q)}{h(z)} .
```
This equals one at $`z=q`$ and is strictly larger for $`z>q`$. Its logarithmic
derivative in $`\log z`$ is $`\lambda(z)-(k-2)-2q/(2q-z)`$. This is nonnegative at
$`q`$ and strictly increasing, since $`\lambda'(z)\ge1/((1-z)h(z))`$ and
$`2q/(2q-z)^2\le2/.8^2`$.

### Independent innovations when $`z^{k+1}\ge1/2`$

Set $`\eta=0`$ here. At the shared boundary both choices agree. Write $`b_0=C/(k+1)`$
and $`R=2C/A(b_0)`$. Thus $`0\le v\le b_0<d`$. Conditional on the past common
randomness, write $`m`$ for the conditional mean of $`x`$ and define $`b`$ by
$`\mathbb E[h(x)\mid\text{common randomness}]=m A(b)`$. Take $`b=0`$ when $`m=0`$. By
concavity of $`h`$ we have $`m\le e^{-b}`$. Put $`w=m/q`$. Then
```math
\mathbb E w=1,\qquad \mathbb E[w A(b)]=A(v),\qquad
 0\le w\le(10/9)e^{-b}.
```
Applying (3) to the $`l`$ independent forecasts and again to $`x,y`$ under their
conditional law gives
```math
\mathbb E h(MZ)\ge q^{k+1}\mathbb E\big[w^2 A((k-1)v+2b)\big].
```
We claim that
```math
\mathbb E\big[w^2 A((k-1)v+2b)\big]\ge R A(v). \tag{5}
```
This implies (2) with strict inequality for $`v>0`$. Indeed
$`u\mapsto C e^{(k+1)u}/A(u)`$ decreases strictly on $`[b_0,d]`$, as its logarithmic
derivative is $`k-\lambda(e^{-u})`$. Its value at $`b_0`$ is $`R`$.

Here and below we specify all the numerical obligations of the certificate. The
exact integer checks for (5) are in `positive_checks`. For $`0<v\le .005 b_0`$, use
$`\mathbb E w^2\ge1`$ and
```math
\frac{A((k-1)v)}{A(v)}\ge
 \frac{A((k-1)\cdot .005 b_0)}{A(.005 b_0)}>R.
```
The first inequality follows from monotonicity of $`B`$. The case $`v=0`$ is immediate.

For $`.005 b_0\le v\le .92 b_0`$ use the subintervals whose endpoints are $`b_0`$
times `cuts` in thousandths. In each subinterval the two coefficients
$`\beta,\gamma`$ in `duals` are given in millionths, and $`T(v)`$ is the tangent to
$`A(v)`$ at the midpoint. For the last interval $`[.92 b_0,b_0]`$ take the tangent at
$`b_0`$ and
```math
\gamma=\frac{2A'(C)}{A'(b_0)},\qquad \beta=4C-\gamma A(b_0).
```
The checker verifies $`\beta>0`$, $`0<\gamma<R`$ and
```math
w^2 A((k-1)v+2b)-w[\beta+\gamma A(b)]
       +\beta-(R-\gamma)T(v)\ge0                                  \tag{6}
```
at both endpoints of each interval for every $`b\ge0`$ and $`0\le w\le(10/9)e^{-b}`$.
Concavity in $`v`$ yields (6) throughout. Taking expectations and using $`T\ge A`$
gives (5).

For clarity, `positive_check` bisects the range of $`u=e^{-b}`$. On
$`0<a\le u\le b'\le1`$, replace the quadratic coefficient in (6) by its lower bound
at $`u=b'`$ and $`A(b)`$ by its upper bound at $`u=a`$. The resulting quadratic has its
minimum at the lesser of its vertex and $`10 b'/9`$ on $`[0,10 b'/9]`$. For
$`0\le u\le b'\le1/2`$, one may instead discard the quadratic and use
$`w[\beta+\gamma A(b)]\le(10/9)[\beta b'+\gamma h(b')]`$.

At $`v=b_0`$ the constant term in (6) equals $`2C`$. Near $`b=b_0`$ we use the
discriminant. The function
```math
4A(C)A((k-1)b_0+2b)-[\beta+\gamma A(b)]^2
```
has value and derivative zero at $`b_0`$. Its second derivative is positive on
$`[b_0/2,2b_0]`$, as verified on subintervals of length $`b_0/100`$. This suffices
for (6) there. The other intervals are checked by the quadratic minimization just
described.

## Three pairwise independent blocks

We now cover the cases $`\lambda(q)<k`$. Monotonicity of $`\lambda`$ and the
threshold evaluations in `positive_checks` show that they lie in the following
three ranges, where $`l=k-6`$.

| $`l`$ | $`q_0`$ | $`q_1`$ |
|---|---|---|
| 1 | .90572 | .91055 |
| 2 | .91700 | .91965 |
| 3 | .92587 | .92705 |

Indeed for $`k=6`$ test $`\lambda(.9)>6`$, and for $`10\le k\le13`$ test
$`\lambda(2^{-1/k})>k`$. For $`7\le k\le9`$ the checks give $`q_0<2^{-1/k}`$ and
$`\lambda(q_1)>k`$.

Use three blocks, each consisting of two independent samples, and $`l`$ extra
independent samples independent of all the blocks. Every two blocks will be
independent. Within a block the forecast of joint omission is the product $`Y`$ of
the two single forecasts. Write $`t=q^2`$ and $`s=z^l`$. We have $`\mathbb E Y=t`$ and
by (3),
```math
\mathbb E h(Y)\ge t A(2v)=:e_2.
```
Refine $`Y`$ at this coordinate to a forecast $`x`$ of mean $`Y`$ given the histories,
by keeping $`Y`$ with probability $`e_2/\mathbb E h(Y)`$ and otherwise taking a
Bernoulli variable of mean $`Y`$. Keep $`Y`$ if the denominator is zero. Use
independent refinements for the three blocks. The resulting $`x_1,x_2,x_3`$ are
pairwise independent with
```math
\mathbb E x_i=t,\qquad \mathbb E h(x_i)=e_2.
```

Given these forecasts, choose three pairwise independent omission indicators of
means $`x_i`$. If the sorted forecasts are $`x\le y\le w`$, their common omission
probability $`M`$ can be any value in $`[L,U]`$ with
```math
L=\max(0,x(y+w-1)),\qquad
 U=\min(xy,(1-x)(1-y)(1-w)+xyw).
```
Indeed the probabilities of exactly two omissions are the corresponding pair
products minus $`M`$. Those of exactly one are $`x_i(1-\sum_{j\ne i}x_j)+M`$, and the
probability of none is $`(1-x)(1-y)(1-w)+xyw-M`$. Nonnegativity gives exactly this
interval. Choose $`M`$ to maximize $`h(sM)`$, and write
```math
F(s;x_1,x_2,x_3)=\max_{L\le M\le U} h(sM).
```
Within each block, independently given its indicator and the histories, draw the
two bits from their original product law conditional on the indicator. Null cases
can be defined arbitrarily. On integrating out the refinements, each pair of
blocks, conditional on all pasts, has the prescribed product law for its four new
bits. Induction over the coordinates proves the required pairwise independence of
the complete blocks.

For fixed $`s`$, the function $`F`$ is concave in each forecast separately. Indeed
the eight nonnegativity constraints on $`M`$ are affine in $`M`$ and any one forecast
with the others fixed, so that interpolation of feasible values stays feasible.
It is also concave in $`s`$ with the forecasts fixed, since the maximizing argument
of $`h`$ is $`1/2`$ clipped to $`[sL,sU]`$, whose endpoints are linear in $`s`$.

Conditioning on all pasts and the refinements, then applying (3) to the extra
samples, reduces (2) to
```math
\mathbb E F(s;x_1,x_2,x_3)\ge
 G:=\frac{Cs A(v)}{q^l A(d)}.                                    \tag{7}
```

### Very small $`v`$

Let $`d_0=-\log q_0`$ and suppose $`0<v\le v_0=.005d_0`$. At $`v=0`$ (7) is immediate.
Use the feasible $`M=P=x_1x_2x_3`$. Put $`b_i=-\log x_i`$ and $`c=lv`$. For positive
forecasts,
```math
\begin{aligned}
 A(c+\textstyle\sum_i b_i)\ \ge\ &
 A(c)+\sum_i[A(c+b_i)-A(c)]\\
 &-\sum_{i\lt j}[A(b_i)+A(b_j)-A(b_i+b_j)].
 \end{aligned}
```
Indeed $`A(a)=a+\sum_{n\ge1}(1-e^{-na})/[n(n+1)]`$ by integration. Apply the
two-term inclusion-exclusion lower bound to $`1-\prod_i e^{-nb_i}`$ and use
$`e^{-nc}\le1`$ in the subtracted terms.

Multiply by $`sP`$ and take expectations, extending continuously when a forecast is
zero. We have $`\mathbb E P\ge t(2t-1)`$ and $`\mathbb E(x_jx_k\mid x_i)\ge 2t-1`$
for distinct indices by pairwise independence and $`x_jx_k\ge x_j+x_k-1`$. By
tilted Jensen as in (3),
$`\mathbb E x_i A(c+b_i)\ge t A(c+2v)`$. In each subtracted term we may discard the
third factor $`x_k\le1`$ because $`A`$ is subadditive. By pairwise independence and
(3),
$`\mathbb E x_i x_j A(b_i+b_j)\ge t^2 A(4v)`$. Thus
```math
\frac{\mathbb E h(sP)}s\ge
 t(2t-1)[3A((l+2)v)-2A(lv)]-3t^2[2A(2v)-A(4v)] .
```
Since $`A(a)+a\log a`$ is convex and $`A`$ is concave, for $`j\ge1`$,
```math
j A(v)-jv\log j\le A(jv)\le j A(v).
```
Also $`A(v)\ge v(1-\log v)`$ by its formula $`v+(e^v-1)L_{e^{-v}}`$. With
$`D_0=1-\log v_0`$, it therefore suffices for strictness in (7) to verify
```math
q_0^2(2q_0^2-1)\left[l+6-\frac{3(l+2)\log(l+2)}{D_0}\right]
 -\frac{12q_1^4 C}{D_0}>\frac C{q_0^l A(-\log q_1)} .
```
The three inequalities are verified by `check_tiny`.

### The range $`.005d_0\le v\le.85d_0`$

Write $`h_i=h(x_i)`$. For each of the three ranges the checker gives 16 values of
$`v/d_0`$ in thousandths and a vector $`a=(a_0,\ldots,a_5)`$ for each. At these
values it verifies
```math
\begin{gathered}
F(s;x_1,x_2,x_3)\ge P_a(x_1,x_2,x_3)
 :=a_0+a_1\sum_i x_i+a_2\sum_i h_i+\\
 a_3\sum_{i\lt j}x_ix_j+a_4\sum_{i\ne j}x_i h_j+a_5\sum_{i\lt j}h_i h_j .
\end{gathered} \tag{8}
```
The forecast grids are justified below. Between consecutive values interpolate
the coefficient vectors linearly in $`s=e^{-lv}`$. Then (8) continues to hold by
concavity in $`s`$. Pairwise independence gives
```math
\mathbb E P_a=a_0+3a_1t+3a_2e_2+3a_3t^2+6a_4te_2+3a_5 e_2^2 .
```
The checker verifies this expression is strictly larger than $`G`$ for
$`q_0\le q\le q_1`$ throughout the interpolation. In `LowInterval` the variables
are $`q`$ and the interpolation fraction $`u\in[0,1]`$. It suffices that the interval
bound for the difference be positive, or that its value at the center plus the
interval bounds for its two partial derivatives times the coordinate
displacements be positive. On inconclusive boxes the checker subdivides. For the
derivative formulas use $`v=-(\log s)/l`$, $`e_2=q^2 A(2v)`$ and the displayed
expressions for $`G`$ and $`\mathbb E P_a`$.

### The range $`.85 d\le v\le d`$

Since $`d\le d_0`$, this overlaps the preceding range. Write $`\delta_i=x_i-t`$,
$`D_i=D(x_i\Vert t)`$ and put
```math
P_*=a\sum_i D_i+b\sum_{i\lt j}\delta_i\delta_j+
 c\sum_{i\ne j}D_i\delta_j+f\sum_{i\lt j}D_iD_j .
```
The coefficients depend only on $`l`$.

| $`l`$ | $`a`$ | $`b`$ | $`c`$ | $`f`$ | $`\epsilon`$ |
|---|---|---|---|---|---|
| 1 | .417 | 1.694 | .777 | .2745 | .0011 |
| 2 | .3975 | 1.794 | .788 | .276 | .0011 |
| 3 | .383 | 1.668 | .703 | .223 | .0013 |

Set $`s_0=q^l`$ and $`s_1=q^{.85l}`$. The checker verifies
```math
C-F(s_0;x_1,x_2,x_3)\le P_*,
 \qquad
 C-F(s_1;x_1,x_2,x_3)\le P_*+\epsilon .                         \tag{9}
```
Interpolate using concavity of $`F`$ in $`s`$. Set $`\Delta=h(t)-e_2=\mathbb E D_i`$
and $`\chi=(s-s_0)/(s_1-s_0)`$. Pairwise independence shows that (7) follows from
```math
C-G-3a\Delta-3f\Delta^2-\epsilon\chi\ge0 .
```
At $`v=d`$ this is equality. Its left side is strictly increasing as a function of
$`y=d-v`$ on $`[0,.15d]`$. Indeed its derivative is
```math
\frac{C e^{ly}}{A(d)}[A'(v)-lA(v)]
 -6t(a+2f\Delta)A'(2v)
 -\frac{\epsilon l e^{ly}}{e^{.15ld}-1},
```
verified positive on the rectangle of $`q,v/d`$ by interval subdivision in
`high_derivative`. This proves the required strictness.

### Verification of the three-forecast inequalities

We give the details connecting the finite tests in `check_low` and `TripleHigh`
to (8) and (9). A grid of nodes in $`[0,1]`$ determines boxes for the three
forecasts. On any grid interval $`[a,b]`$ the nonnegative error of the linear
interpolant of $`h`$ is at most
```math
\frac{(b-a)^2}{8\min(a(1-a),b(1-b))}
```
when both endpoints are interior, by the second derivative bound. At zero use
$`b/2`$ for $`b\le1/4`$, since
```math
\max_{0\le x\le b}\{h(x)-xh(b)/b\}
 =\log(1+\exp(-h(b)/b))\le b e^{-(1-b)}\le b/2.
```
Use symmetry at one. Write $`E_j`$ for the larger bound from the intervals adjacent
to node $`j`$, using the sole incident interval for endpoints.

For (8) the coefficient of a single $`h_i`$ on the right is bounded above by
$`a_2+2\max(a_4,0)+2C\max(a_5,0)\le.9`$, as verified. This also holds with the
other entropies replaced by interpolants. In (9) the coefficient of $`h_i`$ in
$`-P_*`$ is at most
```math
a+2\max\{c(1-t)-f\log t,\, -ct+f L_t\}<.9 .
```
Indeed $`c(x-t)+fD(x\Vert t)`$ is convex in $`x`$, so its maximum is at an endpoint.
The same bound holds for the linear interpolant. The checker uses the full range
of $`t=q^2`$ to verify this bound.

Thus replacing all $`h_i`$ by their interpolants in the required lower bound for
$`F`$ costs at most $`.9`$ times the sum of the three interpolation errors. The
resulting functions are separately affine within boxes. By separate concavity of
$`F`$, it suffices to check the desired inequalities at each triple of nodes
$`i,j,k`$, allowing an extra $`.9(E_i+E_j+E_k)`$ on the right of the lower bound for
$`F`$. Indeed each $`E`$ at either endpoint bounds the error throughout the incident
interval. Symmetry allows the checker to use only nondecreasing triples.

For (9) at $`s_0`$ one central cube is handled directly. Its endpoints $`a_*,b_*`$
contain the full range $`[q_0^2,q_1^2]`$ and extend it by $`.001`$ on either side,
with outward rounding. Throughout this cube $`F=C`$, since $`s_0 U\ge1/2\ge s_0 L`$
by the two endpoint checks and the monotonicity of $`L,U`$ there. For $`U`$ this uses
that each forecast exceeds $`1/2`$. On the cube,
```math
D_i\ge\frac{\delta_i^2}{2a_*(1-a_*)},\qquad
 \sum_{i\lt j}\delta_i\delta_j\ge-\tfrac12\sum_i\delta_i^2 .
```
Consequently $`P_*\ge0`$ by the checked inequality $`a+2c(a_*-t)>b a_*(1-a_*)`$. A
node triple is skipped only if every adjacent box lies in this cube.

For the remaining checks of (9), let $`p=l`$ or $`.85l`$, so the parameter is $`s=q^p`$
and $`t=s^{2/p}`$. At a fixed node triple the function $`F`$ is concave in $`s`$. For
$`P_*`$ the program bounds the second derivative from above by a nonnegative number
$`M`$ on the full $`s`$ interval. Its `Derivatives` entries are the function and its
first two derivatives. Besides the product rule one uses
```math
\frac{\partial D(x\Vert t)}{\partial t}=\frac{t-x}{t(1-t)},\qquad
 \frac{\partial^2 D(x\Vert t)}{\partial t^2}
 =\frac{x}{t^2}+\frac{1-x}{(1-t)^2}.
```
Hence on any subinterval of width $`w`$ the sum $`F+P_*`$ lies at least as high as
its endpoint chord minus $`Mw^2/8`$. The checker tests both endpoints with that
allowance in addition to the forecast interpolation errors, bisecting to at most
64 equal subintervals when needed.

## Normalized binary divergence for products

It remains to prove (4). For $`0<p<1`$ put $`F_p(x)=D(px\Vert p)/L_p`$ on $`[0,1/p]`$. We show
```math
F_{1/2}(xy)\le F_z(x)+F_z(y)
 \quad\text{for } .9\le z<1,\quad 0\le x,y\le1/z .              \tag{10}
```
The case $`y=1`$ gives the one-variable estimate.

For fixed $`x`$, $`F_p(x)`$ increases in $`p`$ over its domain. Indeed for $`p>b`$ the ratio
```math
\frac{F_p''(x)}{F_b''(x)}=\frac{pL_b}{bL_p}\frac{1-bx}{1-px}
```
increases in $`x`$ and exceeds one at $`x=1`$, since $`p/((1-p)L_p)`$ increases in $`p`$.
Thus $`F_p-F_b`$ is convex on $`[1,1/p]`$ and concave then convex on $`[0,1]`$,
allowing an empty first interval. Its zero values at $`0,1`$ and zero derivative at
$`1`$ prove the comparison.

It suffices to take $`z=Q=.9`$ and write $`W=1/2`$. If $`x,y`$ are on opposite sides of
one, $`xy`$ lies between them and the claim follows by convexity of $`F_W`$. For
$`x,y\ge1`$ we have
```math
F_Q''(x)=\frac{Q}{L_Q x(1-Qx)}>3.9,\qquad F_W''(xy)<1.54
```
by the endpoint bounds. Thus (10) follows by quadratic comparison at one and
$`(xy-1)^2\le(1+1/Q^2)[(x-1)^2+(y-1)^2]`$.

For $`0<x\le y<1`$ set
```math
T(x)=\frac{F_W(x^2)-F_W(x)}{1-x},\qquad
 J(x)=\frac{F_Q(x)-F_W(x)}{x(1-x)^2}.
```
Convexity gives $`F_W(xy)\le F_W(x)+T(x)(1-y)`$. For $`0\le t\le.65`$,
```math
t(1-y)-F_Q(y)\le\psi(t):=t+L_Q^{-1}\log(1-Q+Qe^{-tL_Q/Q})\le t^2/5 .
```
The first inequality is the binary Gibbs formula. For the second,
$`\psi(0)=\psi'(0)=0`$, and $`\psi''`$ increases since it is $`L_Qp(1-p)/Q^2`$ with
$`p/(1-p)=Q e^{-tL_Q/Q}/(1-Q)>1`$ decreasing. Thus $`\psi(t)/t^2`$ increases and it
suffices to check $`.65`$. It remains to show
```math
0\le T(x)\le.65,\qquad T(x)^2\le5x(1-x)^2 J(x).
```

The function $`J`$ is convex. Indeed $`K(x)=(F_Q(x)-F_W(x))/x`$ has value and
derivative zero at one, and $`K''`$ is convex on $`(0,1)`$. To see the latter, up to
affine terms $`K`$ has series
```math
\left(\frac{Q}{L_Q}-\frac W{L_W}\right)\log x+
 \sum_{j\ge3}\left(\frac{Q^j}{L_Q}-\frac{W^j}{L_W}\right)
 \frac{x^{j-1}}{j(j-1)} .
```
The log coefficient is negative and all terms of degree at least four have
positive coefficients. Now $`J(x)=\int_0^1(1-t)K''(1+t(x-1))\,dt`$. The tangent at
$`.415`$ gives $`J>.65`$ everywhere, since $`J(.415)>.656`$ and $`-.002<J'(.415)<0`$.
Also $`J'(.42)>0`$.

The function $`V(u)=\log((2-u)/u)/(1-u)`$ decreases on $`(0,1)`$ by the power series
for $`\mathrm{arctanh}(1-u)`$. Integrating $`-F_W'(u)=W(1-u)V(u)/C`$ from $`x^2`$
to $`x`$ gives
```math
T(x)\le (W/C)\,x(1-x)(1+x/2)V(x^2).
```
For $`0<x\le.05`$, the quantity $`\sqrt{x}\log(2/x^2)/(1-x^2)`$ bounds
$`\sqrt x V(x^2)`$ from above, is increasing, and is less than $`1.51`$ at $`.05`$.
This proves the two estimates there. For the remaining intervals $`[a,b]`$ of width
$`.01`$ starting at $`.05`$, set $`P=(W/C)(1+b/2)V(a^2)`$ and check $`P b(1-a)\le.65`$
and $`P^2 b\le5J_*`$, with $`J_*=.65`$ for $`a<.42`$ and $`J_*=J(a)`$ otherwise. These
comparisons, including the preceding numerical estimates, are in
`divergence_checks` where `G` denotes $`J`$. Endpoints follow by continuity.

## Completing the theorem

For $`.95<q<1`$, take $`m=\lfloor\log(.9)/\log q\rfloor\ge2`$. Then
$`.9\le q^m<.9/q<.95`$. The union of $`m`$ independent samples has common omission
probability $`q^m`$. Its entropy is at least $`H(X)h(q^m)/h(q)`$, since at each
coordinate (3) gives at least $`q^m A(mv)`$, and $`A(mv)/A(v)\ge A(md)/A(d)`$ by
monotonicity of $`B`$ for $`0<v\le d`$. It is strict at any coordinate with $`0<v<d`$.
Apply the theorem for $`q^m`$ to this union to deduce (1).

For both proofs the gain above the required entropy is uniform when $`v`$ stays in
a closed subinterval of $`(0,d)`$. Indeed all lower bounds for the gain are
strictly positive continuous functions on each closed piece there. For (5) use
the strict comparison of $`R`$ to $`C e^{(k+1)d}/A(d)`$. In the three-block proof one
may take the minimum over the finitely many applicable closed pieces.

The [reduction for unequal marginals and equality](sparse-laws.md#unequal-marginals-and-equality)
now applies. Its needed inputs are (2) for the common mean, strictness
at any coordinate with $`0<e<h(q)`$, and a uniform positive gain when
$`e`$ varies in a closed subinterval of that range. In particular, if
$`q<q_i<1`$ for some omission probability $`q_i`$, the forecast entropy
at the successive bits of its first gate tends to
$`(q/q_i)h(q_i)\in(0,h(q))`$. Thus the positive gain grows linearly in
the number of copies before taking the two limits. An unused point
under the law likewise makes (1) strict by restriction. With equal
marginals the same argument characterizes equality by the independent
bits and their duplicate columns, proving the theorem.

## Exact computation

The checker is standalone C++17. All arithmetic in the checks is integral.
Coefficients in `lower` and `triple_parameters` use units $`10^{-8}`$ except for
$`l`$ and the indices in thousandths. Forecast nodes in the three-block checks are
obtained from the listed multiples of $`10^{-8}`$ by rounding down to the
fixed-point grid. The checks use these rounded nodes consistently.

Intervals have integer endpoints in units $`2^{-45}`$, rounded outward. Fixed-point
products use signed 128-bit intermediates with checked endpoint magnitudes below
$`2^{60}`$. A sum of six such bounds fits signed 64 bits, and the node allowances
are at most one. Logarithms use powers of two to reduce to $`[1,2]`$, then the
series $`2\mathrm{arctanh}((x-1)/(x+1))`$ through degree 31, with tail at
most $`2(1/3)^{33}/(33(1-1/9))<2^{-45}`$. For $`\exp(-x)`$ on $`[0,2]`$, halve the
argument, use the degree-17 series with error at most $`1/18!<2^{-45}`$, then
square the resulting interval.

For the frequent forecast-grid evaluations of $`F`$, the checker uses a lower
linear interpolant of $`h`$ on $`[0,1/2]`$ with spacing $`2^{-15}`$. It evaluates this
nondecreasing lower bound at the minimum of $`1/2`$, a lower bound on $`sU`$, and one
minus an upper bound on $`sL`$. Equivalently, the chord of the true entropy is a
nondecreasing majorant of this lower interpolant, sufficient even without any
monotonicity assumption on rounded table entries.

See the [reproduction instructions](../code/README.md#sparse-entropy-bound).


---

[References](../references.md) · [Reproducible certificates](../code/README.md)
