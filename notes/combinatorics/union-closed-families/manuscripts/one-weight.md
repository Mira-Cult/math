# One diffuse weight for the full entropy bound

[Back to the collection overview](../README.md)


Write $`c`$ for the abundance infimum. Take any
[universal distribution](random-families.md) $`\beta`$ with mean
$`m\le1/c`$, and write $`G_\beta(v)=\sum_{l\ge2}\beta_l v^l`$.
Use natural logarithms. Let $`F`$ be a finite union-closed family
on the finite ground $`V`$ with $`L=\log|F|>0`$.

For $`0\le t\le c`$ put
```math
v(t)=\frac{1-c}{1-t},\qquad f(t)=1-\frac{G_\beta(v(t))}{v(t)},
 \qquad Y(t)=-\log(1-t).
```
Define
```math
B(r)=Y(r)\int_{Y(r)}^{Y(c)}\frac{f(1-e^{-u})}{u^2}\,du
 \quad(0\lt r\lt c)
```
and use $`B(0)=f(0)`$, the continuous limit, and $`B(r)=0`$ for $`r\ge c`$.

**Theorem.** There is a single probability vector $`w`$ on $`V`$ such that
$`\max_i w_i\le1/(\alpha L)`$ and, for every law $`\nu`$ on $`F`$,
```math
H(\nu)\le L\left[1-B\big(\mathbb E_\nu(w\cdot X)\big)\right].  \tag{1}
```
In particular for a uniform row and every $`0\le r<c`$,
```math
\Pr(w\cdot X\le r)\le \exp(-L B(r)).
```
This follows by using the uniform law on that event if nonempty.
The vector works for the whole lower tail simultaneously. Since
$`f(t)\ge1-v(t)=(c-t)/(1-t)`$, the exponent is at least the one in
the [entropy deficit bound](entropy-below-infimum.md), strictly larger
on $`[0,c)`$ if $`\beta`$ puts any mass above two. Near $`c`$ it satisfies
```math
B(c-\epsilon)\sim
 \frac{(m-1)\epsilon^2}{2(1-c)^2 Y(c)}.
```

We may take the following positive constants since $`0<c\le1/2`$.
```math
\begin{aligned}
 a&=1-\log 2,\qquad A_0=e^{-1},\qquad
 M=\frac{A_0\log(4/3)}{\log(4/3)+1+\log(1/c)},\\
 \alpha&=\min\left\{\frac{c A_0}{8(m+1)\log2},
              \frac{a M}{4},\frac{A_0 c^2}{16\log2}\right\}.
 \end{aligned}
```

The key step is to mix cylinders arising from different exponential
tilts. At a common optimum these tilts have the same shortfall, and
a concavity inequality absorbs the variation between their slopes.
For the weight cap we also use [erasures](frequent-columns.md#erase-after-conditioning).
The [projection bound](#a-bound-for-the-weight-of-every-projection)
and its [refinement by binary trees](#a-stronger-bound-for-the-weight-of-every-projection)
give alternative caps that also bound the total weight on every
set of points with few possible traces.

## The target transform

For $`0\le t<c`$ direct differentiation gives
```math
-(1-t)f'(t)=\sum_{l\ge2}\beta_l(l-1)v(t)^{l-1},\qquad
 -(1-t)^2 f''(t)=\sum_{l\ge2}\beta_l l(l-1)v(t)^{l-1}.
```
The first formula holds at $`t=c`$ from the left since $`m`$ is finite.
In particular $`-f'(c)=(m-1)/(1-c)`$, which gives the stated asymptotic
by expanding the integrand at $`Y(c)`$. The two displayed sums are at
least $`A_0`$ and $`2A_0`$ respectively since
```math
\sum_l\beta_l v(t)^{l-1}\ge (1-c)^{m-1}\ge e^{-1}
```
by Jensen, $`m-1\le(1-c)/c`$ and $`Y(c)\le c/(1-c)`$.

The [one-point constraint](random-families.md#a-constraint-from-one-point)
gives $`G_\beta'(1-c)\ge1`$. Therefore
```math
1\le G_\beta'(v(t))=1-f(t)-(1-t)f'(t).
```
Thus $`f(t)/(1-t)`$ is nonincreasing. For $`0\le t\le r<c`$ this gives
```math
f(t)-f(r)\ge\frac{f(r)}{1-r}(r-t).
```

Write $`\phi(t)=(1-t)Y(t)`$ and $`\psi(t)=t-\phi(t)`$, using continuity
at $`t=1`$. Then $`\psi'=Y`$. Differentiating the formula for $`B`$ and
integrating by parts gives, for $`0<r<c`$,
```math
z(r)=-B'(r)=\frac1{1-r}\int_r^c\frac{-f'(u)}{Y(u)}\,du,\qquad
 B(r)+z(r)\phi(r)=f(r).
```
Since $`Y`$ is strictly increasing and $`f(c)=0`$,
```math
z(r)Y(r)<\frac{f(r)}{1-r}\le -f'(r).                          \tag{2}
```
Hence $`z'(r)<0`$, as $`(1-r)Y(r)z'(r)=z(r)Y(r)+f'(r)`$.
The function decreases from infinity to zero. Indeed
$`-f'(u)\ge A_0/(1-u)`$ and $`Y(u)\le u/(1-u)`$ give
```math
z(r)\ge A_0\log(c/r)\ge M(1+\log(1/r))\quad(0\lt r\le3c/4).        \tag{3}
```

Define
```math
G(z)=\min_{0\le r\le c}\{B(r)+zr\},\qquad z\ge0 .
```
Then $`G(0)=0`$ and, for $`z>0`$, $`G'(z)=r`$ where $`z(r)=z`$.
Also $`B(t)=\sup_{z\ge0}(G(z)-zt)`$ for $`t\in[0,1]`$, using
the tangent at $`t`$ for $`0<t<c`$, taking $`z\to\infty`$ at zero and
using zero for $`t\ge c`$. Whenever $`0\le t\le r=G'(z)`$ we have
```math
G(z)-z\psi(t)\le f(t).                                        \tag{4}
```
Indeed $`G(z)=f(r)+z\psi(r)`$, and by (2),
$`z(\psi(r)-\psi(t))\le zY(r)(r-t)\le f(t)-f(r)`$.

## Choosing one vector

Take $`\mu`$ uniform on $`F`$, $`d=\alpha L`$, and let $`\Delta_d`$ be the
probability simplex with entries capped at $`1/d`$. It is nonempty
since $`L\le|V|\log2`$. Write
```math
P(z,w)=-L^{-1}\log\mathbb E_\mu e^{-zL w\cdot X}.
```
If one $`w\in\Delta_d`$ satisfies $`P(z,w)\ge G(z)`$ for every $`z\ge0`$,
then (1) follows. Indeed relative entropy against the tilted law gives
$`L-H(\nu)\ge L(P(z,w)-z\mathbb E_\nu(w\cdot X))`$ for every $`z`$.

Assume for now that $`\varnothing\in F`$. For $`Z>0`$ maximize
```math
\min_{0\le z\le Z} [P(z,w)-G(z)]
```
over $`w\in\Delta_d`$, and call the maximum $`\delta`$. The extrema
exist by compactness and continuity. We will show
```math
\delta\ge-2\alpha\exp(-aZ/(2\alpha)).                          \tag{5}
```
This suffices by taking an accumulation point of maximizing vectors
as $`Z\to\infty`$, and using continuity at each fixed $`z`$.

Fix a maximizing $`w`$. We can assume $`\delta<0`$, so every minimizing
$`z`$ is positive. Write $`p^z`$ for the marginal vector under the tilted
law at $`z,w`$. The derivative in $`z`$ of $`P`$ is $`w\cdot p^z`$, and the
gradient in $`w`$ is $`z p^z`$. At each minimizing $`z`$ we have
$`w\cdot p^z=G'(z)`$ unless $`z=Z`$, where $`w\cdot p^z\le G'(z)`$.

There is a finite mixture of minimizing $`z_j`$, with probabilities
$`\gamma_j`$, such that
```math
p=\sum_j\gamma_j p^{z_j},\qquad
 t=w\cdot p=\max_{u\in\Delta_d}u\cdot p.                        \tag{6}
```
Indeed for each $`u\in\Delta_d`$ some minimizing $`z`$ has
$`(u-w)\cdot p^z\le0`$. Otherwise the directional derivative toward
$`u`$ would be strictly positive at every minimizing $`z`$, hence
uniformly positive in a neighborhood of that compact set, since
all such $`z`$ are positive. Away from this neighborhood the minimum
has positive slack. Moving a little toward $`u`$ would increase the
minimum. Apply finite-dimensional minimax to $`\Delta_d`$ and the
compact convex hull of the minimizing marginal vectors to get (6).

Put $`p^j=p^{z_j}`$ and $`t_j=w\cdot p^j`$. Thus
$`t=\sum_j\gamma_jt_j`$, and $`0\le t_j\le G'(z_j)<c`$.

## Marking points

For each $`j`$ use the
[negative cylinders](entropy-below-infimum.md#negative-cylinders)
with parameters $`\lambda_i=z_j L w_i`$. Let $`Q_j`$ be the law of
independent marks of probabilities $`1-e^{-\lambda_i}`$, and let $`A`$
be the family of rows avoiding them. Condition independent marks
and a uniform row on avoidance. The mark law $`R_j`$ then has density
$`\mu(A)/\exp(-LP(z_j,w))`$ relative to $`Q_j`$. The row has the tilted
law, uniform on $`A`$ given the marks. Put
```math
I_j=\mathbb E_{R_j}[-\log\mu(A)]
     = L P(z_j,w)-D(R_j\Vert Q_j).
```

Let $`h`$ be binary entropy. At coordinate $`i`$ the divergence of its
mark from the reference law is at least $`\lambda_i\psi(p_i^j)`$,
by the Bernoulli divergence bound in the negative-cylinder argument.
It is also at least $`p_i^j\lambda_i-h(p_i^j)`$. Indeed conditioning
the mark on the row bit costs divergence $`\lambda_i`$ from the
reference when the bit is one and zero otherwise. The mean conditional
divergence exceeds the marginal divergence by mutual information,
at most $`h(p_i^j)`$.

Use the tangent to $`\psi`$ at $`t_j`$ in the first bound. The sum of
these tangent contributions is $`L z_j\psi(t_j)`$. At a coordinate
with $`w_i=1/d`$ the second bound exceeds the tangent contribution by
```math
\frac{z_j}{\alpha}\big[(1-Y(t_j))p_i^j+Y(t_j)-t_j\big]-h(p_i^j)
 \ge \frac{z_j}{\alpha}\big[a p_i^j+t_j^2/2\big]-h(p_i^j).
```
Thus for any set $`E`$ of such capped coordinates define
```math
R_j^*=\sum_{i\in E}\left(
   \frac{z_j}{\alpha}(a p_i^j+t_j^2/2)-h(p_i^j)\right)_+ .
```
Entropy subadditivity over the marks, $`P(z_j,w)=G(z_j)+\delta`$
and (4) give
```math
I_j+R_j^*\le L(f(t_j)+\delta).                                 \tag{7}
```

## Two erasure estimates

Sample $`j`$ with law $`\gamma`$, then take $`A`$ with marks of law $`R_j`$.
Its mean frequencies are $`p`$ and its mean log size is $`L-I`$ with
$`I=\sum_j\gamma_j I_j`$. Take a threshold $`b`$ in the formula for the maximum in (6),
```math
t=b+d^{-1}\sum_i(p_i-b)_+ .
```
Indeed take the value of the next entry when filling the largest
entries with $`1/d`$ until the remaining mass is at most $`1/d`$.
By (6) every $`i`$ with $`p_i>b`$ has $`w_i=1/d`$. Use
$`E=\{i:p_i>b\}`$ in (7).

First suppose $`t\ge c/2`$. Put $`q=\max(b,c/4)`$ and erase each
point of probability above $`q`$ with probability $`1-q/p_i`$,
independently of $`A`$. First sample a uniform row of $`A`$ and
condition $`A`$ on its bits at the erased points. Then erase those
points, injectively within the fibre. This gives a random nonempty
union-closed family of mean frequencies at most $`q`$. The expected
log size is at least $`L-I-D_0\log 2`$, where
```math
D_0=\sum_{p_i>q}(1-q/p_i)\le4d(t-b)/c .
```
In $`l`$ independent draws the expected log count of unions is at
most $`L+l D_0\log2`$, by specifying the original union in $`F`$ and
all resulting bits in the union of the erased sets. Use this modified
family with probability $`v=v(q)`$ and the singleton family of
the full ground otherwise. Its mean frequencies are at most $`c`$.
The [universal inequality](random-families.md) gives
```math
v(L-I-D_0\log2)
   \le\sum_{l\ge2}\beta_l v^l(L+lD_0\log2)
   \le G_\beta(v)L+vmD_0\log2,
```
since the full ground fixes any union and $`v^l\le v`$. Hence
```math
I\ge L f(q)-(m+1)D_0\log2\ge L f(t).
```
The last step uses $`f(q)-f(t)\ge A_0(t-q)\ge A_0(t-b)/2`$
and the choice of $`\alpha`$. Averaging (7) now contradicts
$`\delta<0`$ by concavity of $`f`$.

For $`t<c/2`$ erase exactly $`E`$, again conditioning on its bits
first. The mean entropy cost given $`j`$ is at most
```math
H_j=\sum_{i\in E} h(p_i^j).
```
Here one uses entropy subadditivity given $`A`$ and Jensen's
inequality. With this fixed erasure set all unions are projections
of original unions, so there is no erasure cost in the upper bound
on the count. Using the modified family with probability $`v(b)`$ as above gives
```math
I\ge L f(b)-\sum_j\gamma_j H_j\ge L f(t)-\sum_j\gamma_j H_j .
```
Combining with (7) and using $`f''(u)\le-2A_0`$, we get
```math
-\delta L\le\sum_j\gamma_j
     [H_j-R_j^*-A_0L(t_j-t)^2].                              \tag{8}
```

If $`t_j>3c/4`$, then $`t_j-t>c/4`$. Since $`|E|\le d`$,
$`H_j\le d\log2\le A_0L(t_j-t)^2`$.

If $`t_j\le3c/4`$ and $`z_j<Z`$, then $`t_j=G'(z_j)>0`$.
For $`0\le u\le1`$,
```math
h(u)\le2(1+\log(1/t_j))\max(u,t_j^2).
```
For $`u\ge t_j^2`$ use $`h(u)\le u(1+\log(1/u))`$, and for smaller
$`u`$ use monotonicity up to $`t_j^2`$. Since $`a<1/2`$, (3) and
$`\alpha\le aM/4`$ imply
```math
\frac{z_j}{\alpha}(a u+t_j^2/2)\ge 2 h(u).
```
Thus $`R_j^*\ge H_j`$.

Finally if $`z_j=Z`$, each entry of $`H_j-R_j^*`$ is at most
```math
\max_{0\le u\le1}\left(2h(u)-\frac{aZ}{\alpha}u\right)
 =2\log(1+e^{-aZ/(2\alpha)})\le2e^{-aZ/(2\alpha)} .
```
Using $`|E|\le d`$ in (8) proves (5).

If the empty row is missing, use the $`N`$th power of $`F`$ with a
global empty row adjoined. Aggregate its weight vector over the
$`N`$ copies, getting a probability vector on $`V`$ with entries at
most $`N/[\alpha\log(|F|^N+1)]\le1/d`$. Take an accumulation point.
For every law $`\nu`$ on $`F`$, apply (1) to $`\nu^{\otimes N}`$,
divide by $`N`$ and take the limit along this same subsequence. This
gives (1) for the original family and completes the proof.

## A bound for the weight of every projection

Write
```math
r(T)=\log|\{x\cap T:x\in F\}|,\qquad
 g(y)=y(1+\log(L/y))\quad(0\lt y\le L),\qquad g(0)=0.
```
There is a choice of $`w`$ satisfying the entropy inequality (1) and
simultaneously for all $`T\subseteq V`$
```math
w(T)\le\frac{K}{L}\,h_*(T),\qquad
 h_*(T)=\min\{|T|\log 2,\,g(r(T))\},\qquad
 K=\frac{8(m+1)}{a_* A_0},\quad a_*=1/200.                     \tag{9}
```
This gives an alternative cap on single points. More generally, if
some projection has only $`\exp(o(L))`$ possible patterns then the
total weight assigned to it is $`o(1)`$, with no bound on its number of
points. We prove (9) using the [sparse entropy bound](sparse-laws.md).
We also give a version with $`r(T)`$ in place of $`h_*(T)`$ when the
universal distribution has finite second moment.

### The weights of nested sets

For any chain of subsets of $`V`$ including $`V`$, there is a nonnegative
vector $`z`$ satisfying
```math
z(V)=L,\quad z(U)\ge r(U)\text{ on the chain},\qquad
 z(T)\le g(r(T))\quad(T\subseteq V).
```
For $`0<y\le L`$ choose the smallest chain member $`U_y`$ with
$`r(U_y)\ge y`$. Take the vector of one-bit chain rule entropies of a
uniform pattern on $`U_y`$, in any fixed order, extended by zeros off
$`U_y`$ and scaled by $`y/r(U_y)`$. This gives a vector $`h^y`$ of sum
$`y`$ with $`h^y(T)\le\min(y,r(T))`$, since conditioning on earlier bits
outside $`T`$ cannot increase conditional entropy. Put
$`z_i=\int_0^L h_i^y\,dy/y`$. For each chain member $`U`$ the values
$`y\le r(U)`$ give $`h^y(U)=y`$. Integrating gives all the assertions.

### The optimization with subset constraints

Use the same argument as for (5) and (6), replacing $`\Delta_d`$ with
the set of probability vectors satisfying (9). It is convex, compact
and nonempty, since the chain rule entropies of a uniform row divided
by $`L`$ have every subset sum bounded by $`r(T)/L`$. No empty row is
needed for this argument. In the marking step we only use marks that
leave a nonempty family, as ensured by the conditioning on avoidance.

Suppose the optimum $`\delta`$ is negative for some $`Z>0`$. Use $`w`$,
$`p^j,t_j,\gamma_j,p,t`$ and $`I_j,I`$ as in (6) and (7) for this new
feasible set. Inequality (7) with $`E=\varnothing`$ still holds, so
```math
I\le L(f(t)+\delta)
```
by concavity. Also the mixture of tilted laws has entropy at least
$`L(1-f(0))\ge L/e`$, since the law at $`z_j`$ has entropy
```math
L(1-P(z_j,w)+z_j t_j)\ge L(1-G(z_j))\ge L(1-f(0)).
```
Here the last inequality uses the choice $`r=0`$ defining $`G`$.

Consequently $`t\ge 2a_*`$. Indeed let $`U=\{i:p_i> 1/100\}`$.
The mixture has entropy at most $`h(1/100)L/\log2`$ off $`U`$ by the
[sparse bound for individual marginals](sparse-laws.md) on that
projection, and at most $`r(U)`$ on $`U`$. Here $`h(1/100)<0.06`$ since
$`\log100<5`$ and $`-(1-x)\log(1-x)\le x`$. Thus
$`r(U)>(1/3-0.12)L>L/5`$, using $`e<3`$ and $`\log2>1/2`$. The vector
of chain rule entropies of a uniform pattern on $`U`$, normalized by
$`r(U)`$ and zero elsewhere, has all subset sums at most $`5r(T)/L`$.
It is feasible in (9) and has mean score above $`1/100`$, proving the
claim by (6).

By finite linear programming duality the maximum in (6) is attained
in the dual form
```math
t=b+\frac K L\sum_T y_T h_*(T),\qquad
 y_T\ge0,\qquad b+\sum_{T\ni i}y_T\ge p_i\quad(i\in V).
```
Here $`b`$ is real. If $`b<0`$, multiply the last inequalities by the
chain rule entropies of a uniform row and sum. This gives
$`\sum_T y_T h_*(T)\ge-bL`$, hence $`t\ge-(K-1)b`$. In all cases
$`t-b\le2t`$. Put $`q=\max(b,a_*)`$. Then $`q\le t`$ and
```math
f(q)-f(t)\ge A_0(t-q)\ge (A_0/4)(t-b).
```
This follows for $`b<a_*`$ from $`t\ge 2a_*`$, and directly otherwise.

### Nested erasures

Erase $`J_u=\{i:(1-u)p_i>q\}`$ with $`u`$ uniform on $`[0,1]`$,
independent of the sampled family $`A`$ from the marking step. Once
again condition on the bits of a uniform row of $`A`$ at the erased
points before erasing them. Mean frequencies become at most $`q`$.
The mean log size is at least $`L-I-R`$ with
$`R=\mathbb E r(J_u)`$. In $`l`$ independent draws the expected log count
of unions is at most $`L+lR`$. Indeed, as in
[the nested erasure argument](frequent-columns.md#erase-after-conditioning),
sort the sets by inclusion. Off the largest erased set use the
original union. On the difference between successive sets the
output is the trace of a union of a nonempty sublist of original
rows, so its log count is bounded by the rank of the larger set.
On the smallest set the result is empty.

Split the sets $`T`$ in the dual into two groups by which term attains
$`h_*(T)`$, breaking ties arbitrarily. Put $`Z_i^j`$ equal to the sum
of weights $`y_T`$ on sets containing $`i`$ from group $`j`$. Then
```math
J_u\subseteq
 \{i:Z_i^1\ge a_*u/2\}\cup\{i:Z_i^2\ge a_*u/2\},
```
since $`i\in J_u`$ implies $`p_i-b>u p_i\ge a_*u`$.
Bound the rank of the union by the sum of ranks. Use cardinality
times $`\log2`$ for the first set and the vector $`z`$ constructed
above for the chain of upper level sets of $`Z^2`$ for the second.
Integration gives
```math
R\le\frac{2}{a_*}
      \left[\sum_i Z_i^1\log2+\sum_i z_i Z_i^2\right]
   \le\frac{2}{a_*}\sum_T y_T h_*(T)
   =\frac{2L}{K a_*}(t-b).
```
As in the first erasure estimate, mixing with the singleton family
of the full ground gives
```math
I\ge L f(q)-(m+1)R\ge L f(t),
```
contradicting the strict upper bound on $`I`$. This proves that
$`\delta=0`$ for every $`Z>0`$. Compactness and the argument after (5)
give one $`w`$ satisfying (1) and (9).

### The case of a finite second moment

If $`m_2=\sum_l l^2\beta_l<\infty`$, we can use $`h_*(T)=r(T)`$ with
$`K=8(m_2+1)/(a_* A_0)`$ instead. In the same proof select each $`T`$
independently with probability $`1-\exp(-y_T/a_*)`$ and erase their
union $`J`$. For $`p_i>q`$, the probability of retaining $`i`$ is
at most $`\exp(-(p_i-q)/a_*)\le q/p_i`$, since
$`\log(p_i/q)\le(p_i-q)/q`$. The mean rank $`R`$ of $`J`$ is at most
$`\sum_T y_T r(T)/a_* = L(t-b)/(K a_*)`$. The input trace cost is
again at most $`R`$. In $`l`$ draws, given the original union and the
erasure sets, it suffices to give each of the $`l`$ original rows on
the union of the erasure sets. The log cost is at most $`l`$ times the
sum of their ranks, averaging at most $`l^2 R`$. Consequently
$`I\ge L f(q)-(m_2+1)R\ge L f(t)`$, the same contradiction. We have
not assumed that a finite second moment is available in general.

## A stronger bound for the weight of every projection

The argument of (9) extends to a smaller function of the projection
rank. For $`0<d\le L`$ put
```math
g_\beta(d)=d\left(1+\frac1m\sum_{l\ge2}l\beta_l
                         \log\min\{l,L/d\}\right),\qquad g_\beta(0)=0.
```
Then we can use
```math
h_*(T)=\min\{|T|\log2,g_\beta(r(T))\},\qquad
 K=16(m+1)/(a_* A_0).
```
In particular $`g_\beta(d)=o(d\log(L/d))`$ as $`d/L\to0`$ by dominated
convergence after dividing by $`d\log(L/d)`$. If
$`\sum_l l(\log l)\beta_l`$ is finite then $`g_\beta(d)=O_\beta(d)`$.
This includes the case $`c=1/2`$, when $`\beta`$ is concentrated at two.
The extra moment is not assumed in general.

### Counting unions with different erased sets

For $`l\ge2`$ let $`J_1,\ldots,J_l`$ be arbitrary fixed erasure sets
and put $`d_j=r(J_j)`$. We claim
```math
\log\left|\left\{\bigcup_{j=1}^l(x_j\setminus J_j):
                              x_1,\ldots,x_l\in F\right\}\right|
 \le L+\sum_{j=1}^l D_l(d_j),\qquad
 D_l(d)=d\big(4+\log_2\min\{l,L/d\}\big).                \tag{10}
```
Use $`D_l(0)=0`$ and $`L/0=+\infty`$. Form consecutive blocks greedily with $`\sum d_j\le L`$
within each block. If there are $`B`$ blocks then $`(B-1)L\le2\sum_j d_j`$
since each two successive blocks together have sum above $`L`$.

Within each block use a rooted binary tree whose leaves are its
indices $`j`$, at depths at most
```math
\ell_j=\left\lceil\log_2\frac{2}{d_j/L+1/l}\right\rceil
     \le 2+\log_2\min\{l,L/d_j\}.
```
Such a tree exists as $`\sum_j2^{-\ell_j}\le1`$ within the block.
Indeed arrange the prescribed lengths in nondecreasing order and
assign consecutive dyadic intervals of these lengths $`2^{-\ell_j}`$
starting at zero. Their left endpoints are multiples of their lengths,
so the disjoint intervals give leaves of the dyadic subdivision tree.
Remove empty subtrees and contract vertices with one child.

For each node $`A`$ identified with its leaf set write
$`C_A=\bigcup_{j\in A}J_j`$, $`G_A=\bigcup_{j\in A}x_j`$ and
$`Y_A=\bigcup_{j\in A}(x_j\setminus J_j)`$. Record $`G_A`$ at the
root, at log cost $`L`$. At every non-root node $`A`$ with sibling $`B'`$
record the trace of $`G_{B'}`$ on $`C_A`$, at log cost at most
$`r(C_A)\le\sum_{j\in A}d_j`$. These records determine $`Y_A`$ on
$`C_A`$ from the leaves up. Indeed this trace is empty at a leaf.
For two siblings we know the two traces on their own erased sets,
and on the rest of their combined erased set each output equals its
original union, supplied by the record at the other sibling.
At the root all remaining bits equal the recorded original union.
Thus each block's masked union is determined at log cost at most
$`L+\sum_{j\text{ in block}}d_j\ell_j`$. Summing proves (10).

### Selecting the erasure sets

Repeat the optimization with subset constraints unchanged, since
$`h_*(T)\ge r(T)`$. Split the sets in its dual into a class $`\mathcal C`$
where $`h_*(T)=|T|\log2`$ and a class $`\mathcal R`$ where
$`h_*(T)=g_\beta(r(T))`$, breaking ties arbitrarily. Independently
select each $`T`$ with probability $`1-\exp(-y_T/a_*)`$, independently
also of $`A`$. Erase the union $`J`$ of the selected sets, conditioning
on its bits as before. For $`p_i>q`$ the retention probability is at
most $`\exp(-(p_i-q)/a_*)\le q/p_i`$ since $`\log(p_i/q)\le(p_i-q)/q`$.
The mean log cost at input is at most
```math
\mathbb E r(J)\le\frac1{a_*}\sum_T y_T h_*(T).
```

In $`l`$ draws first count the outputs erasing just the selected sets
of $`\mathcal R`$ in each draw. Apply (10). The function $`D_l`$ is
increasing and concave on $`[0,L]`$ by differentiation, so the
$`D_l`$ cost for a union of erasures is bounded by the sum of the
individual $`D_l`$ costs. Indeed for ranks $`d_i`$ with sum $`s>0`$,
concavity bounds $`D_l(d_i)`$ below by
$`(d_i/s)D_l(\min\{s,L\})`$. The additional erasures from
$`\mathcal C`$ change bits only on the selected sets of that class.
Hence the expected output log count is at most
```math
L+\frac l{a_*}\left[\sum_{T\in\mathcal R}y_T D_l(r(T))
           +\sum_{T\in\mathcal C} y_T |T|\log2\right].
```
Here $`\sum_l l\beta_l D_l(d)\le4m g_\beta(d)`$ since $`1/\log2<4`$.
As before, mixing with the singleton family of the full ground
with probability $`1-v(q)`$ and using $`v(q)^l\le v(q)`$ in the error
terms gives
```math
I\ge L f(q)-\frac{1+4m}{a_*}\sum_T y_T h_*(T)
     = L f(q)-\frac{1+4m}{K a_*}L(t-b)\ge L f(t),
```
which is the required contradiction.


---

[References](../references.md) · [Reproducible certificates](../code/README.md)
