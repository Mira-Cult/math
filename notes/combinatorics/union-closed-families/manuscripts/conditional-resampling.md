# Conditioning two pairs on their common union

[Back to the collection overview](../README.md)


The following computer-assisted argument addresses the frequency bound in
Frankl's union-closed sets conjecture. It applies to an arbitrary probability law
on subsets before using closure.

**Entropy theorem.** Let $`X`$ be a random subset of a finite ground set. Suppose
every point has omission probability at least $`76/125=0.608`$. Take independent
copies $`A,B`$ of $`X`$ and set $`G=A\cup B`$. Given $`G`$, draw $`(C,D)`$ independently
of $`(A,B)`$ with the conditional law of $`(A,B)`$ given $`G`$. Set $`U=A\cup C`$.
Then
```math
H(U)+\tfrac32 H(G)\ \ge\ (\tfrac52+10^{-4}) H(X).\qquad\text{(1)}
```

**Frequency bound.** Every finite union-closed family of finite sets
with nonempty union has a point present in strictly more than
```math
\frac{49}{125}\cdot\frac{25001}{25000}=0.39201568
```
of its members. This improves the bound $`0.38880`$ reported in
[YZ26](../references.md), Theorem 1.1. The threshold $`1/2`$ remains open.

Indeed, adjoin the empty set if it is missing. This can only decrease
frequencies. Let $`m\ge2`$ be the resulting number of members and take
$`X`$ to be uniform on them with probability $`r=25000/25001`$ and empty
otherwise. Strict concavity gives $`H(X)>r\log m`$. If all frequencies
are at most the displayed bound, the probability of including any point
in $`X`$ is at most $`49/125`$. Both $`G`$ and $`U`$ are in the family, hence
(1) gives
```math
\tfrac52\log m\ge(\tfrac52+10^{-4})H(X)>
 (\tfrac52+10^{-4})r\log m=\tfrac52\log m,
```
a contradiction.

The use of resampled pairs is motivated by [YZ26](../references.md), §4.3,
and the low-entropy comparison below is related to the proof of Proposition
B.1 there, Step 1. Here only the union is retained at every coordinate.
We exploit all four ways of selecting one set from each pair. A local
log-sum inequality turns the entropy comparison into finitely many tests
of four positive weights. The proof uses no earlier numerical frequency
certificate.

## The four choices

Use natural logarithms and write $`h`$ for binary entropy with $`0\log 0=0`$.
Fix any coordinate order. For a single coordinate $`i`$, suppress $`i`$ in
the notation. Let $`B_{r,j}`$ be its omission indicator for member $`j`$ of
pair $`r`$, so $`r,j\in\{1,2\}`$ and the pairs are $`(A,B),(C,D)`$. Put
$`S_r=(B_{r,1},B_{r,2})`$. Index the four possibilities
$`(1,1),(1,0),(0,1),(0,0)`$ by $`0,1,2,3`$, respectively.
Write $`T`$ for omission at $`i`$ in the common union $`G`$.
Thus $`T=B_{r,1}B_{r,2}`$ for both $`r`$.

Let $`F_r`$ denote the two histories before $`i`$ of pair $`r`$ and $`F=(F_1,F_2)`$.
Within either pair the two sets are unconditionally independent copies of $`X`$.
Their probabilities $`x,y`$ of omission at $`i`$ given their own separate histories
are therefore independent and identically distributed. Set
```math
q=\mathbb E x,\qquad e=\mathbb E h(x),\qquad u=\mathbb E h(xy).
```
Given $`F_r`$, the law of $`S_r`$ is
```math
\pi(x,y)=(xy,x(1-y),(1-x)y,(1-x)(1-y)).
```
In particular $`H(S_r\mid F_r)=2e`$ and $`H(T\mid F_r)=u`$.

Write $`P_{jk}=\Pr(S_1=j,S_2=k\mid F)`$. Only $`00`$ and the nine $`jk`$
with $`j,k\in\{1,2,3\}`$ are possible. Choosing members $`s,t`$ of the two
pairs gives omission in their union with probability $`P_{00}+P_{st}`$
conditional on $`F`$. Define
```math
L=\tfrac14\mathbb E\sum_{s,t=1}^2 h(P_{00}+P_{st}),\qquad
 R=4e-H(S_1,S_2\mid F).
```
Each of the four unions has the same law as $`U`$, by symmetry within
the pairs. The chain rule and conditioning on all four histories give
$`H(U)\ge\sum_i L_i`$. Also
```math
H(A,B,C,D)=4H(X)-H(G)
```
by conditional independence given $`G`$ and the fact that each pair
determines $`G`$. Thus $`\sum_i R_i=H(G)`$ and $`\sum_i e_i=H(X)`$. It
suffices to prove at each coordinate with $`q\ge q_0=76/125`$ that
```math
L+\tfrac32 R\ \ge\ (\tfrac52+10^{-4}) e.\qquad\text{(2)}
```

## Small conditional entropy

First we show
```math
L+\tfrac32 R\ \ge\ 2u+\tfrac12 qe.\qquad\text{(3)}
```
Define
$`I_r=I(T;F\mid F_r)`$ and $`J_r=I(S_r;F\mid F_r,T)`$, with $`I`$ denoting
conditional mutual information. Because each $`S_r`$ determines $`T`$,
expanding the conditional entropies gives
```math
R-u=\tfrac12(I_1+I_2)+J_1+J_2+I(S_1;S_2\mid F,T)\ge0.
```

For fixed histories, group the four choices by the selected member $`j`$
of pair $`r`$. In one group the two omission probabilities are
$`\nu+v_1,\nu+v_2`$ where $`\nu=P_{00}`$ and $`v_1,v_2`$ are probabilities
of disjoint events under which $`B_{r,j}=1`$ and $`T=0`$. Thus
$`\nu+v_1+v_2\le\Pr(B_{r,j}=1\mid F)`$.
Concavity gives
```math
h(\nu+v_1)+h(\nu+v_2)\ge h(\nu)+h(\nu+v_1+v_2).
```
The last summand is at least the smaller of the entropies of $`T`$ and
$`B_{r,j}`$ at these histories. Each bounds the entropy of $`T`$ given
$`B_{r,3-j}`$ there, since $`T`$ is determined by both indicators.
Averaging yields
```math
L\ge \tfrac12 H(T\mid F)+\tfrac14\sum_{j=1}^2 H(T\mid F,B_{r,j}).
```
Replacing $`F`$ on the right by $`F_r`$ increases the right side by at most
$`I_r+J_r/2`$. Indeed,
$`I(T;F\mid F_r,B_{r,j})\le I(T,B_{r,j};F\mid F_r)\le I_r+J_r`$.
The resulting right side is $`u/2+qe/2`$ by independence within pair $`r`$.
The average of the two increases is at most $`R-u`$. This proves (3).

To bound $`u`$, use the identity of [Peng26](../references.md), §2.1 (4),
```math
xh(y)+yh(x)-h(xy)=\langle v(x),v(y)\rangle,\qquad
 v_k(x)=\frac{x-x^k}{\sqrt{k(k-1)}}\quad(k\ge2).
```
It follows by expanding $`-(1-x)\log(1-x)`$ in powers of $`x`$.
In particular $`u=2qe-\|\mathbb E v(x)\|^2`$. For $`d(x)=\|v(x)\|^2`$
the series gives $`d(x)\le x^2`$, and direct expansion gives
```math
d(x)=(1-x)^2\log(1-x)+(1-x^2)\log(1+x)\le 2(1-x)\log2.
```

Suppose $`0<e\le 0.006`$ and put
```math
f(t)=\frac{\sqrt t}{1-t},\qquad g(t)=\frac{h(t)}{1-t}.
```
There is a unique $`0<t_0<1/700`$ with $`g(t_0)=e/q`$.
Indeed $`g'(t)=-\log t/(1-t)^2>0`$ on $`(0,1)`$, and
$`h(t)\ge t(\log(1/t)+1-t)`$ gives $`q_0 g(1/700)>0.006`$.
On $`0<t\le 1/20`$, the function $`f`$ is concave as a function of $`g`$,
since
```math
\frac{f'(t)}{g'(t)}=\frac{1+t}{2\sqrt t\log(1/t)}
```
decreases there by $`\log(1/t)>2(1+t)/(1-t)`$.
Write $`a g+b`$ for its tangent at $`t_0`$. Then $`a>1.9`$ and $`b\ge0`$.
For all $`x`$ we have
```math
\sqrt{d(x)}\le \sqrt{2\log 2}\,[a h(x)+b x].
```
For $`1-x\le1/20`$ this follows from the tangent and $`d(x)\le2(1-x)\log2`$.
For $`x\le1/2`$ use $`\sqrt{d(x)}\le x`$ and $`h(x)\ge 2x\log2`$.
In between, $`t=1-x\in[1/20,1/2]`$ satisfies
$`h(t)/\sqrt t\ge\sqrt t(\log(1/t)+1/2)>3/4`$, by checking both endpoints
of the latter function and its interior maximum. The elementary bounds
$`0.69<\log2<0.694`$, $`\log20>2.9`$, $`6.5<\log700<6.6`$ used here
follow, for instance, from the logarithm expansion given below.

Consequently
```math
\frac{\|\mathbb E v(x)\|^2}{e}
 \le \frac{2(\log 2)q t_0}{(1-t_0)h(t_0)}
 \le \frac{2(\log 2)q}{(1-t_0)(\log(1/t_0)+1-t_0)}<0.19q.
```
Equation (3) gives at least $`4.12qe\ge2.50496e`$, proving (2).
The case $`e=0`$ follows from (3) as well.

## A local dual inequality

Assume now $`0.006\le e\le h(q)\le h(q_0)<0.670`$.
Choose a function $`Z`$ of $`x,y`$ taking values in positive four-vectors.
This choice can depend on the coordinate and $`e`$. For a vector
$`p=(p_{st})_{s,t=1}^2\in[0,1]^4`$, put
```math
K_*(p)=\prod_{s,t}p_{st}^{1/6},\qquad
 K_{jk}(p)=\prod_{s,t}
 \begin{cases}
 p_{st}^{1/6}&(s,t)=(j,k),\\
 (1-p_{st})^{1/6}&(s,t)\ne(j,k)
 \end{cases}
 \quad (1\le j,k\le3).
```
Require for any two values
$`z,w`$ in the range of $`Z`$ that
```math
N(z,w):=\max_p\left[z_0w_0K_*(p)+
       \sum_{j,k=1}^3z_jw_kK_{jk}(p)\right]\le1.\qquad\text{(4)}
```
At the four histories, use $`z=Z(x,y)`$ from the first pair and $`w`$ from the
second, with $`p_{st}=P_{00}+P_{st}`$. The ten summands in (4) then form
a subprobability measure on the ten joint statuses. Its cross entropy
against their actual conditional law is at least the entropy of that law
by the log-sum inequality. On each status of positive conditional
probability every selected factor is positive, including when some
$`p_{st}`$ are endpoints. The contribution of the products involving
$`p`$ to that cross entropy, averaged over histories, is $`4L/6`$.
The contribution of the weights is $`-2\mathbb E[\pi(x,y)\cdot\log Z(x,y)]`$,
by conditioning each pair on its own histories. Hence
```math
L+\tfrac32R\ \ge\ \mathbb E J_Z(x,y),\qquad
 J_Z(x,y)=3\left(h(x)+h(y)+\pi(x,y)\cdot\log Z(x,y)\right).\qquad\text{(5)}
```

## The certificate

The [integer verifier](../code/verify-resampling.cpp) gives a grid, knots and
fourteen coefficient lists. Each list covers a closed interval of $`e`$.
The intervals cover $`[0.006,0.670]`$. For the chosen list let
```math
\begin{aligned}
 W(x)&=\sum_{j} w_j(\min(x,t_j)-xt_j),\\
 B(x,y)&=a_0+a_1(x+y)+a_2xy+a_3(h(x)+h(y))\\
       &\quad+a_4(xh(y)+yh(x))+a_5h(x)h(y)\\
       &\quad+W(x)(y-q_0)+W(y)(x-q_0).
 \end{aligned}
```
Here $`t_j`$ are knots on the grid and the coefficients are in order
$`a_0,\ldots,a_5,w_1,\ldots`$. The following finite tests suffice.

1. Check $`a_5\le0`$, $`a_4\ge0`$, $`a_3+a_4\le3`$,
   $`2a_1+(q_0+q)a_2\ge0`$ at $`q=q_0,1`$, and
   $`a_4h(t_j)+W(t_j)\ge0`$ at every knot. The last inequality then holds
   throughout $`[0,1]`$ by concavity between successive knots and vanishing
   at the endpoints. By independence, taking expectations of $`B`$ and
   subtracting its value with the mean set to $`q_0`$ gives
```math
(q-q_0)\left[2a_1+(q+q_0)a_2+
   2\mathbb E(a_4h(x)+W(x))\right]\ge0.
```
   Check at both endpoints of the entropy interval that
```math
a_0+2a_1q_0+a_2q_0^2+2(a_3+a_4q_0)e+a_5e^2-\tfrac52 e>10^{-4}.
```
   The inequality extends to the interval by concavity. Thus
   $`\mathbb E B(x,y)>(5/2+10^{-4})e`$ as $`e<1`$.
2. Each grid rectangle $`I`$ gets a positive vector $`z_I`$ independent of the
   list and a positive scalar $`c_I`$ for each list. Check at all four corners
   $`J_{z_I}(x,y)-B(x,y)\ge3\log c_I`$, where the vector is held constant.
   On the rectangle the left side is separately concave. For example the
   coefficient of $`h(x)`$ is $`3-a_3-a_4y-a_5h(y)\ge0`$, and the remaining
   terms are affine in $`x`$. Thus $`Z=z_I/c_I`$ on this rectangle gives
   $`J_Z\ge B`$ everywhere. Either choice is valid on a grid boundary.
3. Check $`N(z_I,z_{I'})\le c_I c_{I'}`$ for every rectangle pair and every
   list, which gives (4) by homogeneity. Exchanging $`x,y`$ interchanges
   entries 1 and 2 of $`z_I`$ and preserves the maximum by permuting rows
   or columns of $`p`$. Interchanging the two rectangles transposes $`p`$.
   Hence the verifier uses one triangle of grid rectangles and unordered
   pairs allowing repetition.

Together (5) and these finite inequalities prove (2).

### Bounding the continuous maximum in (4)

Fix an arbitrary interior reference $`p^*`$ and evaluate all ten summands
of (4) there. For a position $`i`$ of the four-vector, write $`D_i,E_i`$
for the sums of terms using respectively $`p_i^*`$ and $`1-p_i^*`$ in
that position. For each term, divide the four factors at $`p`$ by their
counterparts at $`p^*`$. The product is the geometric mean of the four
ratios of underlying probabilities raised to power $`2/3`$. Replacing
this by the arithmetic mean and then using Hölder's inequality gives
```math
N(z,w)\le\tfrac14\sum_i
 \max_{0\le t\le1}
 \left[D_i(t/p_i^*)^{2/3}+E_i((1-t)/(1-p_i^*))^{2/3}\right]
 =\tfrac14\sum_i
 \left[\frac{D_i^3}{(p_i^*)^2}+\frac{E_i^3}{(1-p_i^*)^2}\right]^{1/3}.
```
The five terms using four complementary probabilities can be combined.

### Arithmetic and reproducibility

The [replay instructions](../code/README.md) give the command, toolchain
and expected counts. The verifier stores the grid, knots, entropy endpoints and coefficients
as integers over $`10^8`$. It checks all inequalities using integer bounds
in units of $`2^{-40}`$. For $`1\le x\le2`$ and $`t=(x-1)/(x+1)`$ it uses
```math
2\sum_{j=0}^{15} \frac{t^{2j+1}}{2j+1}\ \le\ \log x
 \ \le\ 2\sum_{j=0}^{15} \frac{t^{2j+1}}{2j+1}
       +\frac{2(1/3)^{33}}{33(1-1/9)}.
```
The remainder is below one fixed-point unit. Powers of two reduce
the other logarithms to this interval. For positive roots an integer
power comparison certifies the upper endpoint.

Floating-point computations propose positive weights, scalars and
interior references. They need no accuracy hypothesis because the
integer tests establish the inequalities for the actual proposed
values. The coefficient lists were found by linear programming using
the corner tests and the bilinearity of the expression inside (4) in
the two weight vectors. The verification does not depend on optimality
or on replaying the search.


---

[References](../references.md) · [Reproducible certificates](../code/README.md)
