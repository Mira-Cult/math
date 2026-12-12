# At most seven occurrences and small local intersections

[Back to the collection overview](../README.md)


This special case of Frankl's union-closed sets conjecture extends the
[six-occurrence argument](six-generators.md) at a smaller intersection
threshold. It uses a [finite integer check](../code/verify-ratio7.cpp).
The extra estimate comes from deleting low vertices when their conditional
probabilities are large.

**Theorem.** Let $`A_1,\ldots,A_n`$ be a nonempty finite list of nonempty
finite sets. Suppose that every point lies in at most seven of them, and
that for each $`i`$ there is a probability distribution $`a_{ip}`$ on $`A_i`$
with
```math
\sum_{p\in A_i\cap A_j}a_{ip}\le 10^{-50}\qquad (j\ne i).
```
Under every increasing probability law on the distinct unions of the
$`A_i`$, including the empty union, some point has probability at least half.

## 1. The sample and the two kinds of deletion

Use the setup of the [five-occurrence proof](five-generators.md),
§§1–3. Index vertices by $`[n]`$, and use the distinct edges
$`E_p=\{i:p\in A_i\}`$. If the conclusion fails there is a random
admissible $`S`$, a union of edges with antitone law, satisfying
```math
\Pr(e\subseteq S)>1/2\qquad\text{for every edge }e.                 \tag{1}
```
Entropies and logarithms use bits and $`b=1/\ln 2`$.

Use $`M=15\cdot 10^{48}`$ reference points at each vertex and sample $`B`$
at rate $`\theta=1.2\cdot10^{-8}`$. Each reference choice excludes mass
at most $`6\cdot10^{-50}`$ from the next choices, so we can take all the
lists with pairwise disjoint petals $`J_{ip}=E_p\setminus\{i\}`$ at each
vertex. Empty petals may be repeated. Use eligibility coins with
parameters $`\theta^{6-|J_{ip}|}`$. For each vertex the eligibility
indicators are independent with mean $`\theta^6`$, independently of whether
the vertex itself is sampled.

Write $`W`$ for the record of the chosen downset, $`B`$, $`S\cap B`$, the
coins and the test orders. Use the same high and low partition
$`A\sqcup L=[n]`$, with $`B\subseteq L`$. Write $`X=S\cap A`$, $`Y=S\cap L`$,
$`m_i=\Pr(i\in X)`$, $`\ell_i=\Pr(i\in L\setminus B)`$. As there,
```math
m_i>(1-\theta)/2,\qquad 2m_i-\Pr(i\in A)>\ell_i,\qquad
 \ell_i<.501.                                                       \tag{2}
```

For **any** $`i\in S\setminus B`$ delete $`i`$, take the union of all edges
still contained, and call its low part $`\pi_i Y`$. The deletion is bad
if some other present vertex of $`A\cup B`$ is lost. Write $`u_i^H,u_i^L`$
for the probabilities of bad deletion with $`i`$ high and low respectively,
and $`u_i=u_i^H+u_i^L`$. The argument for (3) there gives
```math
\sum_i u_i\le6.01\theta\sum_i\ell_i.                               \tag{3}
```
Indeed a blocking vertex can block at most six deletions, and conditional
on $`S`$ it has probability at most
$`\theta+1/M+\exp(-M\theta^6)<1.00001\theta`$ of belonging to $`A\cup B`$.
Here $`M\theta^6>44`$ and $`\exp(1)>5/2`$. The complementary probability
contributes to $`\ell_i`$ at the blocking vertex.

Fix $`W,X=x`$. Local probabilities and entropies will be conditional on
these values. Write $`f_i(W,x)=H(Y\mid\pi_i Y)`$ for $`i\in x`$, zero
otherwise, and $`f_i=\mathbb E f_i(W,X)`$. By the high deletion bound
(4) there with tangent one,
```math
f_i+16u_i^H\ge b(2m_i-\Pr(i\in A))>1.44\ell_i.                    \tag{4}
```

For $`i\in L\setminus B`$ write $`p_i^*=\Pr(i\in Y\mid W,X=x)`$, and
let $`\lambda_i=1`$ if $`p_i^*>.705`$, zero otherwise. Set $`\lambda_i=0`$
and $`p_i^*=0`$ outside $`L\setminus B`$. Define
```math
D(p)=\sup_{0\lt t\le2^{14}}[\log t+b-bt(1-p)].
```
It agrees with $`-\log(1-p)`$ until $`1-p=2^{-14}`$ and continues
linearly. In particular $`1<D(p)\le16`$ when $`p>.705`$.

For a low deletion extend the projection by $`\pi_i Y=Y`$ when $`i`$ is
absent. Then for $`i\in L\setminus B`$,
```math
H(Y\mid\pi_i Y)\ge D(p_i^*)-16\Pr(\text{bad deletion of }i\mid W,X=x).
                                                                         \tag{5}
```
Indeed $`Y`$ is uniform on a fiber of size $`N_x`$. Include all absent
inputs with the good ones and let their combined fraction be $`g`$.
Their projections lie in the same fiber with $`i`$ absent, giving at
most $`(1-p_i^*)N_x`$ outputs. Here we use the downset property and
preservation of $`A\cup B`$. Conditioning on this event and its complement
gives a lower bound $`g\log(g/(1-p_i^*))`$. Its tangent in $`g`$ at
$`t(1-p_i^*)`$ gives $`g(\log t+b)-bt(1-p_i^*)`$. This last bound holds
also if $`p_i^*=1`$, since then $`g=0`$. Using $`\log t+b\le16`$ proves (5).

## 2. Charging the low entropy

For fixed $`W,x`$, order the edges meeting $`L`$. Let
$`U_e=1_{e\subseteq S}`$ and $`v_e=H(U_e\mid U_{<e})`$. The indicators
determine $`Y`$ and those avoiding $`i`$ can be read after its deletion.
Thus both the high cost $`f_i(W,x)`$ and, for low $`i`$, the left side
of (5) are bounded by $`\sum_{e\ni i} v_e`$. In particular
$`\sum_i f_i(W,x)\le6H(Y)`$. Split each $`v_e`$ into nonnegative amounts
$`z_{ei}`$ on $`i\in e\cap L`$ satisfying (4) of the six-occurrence proof.
For every suffix $`R`$ and every $`J\subseteq L`$ this gives
```math
\sum_{e\in R,\ i\in J} z_{ei}\le H(Y\cap J\mid U_{\text{before }R}).
                                                                         \tag{6}
```

Use the following simultaneous choices, with all local amounts zero
off $`L`$. Expectations include a possible random resolution of ties.
```math
\begin{aligned}
 h_i^0&=\sum_{e\ni i} z_{ei},&
 \widetilde h_i&=\sum_{e\ni i}\gamma_{ei}z_{ei},&
 h_i&=\mathbb E\widetilde h_i,\\
 F_i&=f_i+16u_i^H+\mathbb E[\lambda_i(D(p_i^*)-h_i^0)],&
 r_i&=h_i/(F_i+h_i),\\
 \kappa&=.99989,&
 K&=\max\left(\kappa,\max_e\sum_{i\in e}r_i\right),&
 s_i&=r_i/K.
 \end{aligned}
```
Order edges by nondecreasing
$`\tau_e=\sum_{i\in e\cap A}s_i+\sum_{i\in e\cap L}\lambda_i s_i`$ and set
```math
\gamma_{ei}=\max\left(.02,\frac{\tau_e-\lambda_i s_i}{1-s_i}\right)
 \qquad(i\in e\cap L).
```
Indeed $`h_i^0\le1`$ by (6), with zero on pinned bits, and
$`.02\le\gamma_{ei}\le1`$ by the edge sum bound on $`s`$. These choices
exist by the same fixed point argument as in §2 of the six-occurrence
proof. More explicitly, use trial coordinates $`h_i\in[0,\ell_i]`$ and
$`F_i-f_i-16u_i^H\in[0,16\ell_i]`$. For any fixed list of orders, one
per $`W,x`$, choose fixed splits (6). The displayed expectations map this
box continuously into itself. By (4), $`F_i>1.44\ell_i`$ and
$`s_i\le1/(2.44\kappa)<.41`$ throughout. Weight the maps proportionally
to $`(1-m\Delta)_+`$ where $`\Delta`$ is the largest positive part of
$`\tau_d-\tau_e`$ over pairs $`d`$ preceding $`e`$ in any order of the list,
or zero if there are none. Sorted lists have weight before normalization
one. Apply Brouwer's theorem and let $`m\to\infty`$ along a subsequence
on which trial points and weights converge. Only sorted choices have
positive limiting weight, proving the assertion.

Multiply the costs in (4)–(5) by $`r_i`$, including the low costs only
where $`\lambda_i=1`$. More precisely, by the upper bounds using $`v_e`$,
```math
\sum_i r_i(F_i-16u_i)
 \le \mathbb E\sum_{e,i}(K\tau_e-\lambda_i r_i)z_{ei}
 \le \sum_i(K-r_i)h_i.
```
Since $`r_iF_i=(1-r_i)h_i`$, it follows that
$`(1-K)\sum_i h_i\le16\sum_i r_i u_i`$. But
```math
\sum_i h_i\ge .02\,\mathbb E H(Y\mid W,X=x)
 \ge .02\sum_i f_i/6>.02\cdot1.439\sum_i\ell_i/6
```
by (3)–(4). This rules out $`K=\kappa`$ since
$`(1-\kappa)\cdot.02\cdot1.439/6>16\cdot.41\cdot6.01\theta`$.
Fix an edge $`e`$ with $`\sum_{i\in e}s_i=1`$.

## 3. The retained vertices and rounding

Put $`w=1/72`$ and take the following integers $`T_k`$.
```math
\begin{array}{c|rrrrrrr}
 k&1&2&3&4&5&6&7\\ \hline
 T_k&31&48&52&56&61&66&72
 \end{array}
```
Keep the $`k`$ largest weights in $`e`$, choosing the smallest $`k`$ for
which their sum is at least $`wT_k`$. Write $`I`$ for these vertices.
We have $`2\le k\le7`$ since $`s_i<.41`$. Choose $`p_i\le s_i`$ on $`I`$
with sum $`wT_k`$ and each $`p_i\ge w(T_k-T_{k-1})`$. Indeed minimality
of $`k`$ keeps each coordinate above this bound even if the entire
excess is subtracted from it. Here and below $`p_i`$ denotes a weight,
distinct from the conditional probability $`p_i^*`$.

Round $`p_i`$ to either adjacent multiple $`q_i=n_i w`$ with the correct
mean, constant total and nonpositive pairwise covariances, independently
of the earlier random variables. Use the two-coordinate procedure of
§4 in the six-occurrence proof. Thus $`T_k-T_{k-1}\le n_i\le30`$.
Define
```math
\begin{aligned}
 d(v)&=1+\tfrac12\min(0,v-11w)+4(v-11w)_++2(v-14w)_+,\\
 d_i&=d(q_i),\qquad a_i=\frac{d_i q_i}{1-q_i},\qquad
 D_i=d_i+(1-q_i)d'_+(q_i),\\
 P(n)&=\sum_{i\in I}\frac{.501D_i w}{4 n_i(1-q_i)(1-q_i-w)},\qquad
 P_*(n)=\max_{i\in I}\frac{D_iw^2}{4(1-q_i)^2}.
 \end{aligned}
```
Writing $`\mathbb E_n`$ for this rounding, we have
```math
\mathbb E_n\sum_{i\in I}(a_i F_i-d_i h_i)
 \le \mathbb E_n P(n)+.0009.                                      \tag{7}
```
Indeed $`r_i\ge K p_i`$ gives the upper bound
```math
\frac{h_i d_i(q_i-p_i)}{p_i(1-q_i)}
 +\frac{h_i a_i}{p_i}(1/\kappa-1)
```
for a summand. For $`p_i=(m+t)w`$, $`0\le t<1`$, put
$`D=d(p_i)+(1-p_i)d'_+(p_i)`$. The first term has mean
```math
\frac{h_i D w}{(1-mw)(1-(m+1)w)}\frac{t(1-t)}{m+t}.
```
This follows by linearity of $`d`$ on the grid interval. It is paid
by the mean contribution to $`P`$ because $`D_i\ge D`$, $`h_i<.501`$,
$`t(1-t)\le1/4`$ and $`1/(m+t)\le(1-t)/m+t/(m+1)`$.
For the second terms use $`d(v)/(1-v)\le1+8v`$ on $`[0,30w]`$, by checking
the endpoints of the three linear pieces after clearing the denominator.
Since $`q_i\le p_i+w`$, the sum of their means is at most
```math
.501(1/\kappa-1)[7+8(1+7w)]<.0009.
```

## 4. Using the edge in the low entropy bound

Fix $`W,x`$ and the chosen order. Write
```math
H=I\cap A,\quad Q=I\cap x,\quad J=I\setminus H,\quad
 R=\{i\in J:\lambda_i=1\}.
```
Use $`Y_J=Y\cap J`$. Write $`\mathcal B_J(v)`$ for the weighted sum of
conditional bit entropies on $`Y_J`$ in nonincreasing order of weight
$`v_i\ge0`$. As in §3 of the six-occurrence proof, this is convex in $`v`$,
and any vector satisfying the entropy capacities of $`Y_J`$ has scalar
product with $`v`$ at most $`\mathcal B_J(v)`$. Both statements follow by
combining the entropy bounds on prefixes with successive differences
of the weights.

Set $`v_i=d_i+\lambda_i a_i`$ for $`i\in J`$. For a vector $`z`$ of weights
on $`I`$ put
```math
\alpha(z)=\min_{i\in J}d(z_i)
 \min\left(.98,\frac{\sum_{j\in J\setminus(R\cup\{i\})}z_j}{1-z_i}\right),
```
interpreted as zero for $`J=\varnothing`$. Then
```math
\mathbb E_n\sum_{i\in J}(d_i\widetilde h_i+\lambda_i a_i h_i^0)
 \le\mathbb E_n\left[\mathcal B_J(v)-\alpha(q) I(Y_J;U_e)+P_*(n)\right].
                                                                         \tag{8}
```
Here $`I(Y_J;U_e)`$ denotes mutual information in the local law. For the
proof take $`J\ne\varnothing`$. Up through edge $`e`$ in the order, all
amounts $`z_{fi}`$ for $`i\in J`$ have
$`d(p_i)(1-\gamma_{fi})\ge\alpha(p)`$. Indeed $`\tau_f\le\tau_e`$ and
$`1-s_i-\tau_e+\lambda_i s_i`$ includes every weight in the numerator
defining $`\alpha(s)`$ for this $`i`$, with $`s_j\ge p_j`$. Also
$`\mathbb E_n d_i=d(p_i)`$. Thus for the expectation on the left we
can charge every amount with weight $`\mathbb E_n v_i-\alpha(p)`$ and
charge the suffix strictly after $`e`$ with an additional $`\alpha(p)`$.
Apply (6) first on the full order and then on the suffix. The result
is at most
```math
\mathcal B_J(\mathbb E_n v)-\alpha(p)H(Y_J)+\alpha(p)H(Y_J\mid U_e).
```
Use convexity and $`I(Y_J;U_e)\le1`$ to reduce (8) to
$`\mathbb E_n\alpha(q)\le\alpha(p)+\mathbb E_n P_*(n)`$.

For this last bound use the minimizing $`i`$ and branch at $`p`$. The
constant $`.98`$ branch follows by linear interpolation. Otherwise put
$`g(t)=d(t)/(1-t)`$, $`T=\sum_{j\in J\setminus(R\cup\{i\})}q_j`$.
Since $`q_i`$ takes at most two values and $`g`$ increases, pairwise
nonpositive covariance gives $`\mathbb E_n[Tg(q_i)]\le
(\mathbb E_n T)(\mathbb E_n g(q_i))`$. The interpolation error at
$`p_i=(m+t)w`$ is
```math
\mathbb E_n g(q_i)-g(p_i)
 =\frac{D w^2 t(1-t)}{(1-p_i)(1-mw)(1-(m+1)w)} ,
```
with $`D`$ as in (7). Here $`\mathbb E_n T\le1-p_i`$. For $`t\ge1/2`$,
convexity gives
$`\mathbb E_n(1-q_i)^{-2}\ge(1-mw)^{-1}(1-(m+1)w)^{-1}`$.
For $`t<1/2`$ we can instead use the following slightly sharper comparison
valid for all $`t`$. Writing $`a=1-mw`$, $`b'=1-(m+1)w`$, we have
```math
(1-t)\frac{b'}a+t\frac a{b'}
 \ge 2\sqrt{t(1-t)}\ge4t(1-t).
```
This proves the required estimate using $`D_i\ge D`$.

## 5. A finite local inequality

For every rounded pattern the verifier supplies $`0<B_0\le32`$ and
$`0\le c_i\le32`$ on $`I`$. For each choice $`Q\subseteq H\subseteq I`$
put
```math
R_Q=\sum_{i\in Q} a_i(\log t_{Q,i}+b)-
       b\sum_{i\in H\setminus Q}a_i t_{Q\cup\{i\},i}
```
using tangents $`0<t_{Q,i}\le2^{14}`$ for $`i\in Q`$. They can depend on
the rounded pattern and $`H`$. The high deletion argument (11) of the
five-occurrence proof gives
```math
\sum_{i\in I}a_i(f_i+16u_i^H)\ge\mathbb E_{W,X} R_Q.                  \tag{9}
```

Put $`P_1=\Pr(U_e=1\mid W,X=x)`$. For $`I\cap B=\varnothing`$ the
finite check will show
```math
\begin{aligned}
 R_Q+\tfrac12\left(B_0+\sum_{i\in I}c_i\right)
 -\sum_{i\in Q}c_i-P(n)-P_*(n)-.001\quad\quad\quad\quad&\\
 \ge\mathcal B_J(v)-\alpha(q) I(Y_J;U_e)
 -\sum_{i\in R}a_i D(p_i^*)+B_0P_1.&
 \end{aligned}
\tag{10}
```
It also ensures that the left side is always at least
$`\sum_{i\in J}d_i`$. This already suffices if $`Q\ne H`$ since $`P_1=0`$,
$`\mathcal B_J(v)\le\sum_{i\in J}v_i`$ and $`D(p_i^*)>1`$ on $`R`$.
If $`I\cap B\ne\varnothing`$ we have (10) with an additional $`B_0`$
on the left by the same elementary estimate.

To see that (10) finishes the proof, average over the rounding and all
other random choices. Use (8)–(9), retaining the low term of $`F_i`$.
This gives
```math
\begin{aligned}
 \mathbb E_n\sum_{i\in I}(a_iF_i-d_i h_i)
 \ge {}&\mathbb E_n\left[P(n)+B_0(\Pr(e\subseteq S)-1/2)
             +\sum_{i\in I}c_i(m_i-1/2)\right]\\
 &+.001-32\cdot7\theta .
 \end{aligned}
```
By (1) and (2) the right side exceeds
$`\mathbb E_n P(n)+.0009`$, contradicting (7).

## 6. Reducing (10) to scalar bounds

For fixed $`H`$ write
```math
M_0=\tfrac12\left(B_0+\sum_{i\in I}c_i\right)
  -\sum_{i\in J}d_i-P(n)-P_*(n)-.001.
```
Process $`Q\subseteq H`$ with proper subsets earlier. Given its
incoming tangents, set
```math
M_Q=M_0+\sum_{i\in Q}\left[a_i(\log t_{Q,i}+b)-c_i\right].
```
For $`Q\ne H`$ use
$`t_{Q\cup\{i\},i}=M_Q/(b a_i|H\setminus Q|)`$ for $`i\in H\setminus Q`$,
with downward rounding as described below. The outgoing terms then
cost at most $`M_Q`$. At $`Q=H`$ it suffices to bound the right side of
(10) by $`M_H+\sum_{i\in J}d_i`$. For empty $`J`$ use the bound $`B_0`$.

Assume $`J\ne\varnothing`$, $`Q=H`$, $`I\cap B=\varnothing`$, and fix
$`R\subseteq J`$. Write $`\alpha=\alpha(q)`$. Since $`\mathcal B_J(v)-
\alpha H(Y_J)=\mathcal B_J(v-\alpha)`$, it remains to bound
```math
\mathcal B_J(v-\alpha)+\alpha H(Y_J\mid U_e)
 +B_0 P_1-\sum_{i\in R} a_i D(p_i^*).                              \tag{11}
```
Choose two nonnegative scalars $`x_0,y_0\le256`$. Set $`t_0=.705`$ and
```math
E(x_0)=
 \begin{cases}
 b x_0 t_0+\log(1-t_0)& x_0\le1/(1-t_0),\\
 b(x_0-1)-\log x_0& x_0>1/(1-t_0).
 \end{cases}
```
For $`i\in R`$, $`D(p_i^*)\ge b x_0 p_i^*-E(x_0)`$. This uses the tangent
at $`t_0`$ with a possibly reduced slope on $`[t_0,1]`$ in the first case,
and the defining supremum of $`D`$ in the second. For $`i\in J\setminus R`$
use $`p_i^*\le t_0`$. Consequently the final term in (11) is bounded by
```math
C_0-\sum_{i\in J}v_i z_i p_i^*,\qquad
 C_0=\sum_{i\in R}a_i E(x_0)+\sum_{i\in J\setminus R}d_i y_0 t_0 ,
```
where $`z_i=b x_0 a_i/v_i`$ on $`R`$ and $`z_i=y_0`$ otherwise.

Define $`Z=\sum_{i\in J}z_i`$, $`L_0=\sum_{i\in J}\log(1+2^{-z_i})`$,
and take $`L_1=\log(2^{L_0}-2^{-Z})`$ for $`k=7`$, $`L_1=L_0`$ otherwise.
Then
```math
H(Y_J\mid U_e)-\sum_{i\in J} z_i p_i^*
 \le (1-P_1)L_1-P_1 Z.                                               \tag{12}
```
Indeed $`U_e=1`$ forces all bits of $`Y_J`$ to be one. For $`U_e=0`$ use the
entropy bound with weights $`2^{-\sum_{i\in T}z_i}`$ on patterns
$`T\subseteq J`$. When $`k=7`$ we kept the entire edge, so $`Q=H`$ excludes
the all-ones pattern under this conditioning. This accounts for the
subtraction in $`L_1`$.

Start with $`U=\alpha L_1`$, $`V=B_0-\alpha Z`$. If $`k<7`$ replace
$`V`$ by $`\max(U,V)`$, since even all ones need not imply $`U_e=1`$ then.
Thus the bonus in (12) multiplied by $`\alpha`$ and augmented by $`B_0P_1`$
is bounded by the expected value of $`V`$ for all ones and $`U`$ otherwise.
In nondecreasing order of $`v_i`$, set $`w_i=v_i-\alpha>0`$ and update
simultaneously
```math
U\longleftarrow U+w_i\log(1+2^{-z_i}),\qquad
 V\longleftarrow w_i\log\left(2^{U/w_i}+2^{V/w_i-z_i}\right).
```
This eliminates the last bit in the entropy order, using the two cases
according as the remaining prefix contains a zero or consists of ones.
Indeed $`\max_{0\le p\le1}[w_i h_2(p)+(1-p)u+pv]
=w_i\log(2^{u/w_i}+2^{v/w_i})`$ for binary entropy $`h_2`$ in bits.
At the empty prefix we obtain the bound $`C_0+V`$ on (11).

## 7. Exact verification

The [checker](../code/verify-ratio7.cpp) uses floating point to propose
$`B_0,c_i`$ and the two scalars for each low pattern. Its acceptance tests
use only integer arithmetic. It checks the sorted patterns of $`n_i`$
and uses equal $`c_i`$ for equal $`n_i`$. Permutations within equal groups
therefore allow taking a single representative for each $`H`$ and then
each $`R`$. It checks every $`Q\subseteq H`$ for that representative.
The counts of high patterns include $`J=\varnothing`$, those of low
patterns exclude it.

| $`k`$ | Sorted patterns | High patterns | Low patterns |
|---:|---:|---:|---:|
| 2 | 7 | 27 | 53 |
| 3 | 98 | 756 | 2,422 |
| 4 | 509 | 7,415 | 35,854 |
| 5 | 1,132 | 29,166 | 204,074 |
| 6 | 2,319 | 100,743 | 995,698 |
| 7 | 1,805 | 114,750 | 1,506,886 |

The fixed point unit is $`1/N`$ for $`N=144\cdot10^9`$. Proposed numbers
are rounded to that grid and checked to be in range. The $`d_i`$ are
exact. Round the penalties up, $`M_0`$ and each incoming term down.
Compute the outgoing tangents with the rounded margin, rounding
$`b a_i`$ up in the denominator and the quotient down. Check each
tangent against $`(0,2^{14}]`$ and each margin against $`[0,512]`$.
In (11) round $`v_i`$ up and $`\alpha`$ down, which increases the bound.
For the fields round $`C_0`$ up and $`z_i`$ down. Use an upper bound
on $`L_0`$ in the increasing function defining $`L_1`$ and round both
updates up. The second update is increasing in both inputs. At
inputs $`u,v`$ (here $`v=V-w_i z_i`$) it equals
```math
\max(u,v)+w_i\log(1+2^{-|u-v|/w_i}).
```

For natural logarithms on $`[1,2]`$ put $`z=(x-1)/(x+1)`$. Use
$`2\sum_{j\ge0}z^{2j+1}/(2j+1)`$ through degree 25 with remaining
tail at most $`2(1/3)^{27}/(27(1-1/9))<1/N`$. Use powers of two for
range reduction and divide by bounds on $`\ln 2`$ to get base-two
logarithms. For $`2^{-x}`$ with $`x\ge0`$, write $`x=n+t`$ with $`n`$ an
integer and $`0\le t<1`$. Use $`2^{-n}/\exp(t\ln 2)`$ and the
degree-16 Taylor sum for the exponential with positive remainder at
most $`2/17!<1/N`$. For $`n\ge38`$ use $`[0,1/N]`$ directly.

The verifier uses signed 64-bit storage and signed 128-bit products.
Quotients are checked to have scaled magnitude below $`2^{58}`$.
Here $`d_i\le2.5`$, $`a_i<2`$, $`v_i<5`$, and $`0\le z_i\le512`$.
A single field offset has magnitude below $`1100`$, and at most seven
terms occur in any sum. The initial and updated values for $`U,V`$
have magnitude below $`10^5`$ by the maximum formula above. The logarithm
inputs are checked in $`(0,16384]`$ and the high incoming terms have
magnitude below $`150`$. These bounds keep all ordinary additions within
64 bits. Fixed point products are widened before multiplication.


---

[References](../references.md) · [Reproducible certificates](../code/README.md)
