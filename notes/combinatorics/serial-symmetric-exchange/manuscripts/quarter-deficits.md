# Full serial exchange with a quarter-rank girth deficit bound

We strengthen the [dense exchange graph result](dense-exchanges.md) for large
ranks. The proof uses the transition distribution, uniform subset operators and
coefficient recurrence of that manuscript. We restate the estimates needed here.
The [algorithm](linear-queries.md) uses the same argument to construct the
orderings.

## Theorem and setup

Let $`A,B`$ be disjoint sets of size $`n>0`$ and $`M_1,M_2`$ rank-$`n`$ matroids on
$`A\sqcup B`$ in which both $`A`$ and $`B`$ are bases. As before, $`d(N)=n+1-g(N)`$,
where $`g(N)`$ is the size of a smallest circuit. Suppose
```math
 \max\{d(M_1^*),d(M_2)\}+\max\{d(M_1),d(M_2^*)\}\le n/4.\qquad\text{(Q)}
```
For all sufficiently large $`n`$ there is a monotone path from $`A`$ to $`B`$ through
common bases, exchanging one element of $`A`$ for one of $`B`$ at each step. The
rank threshold is absolute.

For [Gabow's two-block problem](../README.md#the-open-problem), restrict the matroid $`M`$ to
the two labeled occurrence blocks and use $`M_1=M`$, $`M_2=M^*`$. Then (Q) becomes
**$`d(M)+d(M^*)\le n/4`$**. Both complementary blocks are bases of $`M`$ at every
step because the second common-basis condition tests the complement of the first
block.

A level-$`j`$ state is a pair $`(X,Y)`$ of $`j`$-subsets of $`A,B`$ respectively. It is
feasible when the first block $`(A-X)\cup Y`$ is a common basis. The second block
is its complement. A length-$`m`$ interval has prescribed lower and upper states
related by inclusion on each side, differing by $`m`$ labels per side. At relative
level $`j`$, a uniform state uses independent uniform $`j`$-subsets of the $`m`$
available labels on each side, added to the lower state. The reference law does
not condition on feasibility. The forward graph joins two remaining labels if
adding both leads to a feasible state. The reverse graph uses deletions instead.
Only changes inside the interval are considered.

For a direction and a threshold $`\gamma`$, an exception is a feasible state whose
graph in that direction misses more than a $`\gamma`$ fraction of the possible
neighbors at some vertex. Call an interval **good** if in each direction, at
each level with at least $`m/100`$ labels remaining per side in that direction,
the fraction of all states that are exceptions at threshold $`0.295`$ is at most
$`m^{-16}`$.

We prove two estimates.

1. In any sufficiently long good interval with feasible endpoints there
   is a full path between the endpoints. For any fixed $`0<\theta<1/10`$,
   if we choose a uniform integer distance in $`[\theta m,2\theta m]`$
   from either endpoint, a uniform state at this distance is feasible
   with probability at least $`1/400`$ for sufficiently large $`m`$.
2. Under (Q), in the entire interval from level zero to $`n`$, the
   exceptional fraction at threshold $`0.294`$ when $`j`$ labels remain per
   side in either direction is at most $`e^{-cj}`$ for some absolute
   $`c>0`$ and all sufficiently large $`j`$.

The second estimate implies that the entire interval is good for all
sufficiently large $`n`$. The first then proves the theorem. The first estimate
holds for arbitrary feasible families with the stated interval properties. The
second uses both matroids.

## The walk inside a good interval

Write $`K_m=\lfloor99m/100\rfloor`$. Use the two walks of
[dense exchange graphs](dense-exchanges.md), each through $`K_m`$ transitions,
taking an unrestricted independent uniform increment at each exceptional or
infeasible state. At every other state use the
[transition with uniform marginals](dense-exchanges.md#a-transition-with-uniform-marginals).
In either case the conditional transition density $`w`$ relative to independent
uniform additions has row and column means one and satisfies
```math
 \mathbb E(w-1)^2\le\epsilon,\qquad
 \epsilon=0.295/(1-0.295)=59/141,\qquad R=1-\epsilon=82/141 .
```
In the reverse walk use omissions from the upper state as the growing sets. In
either direction the density $`g_j(X,Y)`$ of the current pair of $`j`$-sets,
relative to independent uniform sets, has uniform marginals. Put
$`E_j=\mathbb E(g_j-1)^2`$.

Recall the [subset operators](dense-exchanges.md#uniform-subset-operators) on
uniform spaces of subsets of $`m`$ labels. $`D_k`$ averages over one addition from a
$`k`$-set, and $`U_k`$ is its adjoint, averaging over one deletion. Use compatible
orthonormal bases of modes of degree $`s`$, allowing multiplicities. At transition
$`k`$ into a level with such a mode,
```math
 D_k e_{k+1,s}=a_{k,s}e_{k,s},\qquad
 a_{k,s}^2=1-\lambda_s/J_k,\qquad
 J_k=(k+1)(m-k),\qquad \lambda_s=s(m+1-s).
```
Take the right side of the first equality to be zero at the first appearance of
a mode. A mode of degree $`s`$ occurs from level $`s`$ through $`m-s`$, since
$`J_k-\lambda_s=(k+1-s)(m-k-s)`$. In particular no mode first appears past the
midpoint, since then $`D_s U_s`$ would have a negative eigenvalue. At $`s=m`$
exclude this possibility directly since the top level has dimension one. For a
uniform flag $`(X,X+x)`$ the residuals
```math
 r_{k,s}(X,x)=
 \frac{e_{k+1,s}(X+x)-D_ke_{k+1,s}(X)}{\sqrt{1-a_{k,s}^2}}
```
are orthonormal over the positive-degree modes present at level $`k+1`$.

In the
[coefficient recurrence](dense-exchanges.md#bounding-the-departure-from-uniformity)
write $`c_j=c_{j,s,t}`$ for one product-mode coefficient of $`g_j-1`$. Both degrees
are positive by uniform marginals. Write $`z_k=z_{k,s,t}`$ for the coefficient of
$`g_k(w-1)`$ against $`r_{k,s}(X,x)r_{k,t}(Y,y)`$ under independent uniform flags.
Then
```math
 c_{k+1}=a_{k,s}a_{k,t}c_k+
 \sqrt{(1-a_{k,s}^2)(1-a_{k,t}^2)}\,z_k,\qquad
 \sum_{s,t}z_{k,s,t}^2\le\epsilon(1+E_k),
```
with multiplicities included and $`c_j=0`$ before the first common level.

## A sharper energy estimate

Let $`E_{11,j}`$ be the contribution of the degree pair $`(1,1)`$ to $`E_j`$. We claim
```math
 E_{11,j}\le\epsilon/(1-j/m)\qquad (j\le m/2).
```
To see this choose an orthonormal basis of centered functions $`\phi_a`$ on the
$`m`$ labels with uniform probability. The corresponding degree-one functions at
level $`j`$ are
```math
 e_{j,a}(X)=\sqrt{\frac{m-1}{j(m-j)}}\sum_{x\in X}\phi_a(x).
```
Sampling without replacement gives their orthonormality, and averaging over one
deletion verifies compatibility with the operators. Their residuals after adding
$`x`$ to a $`k`$-set $`X`$ are
```math
 r_{k,a}(X,x)=
 \sqrt{\frac{(m-1)(m-k)}{m(m-k-1)}}
 \left(\phi_a(x)-\frac1{m-k}\sum_{v\notin X}\phi_a(v)\right).
```
For each fixed $`X`$ and $`k+1\le m/2`$, the conditional squared norm over $`x`$ of
any linear combination with coefficients $`b_a`$ is at most
$`\frac{m-1}{m-k-1}\sum_a b_a^2`$. Indeed omit the centering in the variance bound
and extend the sum of squares over the unused labels to all labels. The factor
becomes $`(m-1)/(m-k-1)\le1/(1-(k+1)/m)`$. Equivalently,
$`\sum_a|\mathbb E_x f(x)r_{k,a}(X,x)|^2\le\frac{m-1}{m-k-1}\mathbb E_x f(x)^2`$
by duality.

For the coefficients $`z_{k,ab}`$ of these two degree-one spaces, apply Bessel's
inequality on the second flag, then Jensen's inequality over $`X`$ using the
probability weights $`g_k(X,Y)`$ relative to uniform at fixed $`Y`$. This yields
```math
\begin{aligned}
 \sum_{a,b}z_{k,ab}^2
 &\le\sum_a\mathbb E_{Y,y}
 \left|\mathbb E_X g_k(X,Y)\,\mathbb E_x[(w-1)r_{k,a}(X,x)]\right|^2\\
 &\le \frac{m-1}{m-k-1}\mathbb E_{X,Y}g_k(X,Y)\,\mathbb E_{x,y}(w-1)^2
 \le\epsilon/(1-(k+1)/m) .
\end{aligned}
```
The marginal identity $`\mathbb E_X g_k(X,Y)=1`$ justifies Jensen's step. On
degree $`(1,1)`$ the two scalar multipliers in the coefficient recurrence are
$`a_{k,1}^2`$ and $`1-a_{k,1}^2`$. Thus the vector recurrence is a convex
combination and proves the claim, starting at zero.

Now take a pair of positive degrees $`s,t`$ and put
```math
 J_k=(k+1)(m-k),\qquad v_k=\max(\lambda_s,\lambda_t)/J_k .
```
Cauchy–Schwarz in the coefficient recurrence gives
```math
 c_{k+1}^2\le (1-v_k)c_k^2+v_k z_k^2.
```
Indeed put $`z=\min(\lambda_s,\lambda_t)/J_k`$ and take the inner product of
$`(\sqrt{1-z},\sqrt z)`$ with $`(\sqrt{1-v_k}\,c_k,\sqrt{v_k}\,z_k)`$. Divide by
$`v_k`$ and sum the consecutive transitions for this pair. The coefficient of
$`c_j^2`$ on the left is at least $`1-(m-2j)/\max(\lambda_s,\lambda_t)`$, since
$`J_j-J_{j-1}=m-2j`$. At the final level of the sum the same lower bound holds,
since $`J_j\ge\max(\lambda_s,\lambda_t)`$ there. Sum over the modes and subtract
$`\epsilon E_j`$ at each level, including the final one. The bound on
$`\sum z_{k,s,t}^2`$ gives
```math
 \sum_{j=1}^{K_m}\sum_{s,t}
 \left(R-\frac{m-2j}{\max(\lambda_s,\lambda_t)}\right)c_{j,s,t}^2
 \le K_m\epsilon ,
```
where mode multiplicities are understood.

Write $`u=j/m`$, $`v=|1-2u|`$, and $`z_+=\max(z,0)`$. We use four groups of
nonconstant product modes, with weights as follows.

* On $`(1,1)`$, leave the weight $`R+v`$ unchanged on the second half and raise $`R-v`$ on the first half to
  $`R-v+3v^2/(4(R+v))`$.
* On the groups with both degrees positive and maximum degree $`d=2,3`$, keep the displayed weights $`R-(m-2j)/\lambda_d`$.
* On all remaining nonconstant modes, use $`R-(m-2j)_+/\lambda_4`$. This is a decrease wherever the original density has nonzero coefficients, since it has uniform marginals.

The cost of the degree-one adjustment, divided by $`m`$, has limit superior at
most
```math
 \frac{3\epsilon}{4}\int_0^1\frac{v^2\,dv}{(R+v)(1+v)}
 \le \frac{3\epsilon}{8(1+\sqrt R)^2}<0.051 .
```
Here the degree-one estimate is used for $`u\le1/2`$. For the inequality use
$`(R+v)(1+v)\ge v(1+\sqrt R)^2`$. Thus the sum of the adjusted weighted energies
is at most $`(0.99\epsilon+0.051+o(1))m`$. The adjusted weights are uniformly
bounded and bounded below by $`0.05`$ for all sufficiently large $`m`$. For the
first group on the first half, the adjusted weight is $`(R^2-v^2/4)/(R+v)`$,
minimized at $`v=1`$. For all other groups the limiting minimum is at least
$`R-1/2`$. In particular $`\sum_{j=1}^{K_m} E_j=O(m)`$. We also have
$`\sum_{j=1}^k E_j\le100k`$ for $`k\le m/2`$. Indeed the same telescoping estimate
through level $`k`$ has right side $`k\epsilon`$ before the adjustment, which costs
at most $`2\epsilon`$ per level by the degree-one estimate.

## Removing the exceptional walks and pairing the modes

The probability of meeting an exception before the last transition is at most
$`m^{-8}\sum_{j<K_m}\sqrt{1+E_j}=O(m^{-7})`$ by Cauchy–Schwarz. The walk starts
from a feasible endpoint. If we drop paths that encountered an exception at any
previous transition, the remaining subprobability density $`g_j^0`$ is supported
on reachable states. Its mass is $`1-O(m^{-7})`$ uniformly in $`j`$. Thus a uniform
state at that level is reachable with probability at least
$`(1-O(m^{-7}))^2/(1+E_j)`$. For fixed $`\theta`$ as in the first estimate, the
average energy on the integers in $`[\theta m,2\theta m]`$ is at most $`300`$ for
large $`m`$ by the short sum bound. Convexity therefore gives the promised $`1/400`$
lower bound for sampling a feasible state.

Call levels $`m-K_m\le j\le K_m`$ central. At these levels the adjusted energy
computed on the nonconstant coefficients of $`g_j^0`$ is at most that for $`g_j`$,
up to $`o(1)`$ uniformly. To check this, the first three groups together have
dimension $`O(m^6)`$ and are invariant under separate permutations of the two sets
of labels. On such a space the sum of the squares of an orthonormal basis at any
point is constant by transitivity, hence equals its dimension. The coefficient
vector of the removed mass on these spaces therefore has norm at most
$`O(m^3)O(m^{-7})=O(m^{-4})`$. This changes the squared norms by $`o(1)`$, since
$`E_j=O(m)`$. The total squared norm cannot increase as $`0\le g_j^0\le g_j`$, and
the constant coefficient changes by $`o(1)`$. This proves the assertion also for
the remaining group.

Complementation of subsets identifies the groups at forward level $`j`$ with the
respective reverse groups at level $`m-j`$. Indeed degree spaces through degree
$`d\le3`$ are spanned, at these central levels, by indicators that a specified set
of size at most $`d`$ is contained in the random subset. This follows by lifting
point indicators from the lower levels by repeated $`U_k`$ and using the
compatible bases. Inclusion-exclusion shows that complementation carries these
spans to the corresponding spans, hence it preserves their consecutive
orthogonal differences. This description also gives the invariance just used.

At each central level the geometric mean of the forward and reverse weights on
each corresponding group is at least $`h(v)-o(1)`$ uniformly, where
```math
 h(v)=\sqrt{\min\{R^2-v^2/4,\ R(R-v/4)\}} .
```
This follows directly from the weights. In particular
$`(R+v)(R-v+3v^2/(4(R+v)))=R^2-v^2/4`$. If no complete path exists, the two
surviving subprobability densities at that cut have disjoint supports. Their
nonconstant projections therefore have inner product $`-1+O(m^{-7})`$. By
Cauchy–Schwarz within each group and arithmetic-geometric mean, the two adjusted
energies together at that cut are at least $`2h(v)-o(1)`$.

Sum over central levels and use the two upper estimates. Along any sequence of
counterexamples with $`m\to\infty`$ this would give
```math
 \int_0^{0.98} h(v)\,dv\le 0.99\epsilon+0.051.
```
But $`h`$ is concave on this interval as the minimum of two concave functions. Its
values at $`0,0.6,0.98`$ exceed $`0.58,0.49,0.31`$, respectively. The piecewise
linear lower bound thus integrates to more than $`0.47`$, whereas the right side
is less than $`0.466`$. This proves existence of a complete path.

## A hyperplane count

We now prove the second estimate. Write $`\beta,\beta'`$ for the two maxima in (Q)
divided by $`n`$, ordering the matroids so that $`\beta\le\beta'`$. For $`N`$ one of
$`M_1,M_2,M_1^*,M_2^*`$ use an upper bound $`p`$ on $`d(N^*)/n`$ as follows.

| $`N`$ | $`M_1`$ | $`M_1^*`$ | $`M_2`$ | $`M_2^*`$ |
|---|---|---|---|---|
| $`p`$ | $`\beta`$ | $`\beta'`$ | $`\beta'`$ | $`\beta`$ |

If the same matroid occurs twice we may treat the two occurrences separately.
The two bounds assigned to a matroid and its dual sum to at most $`1/4`$. Every
hyperplane of $`N`$ has size at most $`n-1+pn`$ since its complement is a cocircuit.

For independent uniform subsets $`X\subseteq A`$, $`V\subseteq B`$ of sizes $`j`$ and
$`j-1`$, put $`Q=(A-X)\cup V`$ and let
```math
 B_j(t)=\Pr(Q\text{ independent in }N,\ |\mathrm{cl}_N(Q)\cap X|\ge t).
```
Use a star for the same probability in $`N^*`$ with $`A,B`$ interchanged. All bounds
are proved for both orientations of the two blocks. We round real thresholds up.

First, for integers $`1\le t\le j-1`$,
```math
 B_j(t)\le\binom jt\binom{j-1}t\left(\frac{pn}{n-j+1}\right)^t.
```
Indeed on the event in question take $`t`$ of the indicated $`X`$ labels together
with $`A-X`$, an independent set. Finish a basis of the hyperplane by $`j-1-t`$
labels from $`V`$. Expose those positions in a uniform ordering of $`V`$. At most
$`pn`$ further labels of this hyperplane are possible, and each remaining position
must land there. The case $`t=j`$ is impossible.

For $`j\ge2`$ and an integer $`1\le t\le pn`$, a more precise estimate is
```math
 B_j(t)\le j(j-1)B_{j-1}^*(\lambda(j-1))+
 \frac{j(pn-t+1)}{(n-j+2)t(1-\lambda)}B_{j-1}(t-1)\qquad\text{(B)}
```
for $`0<\lambda<1`$. Let $`Q`$ be independent, $`H=\mathrm{cl}_N(Q)`$ and
$`x\in H\cap X`$. Call $`y\in V`$ available if $`Q-y+x`$ is independent. If some such
$`x`$ has fewer than $`(1-\lambda)(j-1)`$ available labels, choose $`x'\in X-H`$ (it
exists since $`A`$ spans). Remove $`x`$ from the dual basis complementary to $`Q+x'`$.
The result is $`(B-V)\cup(X-\{x',x\})`$. Its span contains all unavailable $`y`$.
This follows because $`Q-y+x+x'`$ is a basis exactly when $`Q-y+x`$ is independent.
For uniformly random distinct $`x',x`$ in $`X`$, the set $`X-\{x',x\}`$ is uniform of
size $`j-2`$ independently of $`V`$. A union bound over the two positions gives the
first term of (B).

Otherwise, on the event of $`B_j(t)`$ there are at least $`t(1-\lambda)(j-1)`$
replacements $`x`$ for $`y`$ preserving the hyperplane $`H`$. Each result has $`n-j+1`$
labels in $`A`$ and $`j-2`$ in $`B`$, with at least $`t-1`$ omitted $`A`$ labels inside
$`H`$. To undo the replacement, choose one of the $`n-j+1`$ labels in $`A`$ and an
omitted $`B`$ label of $`H`$, of which at most $`pn-t+1`$ exist. Dividing by the
sample space sizes, whose ratio is $`\binom n{j-2}/\binom nj`$, gives the second
term. For $`t>pn`$ the probability is already zero.

## Exponential tails

We say a threshold gives an exponential tail if the corresponding probability is
at most $`e^{-cj}`$ with an absolute $`c>0`$ for all sufficiently large $`j`$,
uniformly in the instances. We can decrease this constant at each of a bounded
number of updates.

First obtain starting bounds for $`B_j`$ and $`B_j^*`$. For the smaller bound
$`p=\beta\le1/8`$, the counting bound gives
```math
 B_j\left(\frac{0.65j}{1-j/n}\right)\le e^{-0.01j},
```
where the event is taken as empty for $`j=n`$ or any threshold at least $`j`$.
Indeed for $`\theta=0.65/(1-j/n)<1`$ the bound has log divided by $`j`$ at most
$`2H(\theta)+\theta\log(\theta/(8\cdot0.65))`$, where
$`H(x)=-x\log x-(1-x)\log(1-x)`$. We used $`\binom jt\le e^{jH(t/j)}`$, obtained
from the probability of exactly $`t`$ successes at parameter $`t/j`$. Rounding the
threshold up only decreases this bound. After division by $`\theta`$ this function
decreases on $`[0.65,1)`$, since its derivative is
$`2\log(1-\theta)/\theta^2+1/\theta<0`$. Its value at $`0.65`$ suffices.

For $`p=\beta'`$ we next obtain an exponential tail at threshold $`0.72j`$. For
clarity, consider an iteration of (B) starting there and continuing for
$`\lfloor0.005j\rfloor`$ steps. Write $`k,t`$ for the current level and integer
threshold, and put $`u=k/n`$. If $`t>pn`$ the probability on the left is zero.
Otherwise
```math
 t\ge0.715 k,\qquad u\le(1/4)/0.715<0.35 .
```
Use $`\lambda=0.65/(1-(k-1)/n)`$, so the first term of (B) is exponentially small
up to a polynomial factor by the preceding bound. The multiplier of
$`B_{k-1}(t-1)`$ is at most
```math
 \frac{p-0.715u+1/n}{0.715(1-u+2/n)(1-\lambda)} .
```
The denominator exceeds the numerator by at least $`0.715\cdot0.35-1/4-1/n`$ and
is bounded above by two. Hence the multiplier is uniformly less than one by a
positive constant for all large $`j`$. The iteration proves exponential decay.

More generally, from $`B_j^*(\lambda j)`$ exponentially small at a constant
$`\lambda\le0.72`$, we get the same conclusion for
```math
 B_j\left(\left(\frac p{1-\lambda}+\eta\right)j\right),
 \qquad \eta=10^{-4}.
```
The threshold coefficient may depend on the two bounds and is fixed across
levels. Iterate (B) for $`\lfloor\eta j/2\rfloor`$ steps. Now $`t\ge b k`$ with
$`b=p/(1-\lambda)+\eta/2`$. The preceding multiplier bound with $`b`$ in place of
$`0.715`$ has denominator exceeding the numerator by at least
```math
 b(1-\lambda)-p-1/n\ge0.28\eta/2-1/n,
```
so is again bounded away from one. In both iterations the proof is uniform. If
$`\xi<1`$ bounds the multiplier and an earlier tail has rate $`c>0`$, the
probability after $`h`$ iterations is at most
```math
 j^3 e^{-c(j-h)}+\xi^h .
```
This follows by summing the first terms in (B) and bounding the last probability
by one. We can stop with zero remainder whenever $`t>pn`$ or $`t\ge k`$. Since $`h`$
is a fixed positive fraction of $`j`$ up to rounding, the new threshold gives an
exponential tail.

Apply the latter update once to the smaller bound to get its starting
coefficient $`0.48`$, since $`(1/8)/(1-0.72)+\eta<0.48`$. Now iterate simultaneously
from $`a=0.48,\ b=0.72`$, for the bounds $`\beta,\beta'`$ respectively, by
```math
 a'=\frac{\beta}{1-b}+\eta,\qquad b'=\frac{\beta'}{1-a}+\eta .
```
Each coefficient decreases monotonically, since the map is increasing in both
inputs and maps the starting pair below itself. As long as $`s=a+b\ge0.294`$, the
drop in $`s`$ is at least
```math
 (a-a')(1-b)+(b-b')(1-a)
 \ge s-s^2/2-1/4-2\eta>0.0005
```
for $`s\in[0.294,1.2]`$. Thus after at most $`2000`$ iterations both tails at the
resulting coefficients are exponentially small and the coefficients sum to at
most $`0.294`$. In particular a common absolute rate can be used, since there are
only a bounded number of updates. These coefficients apply simultaneously to all
four matroid occurrences in the table and either orientation of the blocks.

## From hyperplanes to forbidden neighbors

Sample a uniform state with $`j`$ remaining positions in the forward direction.
Remove from its first block the outgoing label at a fixed position in a uniform
order of the remaining outgoing labels. The result has the law of $`Q`$ above with
$`A,B`$ interchanged. Indeed it consists of a uniform $`(j-1)`$-subset of $`A`$ and an
independent uniform $`(n-j)`$-subset of $`B`$. The omitted $`j`$ labels of $`B`$ are
exactly the possible incoming labels. If the current state is feasible then $`Q`$
is independent in both matroids. In each, the forbidden incoming labels are
exactly those in its span. The two threshold coefficients for $`M_1,M_2`$ sum to
at most $`0.294`$.

For an incoming label instead use the complementary block, removing the chosen
incoming label there and working in $`M_1^*,M_2^*`$. Their two coefficients have
the same sum. A union bound over positions and the matroids still gives an
exponential tail. Interchanging $`A,B`$ gives the reverse direction. This proves
the second estimate and the theorem.
