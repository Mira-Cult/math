# Many patterns on the columns above the infimum

[Back to the collection overview](../README.md)


We give a necessary condition on families approaching the
[abundance infimum](nonattainment.md), assuming it is strictly below
one half. The estimate concerns log cardinalities of projections,
which can exceed the entropies of the corresponding patterns in a
uniform row. It leaves Frankl's union-closed sets conjecture open.
All logarithms are natural.

Let $`c`$ be the infimum and suppose $`c<1/2`$. In a
[family in the model](../README.md#the-conjecture) $`\mathcal F`$
with union $`U`$, let $`X`$ be uniform,
$`p_i=\Pr(i\in X)`$ and $`a=\max p_i`$. For $`V\subseteq U`$ put
```math
r(V)=\log|\{x\cap V:x\in\mathcal F\}|,\qquad
 V_y=\{i:p_i>y\}.
```
We will show, as $`a\to c`$,
```math
\int_c^a r(V_y)\,dy=\Omega_c(\log(1/(a-c))).           \tag{1}
```
Thus both $`\sum_i (p_i-c)_+=\Omega_c(\log(1/(a-c)))`$ and
```math
r(V_c)=\Omega_c\big(\log(1/(a-c))/(a-c)\big).
```
Indeed $`r(V_y)\le |V_y|\log 2`$ and $`r(V_y)\le r(V_c)`$.
The first consequence also holds counting only distinct columns, by
removing duplicates. The second requires many different row patterns
on the points of frequency **strictly above** $`c`$, without counting
the remaining columns.

## Erase after conditioning

Use the [universal law](random-families.md) $`\beta`$ and notation $`L_t`$ for the expected log
number of unions from $`t`$ independently sampled symbol families.
Write $`G(z)=\sum_{t\ge2}\beta_t z^t`$. For any fixed set $`S\subseteq U`$
let $`P_S`$ be the law of $`X_S`$ and $`Q_{t,S}`$ the law of the OR of
$`t`$ independent patterns from $`P_S`$. Put
```math
D_t(S)=\mathbb E_{z\sim Q_{t,S}}[-\log P_S(z)],\qquad
 J_u=\{i\notin S:(1-u)p_i>c\},\quad 0\le u\le1.
```
All the patterns have positive probability under $`P_S`$ by closure.
We claim the finite bound
```math
\sum_t\beta_t D_t(S)-H(P_S)
 \le\int_0^1\!\big[H(X_{J_u}\mid X_S)+
                 (G'(1)-G'(u))r(J_u)\big]\,du
 \le (1+1/c)\int_0^1 r(J_u)\,du.                       \tag{2}
```

Sample $`u`$ uniformly on $`[0,1]`$ independently of $`X`$. Take all rows
of $`\mathcal F`$ having the pattern of $`X`$ on $`S\cup J_u`$, then erase
the points of $`S\cup J_u`$ from those rows. This is a nonempty
union-closed family $`A`$. The erasure is injective within the fibre.
For each $`i\notin S`$ the mean frequency in $`A`$ is
$`p_i\Pr(i\notin J_u)=\min(p_i,c)`$ by total probability.
For $`i\in S`$ it is zero. The universal inequality therefore applies,
and
```math
L_1=\log|\mathcal F|-H(P_S)-
            \int_0^1 H(X_{J_u}\mid X_S)\,du.
```

In $`t`$ draws sort the thresholds as $`u_1<\cdots<u_t`$, almost surely
distinct. For any choice of pre-erasure rows in the $`t`$ fibres, their
union $`Y`$ has a prescribed pattern $`z`$ on $`S`$. It has at most
$`|\mathcal F|P_S(z)`$ possibilities. Given $`Y`$, the actual output
equals $`Y`$ outside $`S\cup J_{u_1}`$ and is zero on $`S\cup J_{u_t}`$.
On each $`J_{u_j}\setminus J_{u_{j+1}}`$ it is the restriction of the
union of the pre-erasure rows in positions $`j+1,\ldots,t`$. This is
a row of $`\mathcal F`$, so on this difference there are at most
$`\exp(r(J_{u_j}))`$ possible patterns. Thus
```math
L_t\le\log|\mathcal F|-D_t(S)
          +t\int_0^1(1-u^{t-1})r(J_u)\,du,
```
since a particular threshold $`u`$ is not the maximum with probability
$`1-u^{t-1}`$. Now (2) follows from $`L_1\le\sum_t\beta_t L_t`$ and
$`G'(1)\le1/c`$. In particular for $`S=\{i\}`$ and $`p_i<1/2`$ the left
side of (2) is at least
$`p_i(1-p_i)\log((1-p_i)/p_i)>0`$.

## Applying the upper-tail estimate

For sufficiently small $`a-c`$ take the constants $`\delta,\gamma,T,b_T`$
from the [exact-pattern argument](large-upper-sets.md#sampling-exact-patterns). For any
probability vector $`w`$ supported on $`|p_i-c|\le2\delta`$ let
```math
K=-\log\Pr(w\cdot X\ge1/2+\delta),\qquad
 k=\lfloor K/(1+b_T)\rfloor .
```
Sample a list of $`k`$ independent points of law $`w`$, allowing
repetitions, and let $`S`$ be its set of distinct points. Removing
repeated coordinates and reordering does not change $`D_t(S)`$ or
$`H(P_S)`$. For $`k`$ above a fixed constant, (6) there gives
```math
\mathbb E_S[D_t(S)-H(P_S)]\ge \gamma k\qquad(t\ge2).
```
For $`t\ge T`$, the OR of the first $`T`$ list patterns is bounded
coordinatewise by the final OR. Hence the final pattern probability
is bounded by the tail probability used in the second line of (6).
This use of the sampling argument needs no empty row. Averaging (2) now gives
```math
K\le C\left(1+\int_0^1 r(\{i:(1-u)p_i>c\})\,du\right)
 \le C'\left(1+\int_c^a r(V_y)\,dy\right),             \tag{3}
```
by the substitution $`y=c/(1-u)`$.

When $`\varnothing\in\mathcal F`$, the [concentration estimate](large-upper-sets.md#consequences) supplies such a vector $`w`$ with
$`\Pr(w\cdot X\ge1/2+\delta)=O_c(a-c)`$. Thus (3) gives (1). If the
empty row is missing, adjoin it. This decreases each frequency, so
$`V_y`$ for the enlarged family is a subset of the old $`V_y`$, and
the log number of patterns increases by at most $`\log 2`$ on any
fixed set of points. The integrated cost thus increases by at most
$`(a-c)\log 2`$, whereas $`\log(1/(a-c))`$ can only increase. This
proves (1) as stated.


---

[References](../references.md) · [Reproducible certificates](../code/README.md)
