# At most six occurrences and small local intersections

[Back to the collection overview](../README.md)


This special case of Frankl's union-closed sets conjecture extends the
[five-occurrence argument](five-generators.md) to six occurrences at the
cost of a smaller allowed intersection. The new step is to split conditional
entropy along an ordering of the edges and reduce the charges to low vertices.
The proof uses a [finite integer calculation](../code/README.md#six-occurrence-bound).

**Theorem.** Let $`A_1,\ldots,A_n`$ be a nonempty finite list of nonempty
finite generators. Suppose every point lies in at most six generators.
For each $`i`$ suppose there is a probability distribution $`a_{ip}`$ on
$`A_i`$ with
```math
\sum_{p\in A_i\cap A_j}a_{ip}\le10^{-34} \qquad(j\ne i).
```
Then under every increasing probability law on the distinct unions of
the generators, including the empty union, some point has probability
at least one half.

## 1. Preliminary estimates

Follow §§1–2 of the five-occurrence argument. The vertices are the
generator indices, with edges $`E_p=\{i:p\in A_i\}`$. If the conclusion fails
then there is an antitone random admissible set $`S`$, a union of edges,
with
```math
\Pr(e\subseteq S)>1/2\quad\text{for every edge }e.\qquad\text{(1)}
```
Use $`M=10^{33}`$ reference points at each vertex, $`\theta=5\cdot10^{-7}`$
as the sampling rate, and eligibility coins of parameter
$`\theta^{5-|J_{ip}|}`$ where $`J_{ip}=E_p\setminus\{i\}`$. Each reference
choice excludes mass at most $`5\cdot10^{-34}`$ from the next possibilities
so the lists with pairwise disjoint $`J_{ip}`$ exist, allowing repetitions
for empty $`J_{ip}`$. For each $`i`$ its eligibility indicators are independent
of each other and of whether $`i`$ is sampled, with common mean $`\theta^5`$.

Retain the notation $`W`$ for the chosen downset and sampling record,
$`B`$ for the sampled vertices, $`A\sqcup L`$ for the resulting high and low
partition, $`X=S\cap A`$, $`Y=S\cap L`$, $`m_i=\Pr(i\in X)`$,
$`\ell_i=\Pr(i\in L\setminus B)`$, $`u_i`$ for the probability of a bad
deletion of $`i\in X`$, $`f_i`$ for the mean conditional entropy lost by
projection of $`Y`$ under deletion, and $`F_i=f_i+16u_i`$. As there,
```math
m_i>(1-\theta)/2,\qquad 2m_i-\Pr(i\in A)>\ell_i,\qquad
 F_i>1.44\ell_i,\qquad \sum_i u_i\le 2.6\cdot10^{-6}\sum_i\ell_i.\qquad\text{(2)}
```
For the last bound, a vertex blocking deletion can block at most five
others and has conditional probability at most
$`\theta+1/M+\exp(-M\theta^5)<5.1\cdot10^{-7}`$ of lying in $`A\cup B`$ given
$`S`$, since $`M\theta^5=31.25`$ and $`\exp(1)>2`$. The bound on $`F_i`$ uses
$`b=1/\ln 2>1.44`$.

Fix $`W,X=x`$. All local entropies below are conditional on these values.
Write $`Y_T=Y\cap T`$. Order the distinct edges meeting $`L`$, and let
$`U_e=1_{e\subseteq S}`$, $`v_e=H(U_e\mid U_{<e})`$. As in (6) of the
five-occurrence proof, the indicators recover $`Y`$ and those avoiding $`i`$
are determined by the projection after deleting $`i\in x`$. Consequently
```math
f_i(W,x)\le \sum_{e\ni i}v_e,\qquad
 \sum_i f_i(W,x)\le 5 H(Y).\qquad\text{(3)}
```

## 2. Splitting entropy along the edge order

We split each $`v_e`$ into nonnegative amounts $`z_{ec}`$ supported on
$`c\in e\cap L`$ so that **every suffix** $`D`$ of the edge order satisfies
```math
\sum_{e\in D,\,c\in T}z_{ec}
 \le H(Y_T\mid U_{\text{before }D}) \qquad(T\subseteq L).\qquad\text{(4)}
```
Work backwards from the empty suffix. When prepending $`e`$, the conditional
entropy capacities increase. For each $`T`$ containing $`e\cap L`$ the
increase is exactly $`v_e`$ since $`U_e`$ is determined by $`Y_T`$. Thus the
residual capacity on any such $`T`$ is at least $`v_e`$. Add mass up to
$`v_e`$ on the coordinates of $`e\cap L`$, respecting the new capacities.
If a maximal addition falls short, each such coordinate lies in a tight
set $`T`$. Unions of tight sets are tight by submodularity of conditional
entropy and additivity of the coordinate sums. This contradicts the
residual capacity bound. This proves (4).

For a trial vector $`0\le h_i\le\ell_i`$ put
```math
r_i=\frac{h_i}{F_i+h_i},\qquad
 \kappa=.9997,\qquad K=\max\left(\kappa,\max_e\sum_{i\in e}r_i\right),
 \qquad s_i=r_i/K.
```
By (2), $`r_i<.41`$ and $`s_i<.41`$, since $`1/(2.44\kappa)<.41`$.
Order edges meeting $`L`$ by nondecreasing $`\tau_e=\sum_{i\in e\cap A}s_i`$.
For $`c\in e\cap L`$ define
```math
\gamma_{ec}=\max(1/4,\tau_e/(1-s_c))\in[1/4,1].
```
We may choose $`h`$ and random tie resolutions so that
```math
h_c=\mathbb E \widetilde h_c,\qquad
 \widetilde h_c=\sum_{e\ni c}\gamma_{ec} z_{ec} \quad(c\in L),
 \qquad \widetilde h_c=0 \quad(c\notin L).\qquad\text{(5)}
```
Expectations include $`W,X`$ and the choice of order.

Here are details of the fixed point. For each possible $`W,x`$ and each
order, fix one split (4), independent of $`h`$. For a fixed list of orders,
one per $`W,x`$, the right side of (5) is continuous in $`h`$, even when those
orders are unsorted. It maps into the box $`\prod_i[0,\ell_i]`$ by (4) on
singletons, since pinned bits have zero entropy. Define the discrepancy of
the list as the largest $`(\tau_d-\tau_e)_+`$ for $`d`$ earlier than $`e`$ in
any of its orders, or zero for an empty maximum. For a positive integer
$`m`$, mix these finitely many maps with weights proportional to the
positive parts of one minus $`m`$ times the discrepancy. The denominator
is positive since sorted choices exist. Brouwer's fixed point theorem
applies to this continuous map of the box. Pass to a subsequence as
$`m\to\infty`$ on which the fixed points and mixing weights converge.
Any list carrying positive limiting mass is sorted at the limiting
point, giving (5).

From (2), (3), and $`\gamma_{ec}\ge1/4`$,
```math
20\sum_c h_c\ge\sum_i f_i>(1.44-16\cdot2.6\cdot10^{-6})\sum_i\ell_i.
```
On multiplying the first inequality in (3) by $`r_i`$, summing and
averaging, each $`z_{ec}`$ on the right has multiplier at most
$`K\tau_e\le(K-r_c)\gamma_{ec}`$. Thus
```math
\sum_i r_i f_i\le \sum_c(K-r_c)h_c.
```
Since $`r_i F_i=(1-r_i)h_i`$, this implies
$`(1-K)\sum_i h_i\le16\sum_i r_i u_i`$. If $`K=\kappa`$, the left side
exceeds $`.0003\cdot1.439\sum_i\ell_i/20`$, while the right side is at
most $`16\cdot.41\cdot 2.6\cdot10^{-6}\sum_i\ell_i`$, a contradiction.
Hence $`K>\kappa`$. Fix an edge $`e`$ with $`\sum_{i\in e}s_i=1`$.

## 3. Discounting the entropy of one edge

Still fixing $`W,x`$, let $`J=e\cap L`$, $`H=e\cap A`$. For nonnegative
weights $`d_i`$ on $`J`$, let $`\mathcal B_J(d)`$ be the weighted sum of
conditional entropies of bits of $`Y_J`$ given their predecessors in
nonincreasing order of weight. This is convex in $`d`$. Indeed each order
gives an entropy vector satisfying all subset constraints
$`\sum_{i\in T}z_i\le H(Y_T)`$ for $`T\subseteq J`$. Combining the constraints
on decreasing-weight prefixes shows that $`\mathcal B_J`$ is the maximum
over orders. Similarly $`(d_i-\alpha)_{i\in J}`$ yields
$`\mathcal B_J(d)-\alpha H(Y_J)`$ whenever $`0\le\alpha\le\min_{i\in J} d_i`$.

We have the stronger estimate
```math
\sum_{i\in J}d_i\widetilde h_i
 \le \mathcal B_J(d)-\alpha H(U_e),\qquad
 \alpha=\min_{i\in J} d_i\left(1-\max(1/4,\tau_e/(1-s_i))\right).
\qquad\text{(6)}
```
Take $`\alpha=0`$ if $`J`$ is empty. Otherwise all amounts $`z_{fi}`$ with
$`i\in J`$ charged up to and including $`e`$ have multiplier
$`d_i\gamma_{fi}\le d_i-\alpha`$. Later amounts have multiplier at most
$`d_i`$. Use (4) on the full order with weights $`d_i-\alpha`$, then on
the suffix after $`e`$ for the remaining weight $`\alpha`$. The result is
at most
```math
\mathcal B_J(d)-\alpha H(Y_J)+\alpha H(Y_J\mid U_e),
```
giving (6) because $`U_e`$ is determined by $`Y_J`$. For any subset of $`e`$
the unstrengthened bound with $`\alpha=0`$ also follows directly from (4).

## 4. Rounding the local weights

Use one of two cases.

1. If $`|e|\le5`$, or some $`s_i\le.034`$ on $`e`$, there is a subset of
   size at most five with $`r_i`$ summing to at least $`.965`$, since
   $`\kappa(1-.034)>.965`$. Pad with zeros to length $`k=5`$, choose
   $`0\le p_i\le r_i`$ summing to $`.965`$, and set $`w=.965/30`$.
2. Otherwise $`k=6`$, take all of $`e`$, let $`p_i=s_i`$, and set $`w=1/90`$.

Round $`p_i`$ independently of all earlier randomness to adjacent multiples
$`q_i=n_iw`$, preserving their individual expectations and the total
exactly, with pairwise nonpositive covariances. Indeed move two
fractional coordinates of $`p/w`$ in opposite directions until one reaches
the nearest integer, randomizing between directions to preserve the
means. Continue until all are integral. Each pair's product is
conditionally unchanged in expectation unless both coordinates move,
when its expectation decreases. The integer ranges are $`0\le n_i\le13`$
for $`k=5`$ and $`3\le n_i\le37`$ for $`k=6`$.

Write $`I=\{i:n_i>0\}`$. For $`i\in I`$ put
```math
\begin{array}{c|cc}
 k& d_i & c_i\\ \hline
 5&1.4q_i& d_i(.8+3.5q_i)\\
 6&q_i+.058&d_i(.65+3.82q_i+1.25(q_i-1/6)^2).
 \end{array}
 \qquad a_i=\frac{d_i q_i}{1-q_i}.
```
Let $`D=1.4`$ if $`k=5`$, $`D=1.058`$ if $`k=6`$, and define
```math
P(n)=\sum_{i=1}^k\frac{D\cdot.501\,w}
 {\max(1,4n_i)(1-n_iw)(1-(n_i+1)w)}.
```
Then
```math
\mathbb E_n\sum_{i\in I}(a_i F_i-d_i h_i)
 \le\mathbb E_n P(n)+.0004\,1_{k=6}.\qquad\text{(7)}
```
For $`k=5`$ this is the rounding estimate (10) of the five-occurrence proof.
For $`k=6`$ write
```math
a_i F_i-d_i h_i
 =\frac{h_i d_i(q_i-p_i)}{p_i(1-q_i)}
   +\frac{h_i a_i}{p_i}(1/K-1).
```
If $`p_i=(m+t)w`$, $`0\le t<1`$, the first term has mean
```math
\frac{D h_i w}{(1-mw)(1-(m+1)w)}
 \frac{t(1-t)}{m+t}
```
using $`d_i/(1-q_i)=D/(1-q_i)-1`$. This is paid by the mean contribution
to $`P`$ since $`h_i\le\ell_i<.501`$, $`t(1-t)\le1/4`$, and
$`1/(m+t)\le(1-t)/m+t/(m+1)`$. The expected sum of the second terms
is at most
```math
.501(1/\kappa-1)\frac{1+6w+6\cdot.058}{1-.41-w}<.0004
```
using $`\mathbb E q_i=p_i`$ and $`q_i\le p_i+w`$.

## 5. Using the local entropy saving after rounding

Write $`H=I\cap A`$, $`J=I\setminus H`$ and $`Q=I\cap X`$. For $`k=6`$ let
$`\alpha(q)`$ denote (6) computed with $`d_i=q_i+.058`$ and $`q`$ in
place of $`s`$, so $`\tau_e`$ there becomes $`\sum_{i\in H}q_i`$. For $`k=5`$
take $`\alpha(q)=0`$. Choose any $`0\le\alpha'\le\alpha(q)`$, allowed to
depend on $`q,H`$. Write $`l=|J|`$ and set
$`\Delta=\alpha'\log_2(2^l-1)`$ if $`l>0`$, and zero otherwise.
Starting at $`C=1-\Delta`$, for each $`i\in J`$ in nondecreasing order
of $`d_i`$ apply
```math
C\longleftarrow(d_i-\alpha')\log_2
            \frac{1+2^{C/(d_i-\alpha')}}2.
```
Finally put $`C_J=C+\Delta-l\alpha'`$. Then
```math
\mathbb E_n\left[\sum_{i\in I}d_i h_i+\Pr(I\subseteq S)\right]
 \le \mathbb E_{n,W,X}\left[\sum_{i\in J}d_i+C_J1_{Q=H}\right]
      +1_{k=6}\,\tfrac34 D w^2.\qquad\text{(8)}
```

For $`k=5`$ use directly (12) of the five-occurrence proof. For $`k=6`$,
fix $`W,x`$ and a sorted order. We first claim
```math
\mathbb E_n\alpha(q)\le\alpha(p)+\tfrac34 D w^2.\qquad\text{(9)}
```
If $`J\ne\varnothing`$ choose a minimizing coordinate $`j`$ for $`\alpha(p)`$.
If the $`1/4`$ branch attains the maximum there, use that branch at $`q`$
for the upper bound on the minimum, and take expectations. Otherwise
write $`T=\sum_{i\in H}q_i`$ and $`g(z)=D/(1-z)-1`$. Then
$`\alpha(q)\le q_j+.058-Tg(q_j)`$. We have
$`\mathrm{Cov}(T,q_j)\ge-\mathrm{Var}(q_j)`$ by the constant sum
and pairwise nonpositive covariances. Since $`T\ge0`$, the tangent bound
for convex $`g`$ gives
```math
\mathbb E_n[Tg(q_j)]\ge \mathbb E_n[T]g(p_j)
 -\frac{D w^2}{4(1-p_j)^2},
```
using $`\mathrm{Var}(q_j)\le w^2/4`$. This proves (9) as $`p_j<.41`$.
The case of empty $`J`$ is immediate.

The left side of (6) averaged with weights $`d_i=q_i+.058`$ equals the
left side with weights $`p_i+.058`$. Apply (6) at $`p`$, then convexity of
$`\mathcal B_J`$, (9) and $`H(U_e)\le1`$. We get
```math
\mathbb E_n\sum_{i\in J}d_i\widetilde h_i
   \le \mathbb E_n\left[\mathcal B_J(d)-\alpha' H(U_e)\right]
   +\tfrac34 D w^2.
```
When $`Q\ne H`$, the bracket is at most $`\sum_{i\in J}d_i`$ and $`U_e=0`$.
When $`Q=H`$ let $`P_1=\Pr(U_e=1\mid W,X=x)`$. The event is that all $`l`$
bits are one. For $`l>0`$,
```math
\alpha'(H(Y_J)-H(U_e))\le(1-P_1)\Delta
```
by conditioning on $`U_e`$. Thus the bracket plus $`P_1`$ is bounded by
$`\mathcal B_J(d-\alpha')+\Delta+P_1(1-\Delta)`$. The binary entropy
maximization in (12) of the five-occurrence proof gives at most
$`\sum_{i\in J}d_i+C_J`$ via the recurrence, also for a negative
starting bonus. If $`l=0`$ this bound is immediate. Averaging gives (8).

## 6. Local certificate and conclusion

For each $`n,H`$ take tangents $`t_{Q,i}\in(0,2^{14}]`$ for $`i\in Q\subseteq H`$
and write
```math
R_Q=\sum_{i\in Q}a_i(\log_2 t_{Q,i}+b)
     -b\sum_{i\in H\setminus Q}a_i t_{Q\cup\{i\},i}.
```
As in (11) of the five-occurrence proof, $`\sum_{i\in I}a_i F_i\ge
\mathbb E_{W,X}R_Q`$ for each $`n`$. The finite check below supplies tangents
and $`\alpha'`$ as in §5 with
```math
R_Q+\frac{1+\sum_{i\in I}c_i}{2}
 -\sum_{i\in J}d_i-\sum_{i\in Q}c_i-C_J1_{Q=H}
 \ge .00002 + P(n) + 1_{k=6}(.0004+\tfrac34 D w^2).\qquad\text{(10)}
```
Combine (8) and (10) and average to get
```math
\mathbb E_n\sum_{i\in I}(a_i F_i-d_i h_i)
 \ge \mathbb E_n\left[P(n)+\Pr(I\subseteq S)-.5+
 \sum_{i\in I}c_i(m_i-.5)\right]+.00002+.0004\,1_{k=6}.
```
This contradicts (7) since $`I\subseteq e`$, (1) holds, $`m_i>(1-\theta)/2`$
and $`c_i\le2`$ on the grid.

## 7. Integer verification

The checker [verify-ratio6.cpp](../code/verify-ratio6.cpp) verifies (10) for all sorted grid patterns,
using $`317`$ patterns and $`60993`$ pairs of masks for $`k=5`$, and $`31234`$
patterns and $`22769586`$ pairs for $`k=6`$. Each pair is $`Q\subseteq H\subseteq
I`$ in a particular pattern. Any pattern may be sorted by relabeling.

The checker uses units of $`1/N`$ with $`N=9\cdot10^9`$. The $`q_i,d_i`$ are
exact in these units. Compute enclosing bounds $`a_i^\pm,c_i^\pm`$ by
rounding down and up, use $`\alpha'`$ obtained by rounding $`\alpha(q)`$
down, and round the penalties upward. Here $`\lfloor\cdot\rfloor_N`$ and $`\lceil\cdot\rceil_N`$ denote rounding
to the lower and upper grid points, respectively. In each case $`w_i`$ is a positive
weight in these units, chosen as $`c_i^-`$ for $`k=5`$ and as $`c_i^-`$ minus
$`2.46a_i^+`$ rounded down for $`k=6`$ (round the subtracted quantity).
The particular choice matters only for the performance of the test.

Process $`Q\subseteq H`$ with proper subsets earlier. Let $`M_Q`$ be a lower
bound on the left side of (10) less its right side, before subtracting
outgoing tangents and the final $`C_J`$ term. The incoming terms are
bounded below as
$`a_i(\underline{\log}_2t_{Q,i}+b_-)-c_i^+`$ with the endpoint for
$`a_i`$ chosen according to the sign. Require $`M_Q>0`$. At a proper
subset set
```math
t_{Q\cup\{i\},i}=\left\lfloor\frac{M_Qw_i}{
 \lceil b_+a_i^+\rceil_N\sum_{j\in H\setminus Q}w_j}\right\rfloor_N
 \qquad(i\in H\setminus Q),
```
with both roundings to the grid of step $`1/N`$. The checker tests the
required range. The total outgoing cost is at most $`M_Q`$. At $`Q=H`$ the
checker requires $`M_H`$ at least the computed upper bound on $`C_J`$.

For $`1\le u\le2`$, put $`z=(u-1)/(u+1)`$. Use
$`\ln u=2\sum_{j\ge0}z^{2j+1}/(2j+1)`$ through $`z^{19}`$, with remaining
tail between zero and $`z^{21}`$. This verifies $`\ln2\ge .6931471`$
and $`1.4426950=b_-\le b\le b_+=1.4426951`$. Scale logarithm arguments
by powers of two first, rounding down for lower bounds and requiring
exact rescaling for upper bounds. Each bonus update at $`C`$ with
coefficient $`a>0`$ is increasing in $`C`$ and equals
```math
\max(C,0)-a+a\log_2(1+2^{-|C|/a}).
```
Writing $`|C|/a=n+t`$ with $`n`$ integral and $`0\le t<1`$, bound the
exponential from above by $`2^{-n}`$ divided by the degree-ten Taylor sum
of $`\exp(.6931471t)`$ rounded down. For $`n\ge34`$, simply use $`1/N`$.
Use the lower bound on $`\Delta`$ at the start, the upper bound at the
end. All interval calculations use directed rounding.

The checker uses signed 64-bit storage and signed 128-bit intermediates.
Scaled $`q_i,d_i,a_i^\pm,c_i^\pm,w_i`$ are at most $`2N`$, subset sums
at most $`12N`$, and margins and tangents at most $`1000N`$, with these
bounds enforced or immediate. The largest triple product in a tangent
numerator is at most $`2000N^3<2^{127}`$, and denominators are smaller.
The logarithm and exponential series use arguments in $`[0,2]`$ after
rescaling, with $`n\le33`$ in the only left shift. Scaled logarithms
in this computation have magnitude at most $`35N`$ before adding $`b`$.
The six incoming contributions and remaining simple sums fit in 64 bits.


---

[References](../references.md) · [Reproducible certificates](../code/README.md)
