# At most five occurrences and small local intersections

[Back to the collection overview](../README.md)


This is a special case of Frankl's union-closed sets conjecture. The proof uses a
[finite rational calculation](../code/README.md#five-occurrence-bound).

**Theorem.** Let $`A_1,\ldots,A_n`$ be a nonempty finite list of nonempty finite
generators. Suppose every point lies in at most five generators. For each $`i`$
suppose there is a probability distribution $`a_{ip}`$ on $`A_i`$ satisfying
```math
\sum_{p\in A_i\cap A_j}a_{ip}\le10^{-18}\qquad(j\ne i).
```
Then under every increasing probability law on the distinct unions of the
generators, including the empty union, some point has probability at least one
half.

For example the hypothesis holds if each intersection has size at most $`10^{-18}`$
times the smaller generator size. No global comparison of sizes or symmetry of
the distributions is needed.

**Setup.** As in the
[three-occurrence proof](three-generators.md#counting-on-the-generator-set), use vertices $`[n]`$ and
edges $`E_p=\{i:p\in A_i\}`$. An admissible set is a union of edges, allowing the
empty set. The correspondence between complements of generator unions and
admissible sets takes absence of $`p`$ to containment of $`E_p`$ in a random
admissible $`S`$, with antitone law. Suppose for contradiction that
```math
\Pr(E_p\subseteq S)>1/2\qquad\text{for every p}.\qquad\text{(1)}
```
Split the antitone law into a probability mixture of uniform laws on nonempty
downsets of admissible sets, by its upper level sets. Include the chosen downset
$`\mathcal D`$ in the record $`W`$ defined below. The probabilities in (1) remain
unconditional. Entropy and logarithms use bits, except that $`\ln`$ denotes the
natural logarithm. Write $`b=1/\ln 2`$.

## 1. Separating vertices by sampling


For each $`i`$ choose a list of $`M=2\cdot10^{17}`$ reference points in
$`A_i`$ with pairwise disjoint sets $`J_{ip}=E_p\setminus\{i\}`$. A point
may be repeated only if its set is empty. Indeed each choice forbids
the points containing any of at most four other vertices in their
edges, of total probability at most $`4\cdot10^{-18}`$ under the given
distribution. Hence $`M`$ successive choices are possible.
Let $`Z_i=1_{i\in S}`$, and write $`D_i`$ for the fraction of the list
with $`J_{ip}\subseteq S`$. By (1),
$`\mathbb E Z_iD_i>1/2`$.

Independently of $`(\mathcal D,S)`$, sample a set $`B`$ of vertices by
independent inclusion at rate $`\theta=10^{-4}`$. Call a reference point
eligible if $`J_{ip}\subseteq B`$ and an independent coin of success
probability $`\theta^{4-|J_{ip}|}`$ succeeds. Use fresh coins for every
list entry. Test the first eligible point in an independent uniform
permutation of each list. Denote by $`W`$ the record of
$`\mathcal D,B,S\cap B`$, all coins and all permutations.
Define a $`W`$-measurable partition $`A\sqcup L=[n]`$ by putting in $`L`$
the vertices of $`B`$ and each $`i`$ for which a point $`p`$ was tested
and $`J_{ip}\nsubseteq S`$. Call $`A`$ the high vertices and $`L`$ the
low vertices.

For fixed $`i`$ the eligibility indicators are independent with common
mean $`\theta^4`$, and they are independent of $`1_{i\in B}`$. Thus,
conditional on $`S`$, the probability of a test with $`J_{ip}\nsubseteq S`$
is
```math
v_i(S)=(1-(1-\theta^4)^M)(1-D_i)\le1-D_i.
```
Set
```math
X=S\cap A,\qquad Y=S\cap L,\qquad
 m_i=\Pr(i\in X),\qquad \ell_i=\Pr(i\in L\setminus B).
```
We have
```math
m_i>.49995,\qquad 2m_i-\Pr(i\in A)>\ell_i .\qquad\text{(2)}
```
Indeed $`m_i=(1-\theta)\mathbb E Z_i(1-v_i)\ge
(1-\theta)\mathbb E Z_iD_i`$. Also
$`(2Z_i-1)(1-v_i)\ge 2Z_iD_i-1+v_i`$ for either value of $`Z_i`$.
Multiply by $`1-\theta`$ and average to obtain (2).

For $`i\in X`$, call deletion of $`i`$ good if every other present member
of $`A\cup B`$ lies in some edge contained in $`S\setminus\{i\}`$.
Write $`u_i`$ for the probability that $`i\in X`$ and its deletion is not
good. Then
```math
\sum_i u_i \le .00041\sum_i\ell_i.\qquad\text{(3)}
```
Indeed if a present vertex $`j`$ prevents deletion of another vertex $`i`$,
all its active edges (edges contained in $`S`$) contain $`i`$. Hence
$`D_j\le 1/M`$, and $`j`$ can prevent at most four deletions, by any one
of its active edges. Given $`S`$ with $`D_j\le 1/M`$, the probability that
$`j\in A\cup B`$ is at most
$`\theta+1/M+e^{-M\theta^4}<.000101`$ since $`M\theta^4=20`$
and $`e>2`$. Summing over such $`j`$ proves (3), since
$`4\cdot.000101/(1-.000101)<.00041`$.

## 2. Entropy costs for deletion

Fix $`W`$. Conditional on $`X=x`$, the set $`Y`$ is uniform in its finite fiber
$`\Omega_x`$. For $`i\in x`$ let $`\pi_i(Y)`$ be the part in $`L`$ of the union of all
edges contained in $`S\setminus\{i\}`$. Define
```math
f_i(W,x)=H(Y\mid\pi_i(Y),W,X=x),\qquad
 g_i(W,x)=\Pr(\text{deletion of i is good}\mid W,X=x).
```
Set $`f_i(W,x)=0`$ if $`i\notin x`$, and let
```math
f_i=\mathbb E f_i(W,X),\qquad F_i=f_i+16u_i.
```
For $`i\in x`$ and any $`t>0`$, we have
```math
f_i(W,x)\ge g_i(W,x)(\log_2 t+b)
       -bt\frac{|\Omega_{x\setminus\{i\}}|}{|\Omega_x|}.\qquad\text{(4)}
```
Indeed, on good deletion the output lies in $`\Omega_{x\setminus\{i\}}`$. The union
is admissible and below $`S`$, and all other bits in $`A\cup B`$ are unchanged. Given
this event the input is uniform on $`g_i(W,x)|\Omega_x|`$ states, while the output
takes at most $`|\Omega_{x\setminus\{i\}}|`$ values. Conditioning on the event and
its complement can only reduce conditional entropy on average. Thus $`f_i(W,x)`$ is
at least
```math
g_i(W,x)\log_2\frac{g_i(W,x)|\Omega_x|}{|\Omega_{x\setminus\{i\}}|}.
```
The tangent of $`z\log_2 z`$ at $`t`$ gives (4), which is immediate also when $`g_i(W,x)=0`$.

For $`0<t\le 2^{14}`$ the factor $`\log_2 t+b`$ is at most 16. Thus on averaging (4)
over $`W`$ and $`x`$ with $`i\in x`$, we may replace $`g`$ by one if we use $`F_i`$ on the
left. Taking $`t=1`$ gives
```math
F_i\ge b(2m_i-\Pr(i\in A))>1.4\ell_i.\qquad\text{(5)}
```
Here the ratio term after multiplying by the mass of $`x`$ gives the mass of
$`x\setminus\{i\}`$, and including ratios' target fibers not reached from a
nonempty input fiber only weakens the bound.

## 3. Assigning entropy to low vertices

Fix $`W`$ and $`x`$. Encode $`Y`$ by the indicators $`U_e=1_{e\subseteq S}`$ over all
distinct edges $`e`$ meeting $`L`$. They determine $`Y`$ by admissibility. In any fixed
order, let
```math
v_e=H(U_e\mid(U_d)_{d\lt e},W,X=x).
```
The projection $`\pi_i(Y)`$ determines every indicator for an edge avoiding $`i`$.
Thus the chain rule gives
```math
f_i(W,x)\le \sum_{e\ni i} v_e\quad(i\in x),\qquad
 \sum_i f_i(W,x)\le 4H(Y\mid W,X=x),\qquad\text{(6)}
```
since each edge under consideration meets $`L`$.

We may split the nonnegative amount $`v_e`$ among vertices $`c\in e\cap L`$ so that
their totals $`h_c(W,x)`$, extended by zeros outside $`L`$, satisfy
```math
\sum_{c\in J}h_c(W,x)\le H(Y\cap J\mid W,X=x)
       \quad\text{for every }J\subseteq L.\qquad\text{(7)}
```
Here is a separation proof. The possible totals of arbitrary nonnegative splits
form a compact convex set. So do the nonnegative vectors satisfying (7). If these
sets were disjoint, some linear functional would have minimum on the first set
strictly above its maximum on the second. Its coefficients $`z_c`$ may be taken
nonnegative, by replacing negative coefficients by zero, since the second set is
downward closed. The minimum on the first set is
$`\sum_e v_e\min_{c\in e\cap L}z_c`$. Order $`L`$ by decreasing $`z_c`$ and form the
vector of conditional bit entropies given earlier bits of $`Y`$, with $`W`$ and $`x`$
fixed. It satisfies (7) by the chain rule. For each prefix $`J`$ of this order we
have
```math
\sum_{e:\ e\cap L\subseteq J}v_e
 \le H((U_e)_{e:\ e\cap L\subseteq J}\mid W,X=x)
 \le H(Y\cap J\mid W,X=x).
```
The latter is the sum of entries of this vector over the prefix. Combining prefix
inequalities with coefficients the nonnegative successive differences of $`z_c`$,
ending at zero, contradicts strict separation.

Set $`h_i=\mathbb E h_i(W,X)`$. We have $`0\le h_i\le\ell_i`$, because pinned bits
have zero entropy. Summing (6) yields $`\sum_i f_i\le4\sum_i h_i`$. From (3) and
(5) we get
```math
4\sum_i h_i>(1.4-.00656)\sum_i\ell_i.\qquad\text{(8)}
```
Define
```math
r_i=\frac{h_i}{F_i+h_i}.
```
By (5), $`0\le r_i<.42`$. We claim
```math
\sum_{i\in e}r_i<.975\qquad\text{for each edge e}.\qquad\text{(9)}
```

To see why this suffices, multiply the first bound of (6) by $`r_i`$ and sum over
$`i\in x`$. Each portion of $`v_e`$ assigned to $`c`$ is multiplied by
$`\sum_{i\in e\cap x}r_i\le .975-r_c`$, since $`c`$ lies in $`L`$. Averaging yields
```math
\sum_i r_i f_i\le \sum_i(.975-r_i)h_i.
```
But $`r_i F_i=(1-r_i)h_i`$. Thus
$`.025\sum_i h_i\le 16\sum_i u_i\le.00656\sum_i\ell_i`$, contradicting (8).

## 4. Proof of the local bound

Suppose an edge $`e`$ violates (9). Pad by zero coordinates to length five if
necessary. Choose $`0\le x_i\le r_i`$ on these five coordinates with
$`\sum_i x_i=.975`$. Define
```math
w=.975/30,\qquad K=7/5.
```
Round each $`x_i`$ randomly to one of its two adjacent multiples $`s_i=n_iw`$ of $`w`$,
preserving its expectation and ensuring $`\sum_i n_i=30`$ always. Indeed the
fractional parts of $`x_i/w`$ have integer sum, so form a convex combination of
zero-one vectors with that sum. One sees this by moving any two fractional
entries in opposite directions until one becomes integral, in both directions,
and iterating the resulting convex decompositions. We take this rounding
independently of all earlier variables. Since $`r_i<.42`$, the integers are between
0 and 13.

For each outcome, retain the indices $`I`$ with $`n_i>0`$, all of them in $`e`$. Put
```math
d_i=K s_i,\qquad a_i=d_i s_i/(1-s_i),\qquad c_i=d_i(.9+3s_i)
 \quad(i\in I).
```
Define a rounding penalty, including zero coordinates,
```math
P(n)=\sum_{i=1}^5\frac{K\cdot.501\cdot w}
 {\max(1,4n_i)(1-n_iw)(1-(n_i+1)w)}.
```
Averaging over the rounding gives
```math
\mathbb E_n\sum_{i\in I}(a_i F_i-d_i h_i)\le\mathbb E_n P(n).\qquad\text{(10)}
```
To see this, omit coordinates with $`x_i=0`$. Since $`x_i\le r_i`$, the contribution
of coordinate $`i`$, taken as zero if $`s_i=0`$, is at most
```math
K h_i\frac{s_i(s_i-x_i)}{x_i(1-s_i)}.
```
Write $`x_i=(m+t)w`$ with $`m`$ integral and $`0\le t<1`$. The expectation of this bound is
```math
\frac{K h_i w}{(1-mw)(1-(m+1)w)}
 \frac{t(1-t)}{m+t}.
```
Here $`h_i\le\ell_i\le1-m_i<.501`$ by (2). For $`m=0`$ the last factor $`1-t`$ is paid
by the zero outcome of the penalty. For $`m\ge1`$ use $`t(1-t)\le1/4`$ and
$`1/(m+t)\le(1-t)/m+t/(m+1)`$. The two other factors in the denominator only
decrease when $`m`$ is increased to $`m+1`$, proving (10).

Fix any rounding outcome and $`W`$, and write $`H=I\cap A`$, $`J=I\setminus H`$,
$`Q=X\cap I`$. For each possible $`H`$, choose numbers $`t_{Q,i}\in(0,2^{14}]`$ indexed
by $`Q\subseteq H,\ i\in Q`$, as specified below. Define
```math
R_Q=\sum_{i\in Q}a_i(\log_2 t_{Q,i}+b)
          -b\sum_{i\in H\setminus Q}a_i t_{Q\cup\{i\},i}.
```
Using (4) with $`t=t_{Q,i}`$ gives
```math
\sum_{i\in I}a_i F_i\ge \mathbb E R_Q.\qquad\text{(11)}
```
Indeed after averaging over $`x`$ containing $`i`$, the ratio term contributes the
mass of $`x\setminus\{i\}`$ times the same multiplier. Include any extra such
target states to obtain the displayed lower bound.

Start $`C_J=1`$ and, for $`i`$ in $`J`$ in nondecreasing order of $`d_i`$, replace
```math
C_J\longleftarrow d_i\log_2\frac{1+2^{C_J/d_i}}2 .
```
Then
```math
\sum_{i\in I} d_i h_i+\Pr(I\subseteq S)
 \le \mathbb E\left[\sum_{i\in J}d_i+C_J1_{Q=H}\right].\qquad\text{(12)}
```
Indeed condition on $`W`$ and $`x`$. Order $`J`$ by decreasing $`d_i`$, using the reverse
order of the replacements. Combining (7) on the prefixes bounds the weighted
entropy sum by the corresponding weighted sum of conditional binary entropies
given earlier bits in $`J`$. When $`Q\ne H`$, this is at most $`\sum_{i\in J}d_i`$.
When $`Q=H`$, add a unit bonus if every bit in $`J`$ equals one. Eliminate the bits
in reverse order. At each step a remaining bonus $`C`$ for an all-ones prefix gives
at most $`d_i\log_2(1+2^{C/d_i})`$ for the last bit's entropy contribution plus
bonus, by $`\max_{0\le p\le1}(d_i h(p)+Cp)=d_i\log_2(1+2^{C/d_i})`$ for binary
entropy $`h`$. If the earlier prefix is not all ones, the bit gives at most $`d_i`$.
This is exactly the stated recurrence after subtracting the baseline $`d_i`$.

The elementary finite check in the next section supplies tangents such that
```math
R_Q+\frac{1+\sum_{i\in I}c_i}{2}
 -\sum_{i\in J}d_i-\sum_{i\in Q}c_i-C_J1_{Q=H}\ge 1/1000+P(n) .\qquad\text{(13)}
```
Combining (11)–(13),
```math
\sum_{i\in I}(a_i F_i-d_i h_i)
 \ge \Pr(I\subseteq S)-.5 +\sum_{i\in I}c_i(m_i-.5)+1/1000+P(n)>P(n).
```
For the strict inequality use (1) and $`I\subseteq e`$, (2), and $`\sum_i c_i<3`$
since $`\sum_i s_i=.975`$ and $`s_i\le13w`$. Averaging contradicts (10), proving (9)
and the theorem.

## 5. Finite scalar check

The accompanying `verify-ratio5.py` uses only rational arithmetic. It checks all
317 sorted integer patterns, and every pair $`Q\subseteq H\subseteq I`$, totaling
60993 cases. Write $`b_-=1.442`$, $`b_+=1.443`$, enclosing $`b`$. For fixed $`H`$ process
subsets $`Q`$ with every proper subset processed earlier. Put
```math
M_Q=\frac{1+\sum_{i\in I}c_i}{2}-\sum_{i\in J}d_i-\frac1{1000}-P(n)
    +\sum_{i\in Q}[a_i(\underline{\log}_2 t_{Q,i}+b_-)-c_i].
```
Here $`\underline{\log}_2`$ is a lower bound. The checker requires $`M_Q>0`$. When $`Q\ne H`$ set
```math
t_{Q\cup\{i\},i}=\frac{M_Q c_i}{b_+a_i\sum_{j\in H\setminus Q}c_j}
 \quad(i\in H\setminus Q).
```
The script checks their required range. These choices give (13) because the
outgoing terms cost at most $`M_Q`$. At $`Q=H`$ it checks $`M_H`$ is at least an upper
bound on $`C_J`$.

For clarity, use $`\ln u=2\sum_{j\ge0} z^{2j+1}/(2j+1)`$ with $`z=(u-1)/(u+1)`$ for
$`u\ge1`$. The tail after index $`m`$ is at most $`2z^{2m+3}/((2m+3)(1-z^2))`$. This
gives the bounds on $`b`$ and $`\ln2\ge.693`$. To lower bound a logarithm, scale by a
power of two to $`[1,2)`$, truncate through $`z^5`$, multiply by $`b_-`$ and round
down. For an upper bound on a bonus update at $`C,d`$ write it as
$`C-d+d\log_2(1+2^{-C/d})`$, increasing in $`C`$. With $`n=\lfloor C/d\rfloor`$,
$`t=.693(C/d-n)`$, bound $`2^{-C/d}`$ above by $`2^{-n}/\sum_{j=0}^4 t^j/j!`$. Use the
logarithm series through $`z^3`$ with the tail bound and $`b_+`$, then round the
update upward. Both roundings use multiples of $`10^{-5}`$.


---

[References](../references.md) · [Reproducible certificates](../code/README.md)
