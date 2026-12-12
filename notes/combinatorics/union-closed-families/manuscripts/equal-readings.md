# Variational bounds from equal readings of several copies

[Back to the collection overview](../README.md)


Let $`c`$ denote the [infimum of abundances](nonattainment.md). We
compare it to the marginals of entropy maximizers, allowing penalties
for the entropies of several projections. The result applies also to
mixtures of maximizers. All logarithms are natural.

Let $`\mathcal F`$ be a [family in the model](../README.md#the-conjecture).
Fix finitely many maps $`f_j`$ from $`\mathcal F`$ to families of sets,
each preserving unions. Call $`f_j(X)`$ a reading of a row $`X`$.
Choose an integer $`d_j\ge2`$ for each reading and put
$`\theta_j=1-1/d_j`$. Let $`V`$ be any weakly increasing real function
on $`\mathcal F`$. For a probability law $`\nu`$ on $`\mathcal F`$ put
```math
S(\nu)=H(X)-\sum_j\theta_j H(f_j(X)),\qquad
 \Phi(\nu)=S(\nu)+\mathbb E_\nu V,\qquad X\sim\nu.
```
Write $`M=\max\Phi`$. We use a finite mixture of laws $`\mu_a`$ with
weights $`\alpha_a`$. Denote its row law by $`\mu=\sum_a\alpha_a\mu_a`$
and put $`\overline S=\sum_a\alpha_a S(\mu_a)`$.

**Theorem.** Suppose each $`\mu_a`$ maximizes $`\Phi`$ and $`\overline S>0`$.
Then
```math
\max_i\Pr_\mu(i\in X)\ge c.                                      \tag{1}
```
If $`c<1/2`$ and the maximizer is unique, the inequality is strict,
by the [last proposition](#what-equality-at-the-infimum-requires).
A unique maximizer other than the point mass at the top row
automatically has $`S>0`$, by comparing with that point mass.

If some maximizer has $`S>0`$, one probability vector $`w`$ on the ground
set satisfies $`\mathbb E_\nu(w\cdot X)\ge c`$ for **every** maximizer
$`\nu`$. Indeed all maximizers have $`S\ge0`$ by comparison with the top.
Mixtures with $`\overline S=0`$ satisfy (1) too, by adding a vanishing
proportion of a maximizer with $`S>0`$. Apply finite-dimensional minimax
to the compact convex hull of the marginal vectors. These results
leave Frankl's union-closed sets conjecture open.

## Quantitative version

Suppose $`0\le r<1`$ and $`0\le b\le1`$ are such that on **every**
finite nonempty union-closed family of size $`m`$, every law with all
inclusion probabilities at most $`r`$ has entropy at most $`b\log m`$.
For example one may take

* $`b=1-B_c(r)`$ for $`r<c`$, by the [entropy loss estimate](entropy-below-infimum.md),
* $`b=h(r)/\log2`$ for $`r\le1/10`$, by the [sharp sparse estimate](sparse-tenth.md),
  where $`h`$ is binary entropy.

Now allow **arbitrary** component laws $`\mu_a`$. Let $`Y=g(X)`$ be any
function determining the bits $`1_{i\in X}`$ with $`\Pr_\mu(i\in X)>r`$.
For each law $`\nu`$ in the mixture use $`X\sim\nu`$ and let $`\Gamma_j`$
be $`d_j`$ conditionally independent copies of $`Y`$ given a common
reading $`f_j(X)`$. Put
```math
D_g(\nu)=H(Y)-\sum_j\left[H(Y)-\frac{H(\Gamma_j)}{d_j}\right],
 \qquad \overline D_g=\sum_a\alpha_a D_g(\mu_a).
```
Each bracket is nonnegative and equals $`\theta_j H(f_j(X))`$ if
$`Y`$ determines that reading. Then
```math
\overline D_g\ \ge\ \overline S-b(M-\mathbb E_\mu V).           \tag{2}
```
For maximizers the right side is $`(1-b)\overline S`$. Thus a
constant $`Y`$ when all frequencies are at most $`r<c`$ gives (1).
For one maximizer this is the inequality
$`D_g(\mu)\ge(1-b)S(\mu)`$.

One application is to relative entropy. Suppose a strictly positive
law $`\mu`$ on $`\mathcal F`$ has all marginals below $`c`$ and $`S(\mu)>0`$.
Write $`\mu_j`$ for its law of $`f_j(X)`$, and similarly for other laws.
If
```math
V(x)=\log\mu(x)-\sum_j\theta_j\log\mu_j(f_j(x))
```
is increasing, there is a law $`\rho`$ on $`\mathcal F`$ satisfying
```math
\sum_j\theta_j D(\rho_j\Vert\mu_j)>D(\rho\Vert\mu).
```
Indeed the difference is $`\Phi(\rho)-\Phi(\mu)`$, and by (1)
$`\mu`$ cannot maximize $`\Phi`$.

## Planting assignments and grouping copies

The main device is to choose several assignments of rows first and
then form random groups on which all their readings agree. The
assignments will be supported by a single union-closed family.
Averaging the assignments will control the marginal probabilities.
Cyclically rotating the laws lets the assignments have the same
overall row counts in the limit even when their component laws differ.

For fixed $`k`$ take a list of $`k`$ component laws
$`\nu_1,\ldots,\nu_k`$ with repetitions, whose proportions converge to
the prescribed weights as $`k\to\infty`$. Use only components of
positive weight. Write $`\mu^{[k]}=k^{-1}\sum_\ell\nu_\ell`$, and
write $`\overline S_k,\overline D_{g,k}`$ for the corresponding list
averages. Use $`k`$ blocks, each consisting of $`N`$ disjoint copies
of the ground set, with all blocks disjoint. The total number of
copies is $`n=kN`$. In block $`s`$ the prescribed limiting law $`P_s`$
of the tuple of rows in one copy is the product of a cyclic shift
of the list by $`s`$ positions. In the case of a single component
one may use just one block, with $`P_1=\mu^{\otimes k}`$ and $`n=N`$.
All limits first take $`N\to\infty`$ at fixed $`k`$.

Take $`N`$ divisible by a common multiple of the $`d_j`$. In each block
approximate $`P_s`$ by an empirical law supported on its support and
with counts divisible by that common multiple. This is possible by
rounding. Independently in each block choose a uniform list of $`N`$
tuples with exactly these counts. Denote the whole array by
$`\mathbf P`$, its $`k`$ columns of assignments by
$`\mathbf X^1,\ldots,\mathbf X^k`$, and the corresponding array of
$`g`$ values by $`\mathbf Y`$. Each assignment has empirical row law
$`\mu^{[k]}+o(1)`$ by the rotations.

For each block and $`j`$, choose an ordering of its $`N`$ copies
uniformly among those where the **tuple** of $`f_j`$ readings is
constant in each successive group of $`d_j`$ copies. Divisibility
guarantees such orderings. Conditional on $`\mathbf P`$, make all
these choices independently. Denote the orderings collectively by
$`G`$.

Call an assignment admissible if its readings agree in all the
specified groups. The set of admissible assignments is union-closed,
since all the $`f_j`$ preserve unions. Require also that the empirical
average of $`V`$ be at least the smallest average in the planted
assignments. Likewise for every increasing subset of $`\mathcal F`$
require the fraction of rows in it to be at least the smallest such
fraction among the planted assignments. All thresholds are
deterministic from the prescribed counts. These further conditions
preserve closure and retain all $`k`$ assignments. Denote the resulting
family by $`\mathcal A_G`$.

## Counting the family

Consider another assignment within a block, jointly with the fixed
planted array there. Let $`P`$ denote the tuple of planted rows and
$`W`$ the new row at a uniform position in this block, with their
empirical joint law. Write $`R_j=f_j(P)`$ for the tuple of readings.
Conditional on the planted array, the expected number of admissible
assignments of this joint type in the block is at most
```math
\exp\left\{N\left[H(W\mid P)-\sum_j\theta_j H(f_j(W)\mid R_j)\right]
            +O(\log N)\right\}.                                 \tag{3}
```
There are $`\exp(NH(W\mid P)+O(\log N))`$ assignments before imposing
agreement. Within the copies with one fixed $`R_j`$ value, the induced
ordering is uniform, in whole groups. If there are $`m`$ such copies
and $`f_j(W)`$ there has empirical law $`\xi`$, the probability of
agreement is
```math
\binom{m/d_j}{(m/d_j)\xi}\bigg/\binom m{m\xi},
```
taken as zero for nonintegral counts. Indeed the order of the
groups' $`R_j`$ values can be chosen first, followed by independent
uniform orderings in the classes. Multiplication over classes and
$`j`$ proves (3) by the multinomial formula.

Conditioning also on $`P`$ in the negative terms bounds the bracket by
the average of $`S`$ of the laws of $`W`$ conditional on $`P`$, hence by
$`M-\mathbb E V(W)`$. The empirical threshold on $`V`$ and the polynomial
number of joint types therefore give
```math
\log\mathbb E|\mathcal A_G|\le n(M-\mathbb E_{\mu^{[k]}}V)+o(n).
                                                                  \tag{4}
```

## Entropy of the planted assignments

We prove
```math
\frac1k H(\mathbf P\mid\mathbf Y,G)
 \ \ge\ n(\overline S_k-\overline D_{g,k})-o(n).                 \tag{5}
```
Write $`U`$ for the number of choices of all orderings without
constraints. The type count and the same multinomial ratio as above,
now for the planted reading tuples in a full block, give
```math
\begin{aligned}
 H(\mathbf P\mid\mathbf Y)
 &=n\sum_{\ell=1}^k H_{\nu_\ell}(X\mid Y)+o(n),\\
 \log U-H(G\mid\mathbf P)
 &=n\sum_{\ell=1}^k\sum_j\theta_j H_{\nu_\ell}(f_j(X))+o(n).
 \end{aligned}                                                  \tag{6}
```
In the first line $`\mathbf Y`$ itself is uniform on the corresponding
lists of its prescribed counts in each block by permutation symmetry.
Both lines use independence in the limiting product law $`P_s`$.

We also have
```math
\log U-H(G\mid\mathbf Y)
 \ \ge\ n\sum_{\ell=1}^k\sum_j
       \left[H_{\nu_\ell}(Y)-\frac1{d_j}H_{\nu_\ell}(\Gamma_j)\right]
        -o(n).                                                  \tag{7}
```
Consider one ordering in block $`s`$ for reading $`j`$. At a uniformly
chosen group, the common reading tuple has its empirical law on
copies. Given its value, the ordered group samples $`d_j`$ copies
uniformly without replacement in that class. For each class of
positive limiting mass its size tends to infinity. Thus the tuple
of $`g`$ values across all $`d_j`$ positions and all $`k`$ assignments
converges in law to the product of the $`\Gamma_j`$ laws for the
$`k`$ component laws in this block. This uses independence in $`P_s`$
and conditioning on the componentwise reading tuple.

To specify the ordering given $`\mathbf Y`$, first give the ordered
list of these group tuples of $`g`$ values. By subadditivity and
concavity its entropy is at most $`N/d_j`$ times the entropy of one
uniform group, hence at most
$`(N/d_j)\sum_\ell H_{\nu_\ell}(\Gamma_j)+o(N)`$.
Now each ordered position has a prescribed vector of $`k`$ values
of $`g`$. If their counts are $`m_y`$, at most $`\prod_y m_y!`$
orderings are possible. Subtracting the log of this number from
$`\log(N!)`$ gives $`N\sum_\ell H_{\nu_\ell}(Y)+o(N)`$ by the type count.
Sum over the blocks and $`j`$, using conditional subadditivity, to
obtain (7). Combining (6) and (7) in
```math
H(\mathbf P\mid\mathbf Y,G)=H(\mathbf P\mid\mathbf Y)
                  +H(G\mid\mathbf P)-H(G\mid\mathbf Y)
```
proves (5).

Let $`\mathbf X`$ be a uniformly chosen one of the $`k`$ assignments
using an independent index, and $`\mathbf Y^*`$ the corresponding
column of $`\mathbf Y`$. Conditioning on the index, followed by
subadditivity, gives
```math
H(\mathbf X\mid\mathbf Y^*,G)
 \ge\frac1k H(\mathbf P\mid\mathbf Y,G).
                                                                  \tag{8}
```
In particular $`H(\mathbf X\mid G)\ge n\overline S_k-o(n)`$ by
using the same proof with constant $`g`$.

## Projecting to low frequencies

Put $`p_i=\Pr_\mu(i\in X)`$ and
$`p_{v,i}(G)=\Pr(i\in\mathbf X_v\mid G)`$ at a copy $`v`$.
By conditional Jensen,
```math
\mathbb E(p_{v,i}(G)-p_i)^2
 \le\mathbb E\left(\frac1k\sum_{\ell=1}^k
      1_{i\in\mathbf X^\ell_v}-p_i\right)^2
 \le \frac1k+(\Pr_{\mu^{[k]}}(i\in X)-p_i)^2+o(1).           \tag{9}
```
Indeed at each copy the planted tuple has its block's prescribed
law, tending to the product of the listed laws in some order.
For any $`\eta>0`$, delete every copy with some $`|p_{v,i}(G)-p_i|>\eta`$.
By (9) and finiteness of the ground the expected deleted fraction
tends to zero as $`N\to\infty`$ and then $`k\to\infty`$.

Also delete every point with $`p_i>r`$ in all copies. Write $`W_G`$
for the resulting projection of $`\mathbf X`$ and $`e(G)`$ for the
number of deleted copies. Given $`G`$, the assignment is determined
by $`W_G`$, $`\mathbf Y^*`$ and the rows at these $`e(G)`$ copies. All
target rows lie in the support of $`\mu`$. Thus (5) and (8) imply
```math
H(W_G\mid G)\ge n(\overline S_k-\overline D_{g,k})
                      -o(n)-\mathbb E e(G)\log|\mathcal F|.       \tag{10}
```
When $`r>0`$, mix the projected law at each $`G`$ with the empty row,
keeping the projected law with probability $`r/(r+\eta)`$. All
inclusion probabilities are now at most $`r`$. The projected family
with the empty row adjoined is union-closed, so the assumed
entropy bound, concavity, Jensen's inequality and (4) give
```math
\frac r{r+\eta}H(W_G\mid G)\le b\,\mathbb E\log(|\mathcal A_G|+1)
 \le bn(M-\mathbb E_{\mu^{[k]}}V)+o(n).                       \tag{11}
```
For $`r>0`$, divide by $`n`$ and take $`N\to\infty`$ for fixed $`k`$,
then $`k\to\infty`$, obtaining
```math
\frac r{r+\eta}(\overline S-\overline D_g)
 \le b(M-\mathbb E_\mu V).                                   \tag{12}
```
Now let $`\eta\downarrow0`$. When $`r=0`$, all retained bits vanish
on the support of the target rows, so (10) in the same limits gives
$`\overline S-\overline D_g\le0`$. The right side of (12) is always
nonnegative by comparison with the top row. This proves (2).

## Large upper sets for laws of nearly full entropy

We need the following extension of the [large upper set theorem](large-upper-sets.md)
to laws other than uniform. Suppose $`c<1/2`$. Let $`L=\log|\mathcal B|\to\infty`$
for a sequence of union-closed families. Suppose a law $`\sigma`$ on
$`\mathcal B`$ has $`H(\sigma)=L-o(L)`$ and all marginals at most $`c+o(1)`$.
For any probability vector $`w`$ supported on points with $`\sigma`$-marginals
$`c+o(1)`$, uniformly over its support, there is a constant $`\delta>0`$
depending only on $`c`$ such that
```math
-\log\Pr_{\mathrm{uniform\ on\ }\mathcal B}
       [w\cdot X\ge 1/2+\delta]=o(L).                          \tag{13}
```
The probability uses uniform counting even though the marginal
hypotheses use $`\sigma`$.

Suppose the left side $`K`$ is at least $`\alpha L`$ on a subsequence
with $`\alpha>0`$, using the constants $`\delta,\gamma,T,b_T`$ in the
[exact-pattern estimate](large-upper-sets.md#sampling-exact-patterns).
We may adjoin the empty row, extending $`\sigma`$ by zero. Sample an
ordered list $`J`$ of $`\lfloor K/(1+b_T)\rfloor`$ independent points
with law $`w`$. Write $`P_J`$ for the pattern law under $`\sigma`$ and
$`P_J^0`$ for the law under uniform counting. Define $`D_1=\mathbb E_J H(P_J)`$.
For $`2\le t\le T`$ let $`u`$ be the bitwise OR of $`t`$ independent patterns
from $`P_J`$. We have for some $`\epsilon>0`$
```math
\begin{aligned}
 \mathbb E[-\log P_J^0(u)] &\ge D_1+\epsilon L &&(2\le t\lt T),\\
 \mathbb E[-\log P_J^0\{z:|z|\ge |u|\}]&\ge D_1+\epsilon L &&(t=T).
 \end{aligned}                                                \tag{14}
```
Indeed the proof of (6) in that estimate works with these two laws.
The exponential moment for the log-sum and Markov bounds is taken
under $`P_J^0`$, using $`K`$. The chain-rule entropy difference and
expected output weight use only $`P_J`$ and the near-$`c`$ marginals.
The gain there is $`\gamma`$ times the list length, which suffices here.

For each fixed $`J`$, sample a pattern from $`P_J`$. Its fibre
$`F\subseteq\mathcal B`$ is union-closed. Write $`\tau`$ for the
conditional law of the row given this pattern and
$`d=\log|F|-H(\tau)`$. By the relative entropy chain rule
$`\mathbb E d\le L-H(\sigma)=o(L)`$. We can sample a nonempty
union-closed subfamily $`C`$ of $`F`$ with
```math
\mathbb E p_i(C)\le\mathbb E_\tau X_i+\eta,\qquad
 \mathbb E\log |C|\ge\log|F|-(1+1/\eta)d                    \tag{15}
```
for any $`\eta>0`$, with expectations here only over this additional
sampling.

In detail, use the [negative cylinders](entropy-below-infimum.md#negative-cylinders)
on $`F`$. Minimize $`\log Z+\lambda\cdot(\mathbb E_\tau X+\eta\mathbf1)`$
over $`\lambda\ge0`$, where $`Z`$ is the uniform mean on $`F`$ of
$`\exp(-\lambda\cdot X)`$. Relative entropy against the tilted law gives
a lower bound $`\eta\sum_i\lambda_i-d`$ on the objective. A minimizer
therefore exists with $`\sum_i\lambda_i\le d/\eta`$. The first-order
conditions give the required marginal upper bounds for the tilted
law. This law is the row marginal of an independent uniform row and
a set of independent marks of probabilities $`1-\exp(-\lambda_i)`$,
conditioned on disjointness. Given the marks, the row is uniform on
the family $`C`$ avoiding them. Its mean log size deficit from $`F`$
is at most $`-\log Z\le(1+1/\eta)d`$, by the relative entropy chain
rule for this conditioning event of probability $`Z`$. This gives (15).

Choose $`\eta\downarrow0`$ slowly enough that
$`(1+1/\eta)(L-H(\sigma))=o(L)`$. At fixed $`J`$, use $`C`$ as a random
family, mixing in the singleton family of the empty row with
probability $`o(1)`$ sufficient to make every mean frequency at most
$`c`$. This is possible uniformly in $`J`$ by (15) and total probability.
In the notation of the [universal distribution](random-families.md),
averaging over $`J`$ gives
```math
\mathbb E_J L_1\ge L-D_1-o(L),\qquad
 \mathbb E_J L_t\le L-D_1-\epsilon L+o(L)\quad(t\ge2).
```
The first bound uses $`H(\tau)\le\log|F|`$. For $`2\le t<T`$, unless
an empty singleton symbol occurs, all possible unions are in the
fibre of $`u`$ in (14). For $`t\ge T`$ use the first $`T`$ draws when
ordinary and the output weight restriction of (14), which persists
after further unions. The log size on exceptional events is at most
$`L`$, so the errors are uniform in $`t`$. This contradicts the universal
inequality by using the same distribution on $`t`$ at every $`J`$. This
proves (13).

## What equality at the infimum requires

**Proposition.** Suppose $`c<1/2`$, $`\overline S>0`$ and $`\max_i p_i=c`$
for a mixture $`\mu`$ of maximizers. Let $`I=\{i:p_i=c\}`$. For every
probability vector $`w`$ on $`I`$ there is a mixture $`\nu`$ of maximizers with
```math
\nu(B)\ge\mu(B)\ \text{for every increasing }B\subseteq\mathcal F,
 \quad \mathbb E_\nu V=\mathbb E_\mu V,\quad
 \mathbb E_\nu(w\cdot X)\ge 1/2+\delta/2,                     \tag{16}
```
where $`\delta`$ is from (13). If $`\mu`$ is itself a maximizer with
$`S(\mu)>0`$, then $`\nu`$ can be chosen to be a single maximizer.

In particular, (1) is strict if the maximizer is unique. It is also
strict if for some $`i`$ with $`p_i=c`$, $`V`$ strictly increases whenever
a strict inclusion of rows changes bit $`i`$. For some $`u>0`$ the
function $`V-uX_i`$ is then increasing by finiteness. Its expectation
cannot decrease under (16), by summing over its increasing level sets.
Apply this with $`w`$ concentrated at $`i`$ to get a contradiction.

Use the construction above, taking just one block with all $`k`$ laws
equal to $`\mu`$ when seeking a single maximizing law $`\nu`$. Fix $`w`$ and suppose
the corresponding assertion (16) fails. We show that there exists
$`\zeta>0`$ such that for every sufficiently large $`k`$, as $`N\to\infty`$
the number of members of $`\mathcal A_G`$ with empirical row law $`\xi`$
satisfying
```math
\mathbb E_\xi(w\cdot X)\ge1/2+3\delta/4                      \tag{17}
```
is at most $`\exp(n(\overline S-\zeta))`$ with probability tending to one.

In (3), for any limiting type within one block, the bracket is at
most $`S(\xi_s)`$ where $`\xi_s`$ is the law of $`W`$ in that block.
To verify this, for a tuple $`P`$ of $`k`$ rows define
```math
\Phi_k(P)=H(P)-\sum_j\theta_j H(f_j(P))+
                     \mathbb E\sum_{\ell=1}^k V(P_\ell).
```
The chain rule gives $`\Phi_k(P)\le kM`$, since in each negative term
conditioning on all preceding rows can only decrease the corresponding
conditional entropy. In a limiting type $`P`$ is a product of maximizers,
so $`\Phi_k(P)=kM`$. Subtracting the mean of the functional of $`P`$
conditional on $`W`$ gives
```math
I(W;P)\ge\sum_j\theta_j I(W;R_j)
          \ge\sum_j\theta_j I(f_j(W);R_j).
```
Expanding proves the bracket bound.

Average the pairs $`(\xi_s,\Phi(\xi_s))`$ over blocks to obtain
$`(\xi,z)`$ in the compact convex hull of
$`\{(\rho,\Phi(\rho)):\rho\text{ a law on }\mathcal F\}`$.
For one block use just this compact set itself. The exponent per
copy in the count is at most $`z-\mathbb E_\xi V`$. Any limit as
$`k\to\infty`$ of these limiting pairs obeys
```math
\xi(B)\ge\mu(B)\quad(B\text{ increasing}),\qquad
 \mathbb E_\xi V\ge \mathbb E_\mu V
```
by the empirical thresholds, and also (17). Since $`z\le M`$, the
limiting exponent is at most $`M-\mathbb E_\mu V=\overline S`$.
Equality requires $`z=M`$, hence a mixture of maximizers, or a single
maximizer for one block, and $`\mathbb E_\xi V=\mathbb E_\mu V`$.
This contradicts the failure of (16). Compactness therefore gives
a uniform positive gap for all sufficiently large $`k`$ in the limiting
types. If no candidate types exist there is nothing to count.
By (3) and the polynomial number of types at fixed $`k`$, the expected
count is at most $`\exp(n(\overline S-2\zeta))`$ for some fixed
$`\zeta>0`$ and sufficiently large $`N`$ at each such $`k`$. Markov's
inequality proves the count bound.

Finally take a diagonal sequence with $`k\to\infty`$ and $`N`$
sufficiently large for each $`k`$. We may choose realizations $`g_0`$ of $`G`$
satisfying the count bound, with
```math
\log|\mathcal A_{g_0}|=n\overline S+o(n),\qquad
 H(\mathbf X\mid G=g_0)=n\overline S+o(n),
```
and all but $`o(n)`$ copies having conditional inclusion probabilities
within $`o(1)`$ of their respective $`p_i`$. Indeed the size upper bound
holds with high probability by (4) and Markov's inequality. The
nonnegative difference between log size and conditional entropy
has expectation $`o(n)`$ at fixed $`k`$ by (4), (8) and
$`M-\mathbb E_{\mu^{[k]}} V=\overline S_k`$. The log size also has
mean at least $`n\overline S_k-o(n)`$ by (8), and its upper deviations
above $`n\overline S_k`$ have mean $`o(n)`$ by (4) and the deterministic
bound $`n\log|\mathcal F|`$. Hence its lower deviations have mean
$`o(n)`$ as well. Use (9) with tolerances tending to zero slowly for
the exceptional fraction.

Project away those exceptional copies. The entropy lost is $`o(n)`$
and all marginals are at most $`c+o(1)`$. The projected family thus
has log size $`n\overline S+o(n)`$, which tends to infinity. Spread the
weights $`w`$ evenly over the retained copies. Any projected row of
weighted mean at least $`1/2+\delta`$ comes from an assignment satisfying
(17) for sufficiently large $`n`$. The count bound gives its upper-tail
event uniform probability at most $`\exp(-n\zeta+o(n))`$ on the
projection. This contradicts (13) and proves (16).


---

[References](../references.md) · [Reproducible certificates](../code/README.md)
