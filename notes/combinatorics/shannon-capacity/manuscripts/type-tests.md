# Completely positive tests on types and a sharp odd-cycle threshold

The [contraction tests](contractions.md) impose complete positivity
after some coordinates are retained. We determine when a positive
fraction of the coordinates still gives the Lovász exponent on
words with prescribed letter frequencies. On an odd cycle there
is a sharp threshold above which the Lovász and fractional clique
cover exponents differ, so the positive fraction can be chosen
uniformly above any fixed rate exceeding that threshold.

Write $`G^n`$ for the strong power of a nonempty simple graph on
$`q`$ vertices. For a probability distribution $`p`$, let
$`T_p^{(n)}`$ consist of words of type $`p`$, meaning letter
counts $`np_i`$. We use $`G_{n,p}=G^n[T_p^{(n)}]`$ for lengths
where all counts are integral. Add $`p`$ to the notation
$`P_t,P^*_t,P^a_t`$ of the [three tests](contractions.md#statement)
to indicate the same optimizations on this subgraph, with
matrices extended by zeros to the whole power.

Use natural logarithms, the [theta body](schrijver.md#application-to-the-weighted-programs)
$`\mathcal K(G)`$ and the polytope
```math
      \mathcal Q(G)=\{x\ge0:\sum_{i\in S}x_i\le1
                              \ \text{for every clique }S\}.
```
Let $`H`$ denote entropy in nats and set
```math
 \begin{aligned}
 f_\vartheta(p)&=H(p)+\max_{x\in\mathcal K(G)}\sum_i p_i\log x_i,\\
 f_\kappa(p)&=H(p)+\max_{x\in\mathcal Q(G)}\sum_i p_i\log x_i.
 \end{aligned}
```
We omit zero frequencies and work on the support of $`p`$.
For rational $`p`$, put $`f_\alpha(p)=\lim_n n^{-1}\log\alpha(G_{n,p})`$
along admissible lengths, which exists by concatenation.
By the [empirical type bound](schrijver.md#uniform-comparison-on-empirical-types)
and $`\mathcal K(G)\subseteq\mathcal Q(G)`$,
$`f_\alpha\le f_\vartheta\le f_\kappa`$.

## Statements

**Theorem.** Fix rational $`p`$. For $`t=o(n)`$, all three
normalized log optima converge to $`f_\vartheta(p)`$.
The same holds at $`t=\lfloor\delta n\rfloor`$ for some
$`0<\delta\le1`$ if and only if
```math
        f_\vartheta(p)\lt f_\kappa(p)
                 \quad\text{or}\quad f_\alpha(p)=f_\vartheta(p).
                                                                    \tag{1}
```
For every $`0<\delta\le1`$,
```math
   \limsup_n n^{-1}\log P_{\lfloor\delta n\rfloor}(G,n,p)
       \le (1-\delta) f_\kappa(p)+\delta f_\alpha(p).             \tag{2}
```

**Odd cycles.** For $`G=C_{2m+1}`$, $`m\ge2`$, let
```math
      \tau_m=\max\{e^{f_\vartheta(p)}: f_\vartheta(p)=f_\kappa(p)\},
```
over all real probability vectors. Then $`\tau_2=2`$. For
$`m\ge3`$ put
```math
 c_k=\cos(\pi/k),\quad a_k=\frac{c_k^k}{1+c_k^k},\qquad
 g_b(a)=b\big((1+1/b)^a-1\big).
```
We have
```math
  \tau_m=m+\max_{3\le k\le m}g_{m-k+1}(a_k)
         =m+\frac12-\frac{(\pi+1)^2}{8m}+O(m^{-2}).              \tag{3}
```
The supremum is unchanged when restricted to rational types.
For any $`\tau>\tau_m`$ there are $`c,\delta>0`$ such that
simultaneously at every $`n,p`$ with integral $`np`$ and
$`e^{f_\vartheta(p)}\ge\tau`$,
```math
 P^a_{\lfloor\delta n\rfloor}(G,n,p)
           \ge c (n+1)^{-(2m+1)}\exp(n f_\vartheta(p)).          \tag{4}
```
In particular $`\tau_3=2+2^{1/9}`$, strictly below the
[seven-cycle lower bound](../paper/paper.pdf). Hence this
obstruction applies uniformly to every type capable of reaching
that lower bound in Lovász rate. The threshold in (3) concerns
equality of the two upper exponents. Whether the independence
exponent meets them at the threshold is separate.

## Proof for a fixed type

In this section equation numbers prefixed by C refer to
the [contraction proof](contractions.md). We restrict to
the support of $`p`$.

For the lower bounds take a maximizer $`x`$ for $`f_\vartheta`$.
It is strictly positive. Use a correlation $`B`$ vanishing on edges
with $`B\succeq R=bb^\top,\ b_i=\sqrt{x_i}`$, by the
[description of the theta body](schrijver.md#application-to-the-weighted-programs).
In (C4) use this $`R`$, $`C=B-R`$, and restrict to $`T_p^{(n)}`$.
The construction through (C10) only needs the first two
subdivision properties, omitting the extra row and probability
bounds for interpolation. Those two follow as before from
$`b>0`$ and $`C\succeq0`$. Dividing by $`|T_p^{(n)}|`$ gives objective
at least
```math
                 r_k |T_p^{(n)}|\prod_i x_i^{np_i}
                    \ge r_k e^{n f_\vartheta(p)}/(n+1)^q.
```
The choice used to prove (C1) gives $`\log r_k=-o(n)`$ for $`t=o(n)`$.

If $`f_\vartheta<f_\kappa`$, put $`q_S(i)=x_i\mathbf1_{i\in S}`$
on cliques with $`\sum_{i\in S}x_i=1`$. Then $`p`$ lies outside
the convex hull of these distributions. Otherwise
$`\sum_i (p_i/x_i)y_i\le1`$ for every $`y\in\mathcal Q(G)`$,
so the tangent inequality for the logarithm makes $`x`$
optimal for $`f_\kappa`$ too. Thus the same separation gives
(C3), since the unit nonnegative vectors of vanishing quadratic
form still have squares $`q_S`$. Every word of type $`p`$
satisfies the threshold for $`g`$, so (C6)–(C10) apply with
$`\rho=1`$ for a positive fraction of coordinates. This gives
constant $`r_k>0`$. The upper bound for all three tests
follows from the empirical Lovász bound. The case $`f_\alpha=f_\vartheta`$ is immediate.

For the upper bound take $`0<s<n`$ with $`sp`$ integral. We claim
```math
 P_s(G,n,p)\le
     \frac{|T_p^{(n)}|}{|T_p^{(s)}|\,|T_p^{(n-s)}|}
         \alpha(G_{s,p})\,e^{(n-s) f_\kappa(p)},
```
where superscripts denote lengths. Indeed for a maximizer $`y`$
in $`f_\kappa`$, the tangent condition gives
$`\max_{z\in\mathcal Q(G)}\sum_i(p_i/y_i)z_i=1`$.
Linear programming duality gives clique weights of sum one
covering vertex $`i`$ to weight $`p_i/y_i`$, with equality
by positivity of $`y`$. The product cover restricted to
$`G_{n-s,p}`$ therefore covers every word to exactly
$`e^{-(n-s)f_\kappa(p)}`$. This gives the corresponding
exponential upper bound on the fractional clique cover.
For a matching lower bound up to polynomial factors, use
$`y^{\otimes(n-s)}`$ on the type in the dual program. It is
feasible since every strong-product clique projects to cliques,
and its value is
$`|T_p^{(n-s)}|\prod_i y_i^{(n-s)p_i}`$.

Retain a uniformly random set of $`s`$ coordinates. Restrict
to words whose retained part has type $`p`$, hence so does
the remaining part. Every word survives with probability
$`r=|T_p^{(s)}|\,|T_p^{(n-s)}|/|T_p^{(n)}|`$.
The expected trace is $`r`$ and the expected sum of entries is
at least $`r^2`$ times the original sum, by convexity of the
positive semidefinite quadratic form on the random indicator.
For each selection the restricted matrix inherits the first test
by restricting the contracting vector and taking a principal
submatrix on the retained side. Apply the proof of (C11)
with the product
cover rescaled to coverage one on the remaining side. This
bounds the sum by its trace times
$`\alpha(G_{s,p})e^{(n-s)f_\kappa(p)}`$, proving the claim.
Since $`r\ge(n+1)^{-2q}`$ by the multinomial bounds, rounding
$`s`$ down from $`\delta n`$ to an admissible length proves
the asserted upper bound. At $`\delta=1`$ use the endpoint
directly.

## Which types meet both upper bounds?

Suppose $`e^{f_\vartheta(p)}=e^{f_\kappa(p)}`$ on $`C_{2m+1}`$.
Any proper support is covered by $`m`$ edges of a path on
$`2m`$ vertices. Thus the common value is at most $`m`$ by
the entropy inequality $`H(p)+\sum p_i\log x_i\le\log\sum x_i`$.
The value $`m`$ itself is attained on a uniform independent
set of size $`m`$. We henceforth assume full support.

Choose a common maximizing vector $`x`$. Its entries lie strictly
between zero and one. Call an edge $`ij`$ tight if $`x_i+x_j=1`$.
Every vertex is on a tight edge, since otherwise its coordinate
could increase in $`\mathcal Q(G)`$. By the same tangent and
linear programming argument as above there are numbers $`t_e\ge0`$
on the tight edges, summing to one, such that
```math
                   p_i=x_i d_i,\qquad d_i=\sum_{e\ni i}t_e .     \tag{5}
```
Conversely this condition on a vector $`x\in\mathcal K(G)`$
with full-support $`p`$ ensures optimality for both programs.

### The angle constraint

Use unit vectors $`h,v_i`$ in the
[theta body representation](schrijver.md#application-to-the-weighted-programs),
with $`v_i\perp v_j`$ for adjacent vertices, changing signs so
$`\langle h,v_i\rangle=\sqrt{x_i}`$. Write
```math
       v_i=\sqrt{x_i}h+\sqrt{1-x_i}\,u_i,\qquad
       D(a)=\sqrt{a/(1-a)}.
```
The $`u_i`$ are unit vectors perpendicular to $`h`$.
Along every edge the inner product of its two $`u`$'s is
$`-D(x_i)D(x_j)`$. On tight edges they are opposites.

Put $`r_e=D(x_i)D(x_j)`$ on each edge $`e=ij`$.
Then $`\sum_e\arccos r_e\ge\pi`$. Indeed traverse the cycle,
alternating signs on successive $`u_i`$'s. Consecutive vectors
then make angles $`\arccos r_e`$, and the final vector is the
negative of the first. Use the triangle inequality for angles.
Only nontight edges contribute, each strictly less than $`\pi/2`$.
Thus their number $`k`$ is at least three. The tight paths
between them have at least two vertices each, so $`k\le m`$.
This already settles $`m=2`$.

Number the paths cyclically. Path $`j`$ has $`2b_j`$ or
$`2b_j+1`$ vertices, with $`b_j\ge1`$. Call the latter paths
odd. Their number $`o`$ is odd. The entries of $`x`$ alternate
between complementary values on each path, starting with
$`a^{(j)}`$. Put $`z_j=\log((1-a^{(j)})/a^{(j)})`$ on odd
paths. The product of the $`r_e`$'s on the gap edges between
successive odd paths $`j,j'`$, including the intervening even
paths, is $`\exp(-(z_j+z_{j'})/2)`$, since the two ends of
every even path cancel. Thus $`z_j+z_{j'}\ge0`$.
The total product on all gaps is $`e^{-\sum_{\rm odd} z_j}`$.
By concavity of $`\log\cos`$ on $`[0,\pi/2)`$ and the angle
constraint,
```math
       e^{-\sum_{\rm odd}z_j}\le c_k^k .                         \tag{6}
```

### Entropy on the paths

Write $`s_j`$ for the sum of the $`t_e`$'s in path $`j`$.
Within this path the numbers $`d_i/s_j`$ on each parity
class sum to one, since every edge meets both classes.
Consequently
```math
 \begin{aligned}
   f_\vartheta(p)&=-\sum_i p_i\log d_i\\
       &\le H(s)+\sum_j s_j\log A_j\le \log\sum_j A_j,\\
 A_j&=\begin{cases}
        b_j&\text{on an even path},\\
        b_j(1+1/b_j)^{a^{(j)}}&\text{on an odd path}.
       \end{cases}
 \end{aligned}                                                   \tag{7}
```
Indeed the conditional contributions after $`H(s)`$ are
weighted averages of the two parity entropies, with weights
$`a^{(j)},1-a^{(j)}`$. Bound each by the log size of its class.

Set $`b=m-k+1`$. Since
$`\sum_j b_j=m-(o-1)/2`$, every $`b_j\le b`$.
For $`0\le a\le1`$, $`g_b(a)`$ is nondecreasing in $`b`$
and is at most $`a`$, by the slopes of chords of the concave
function $`u\mapsto (1+u)^a`$ from $`u=0`$. Define
```math
              L(z)=g_b\big(1/(1+e^z)\big).
```
It is decreasing and convex on $`z\ge0`$, because $`g_b`$
is increasing and convex in $`a`$ and the inner function
is decreasing and convex there. Also $`L(z)+L(-z)\le1`$.

We claim that
```math
   \sum_{\rm odd} L(z_j)
      \le (o-1)/2+L\left(\sum_{\rm odd} z_j\right).               \tag{8}
```
If an entry in this cyclic list is negative, its triple with
its two neighbors has the form $`a,-d,c`$, with $`a,c\ge d>0`$.
The neighbors are distinct positions since a sole entry must
be nonnegative. Convexity gives
```math
      L(a)+L(c)\le L(d)+L(a+c-d).
```
Replace the triple by its sum. The sum of its $`L`$-values
decreases by at most one, and the new entry dominates both
neighbors it replaces, preserving nonnegativity of adjacent
sums. Repeat until all entries are nonnegative. Now replace
pairs by their sum, using
$`L(a)+L(c)\le L(0)+L(a+c)`$ and $`L(0)\le1/2`$.
This proves (8).

Combining (6)–(8) gives
```math
        e^{f_\vartheta(p)}
          \le \sum_j b_j+\sum_{\rm odd} L(z_j)
          \le m+g_b(a_k).
```

### Attainment and rational approximation

Fix $`3\le k\le m`$, put $`b=m-k+1`$ and $`c=c_k`$. Use one
path of length $`2b+1`$ in vertices, followed cyclically by
$`k-1`$ paths of two vertices each. On the long path alternate
$`a_k,1-a_k`$, starting and ending with $`a_k`$. On short
path $`j=1,\ldots,k-1`$ start with the unique value $`v`$
satisfying $`D(v)=c^{j-k/2}`$ and end with $`1-v`$.
Every gap now has $`r_e=c`$.

For the long path choose the first $`u_i`$ at angle zero in a
fixed plane. For short path $`j`$ choose its first vector at
angle $`\pi-j\pi/k`$. Alternate signs along each path.
Consecutive vectors have the required inner products
$`-1`$ or $`-c`$, including at the closing gap.
Using a handle $`h`$ perpendicular to this plane constructs
the theta-body representation.

Choose $`s_j`$ proportional to $`A_j`$. For the long path, on
its edges numbered $`1,\ldots,2b`$, assign the conditional
probabilities
```math
      \frac{b+1-i}{b(b+1)}\quad\text{on edge }2i-1,\qquad
      \frac{i}{b(b+1)}\quad\text{on edge }2i
                \qquad(1\le i\le b).
```
These give uniform incident weights within each parity class.
On each short path put its mass on its only edge. Thus (5)
gives a distribution attaining both equalities in (7) and
the desired $`m+g_b(a_k)`$.

To obtain rational approximations, first replace $`c`$ by
$`c'=(1-\epsilon)c`$ in the formulas for the coordinates,
using $`(c')^k/(1+(c')^k)`$ on the long path. The required
Gram matrix of the $`k`$ initial vectors is obtained by mixing
the original one with weight $`\epsilon`$ on the identity.
It is positive definite for $`0<\epsilon<1`$. Hence the
starting values of the paths may be perturbed slightly to
rational numbers while maintaining feasibility. Indeed only
off-diagonal entries at consecutive paths need be adjusted,
continuously, to meet the new edge conditions. Approximate
the tight-edge probabilities by positive rational ones summing
to one and use (5). Letting $`\epsilon`$ decrease to zero proves
the rational supremum claim.

### Asymptotic form

Taylor expansion gives
```math
 a_k=\frac12-\frac{\pi^2}{8k}+O(k^{-3}),\qquad
 g_b(a)=a-\frac{a(1-a)}{2b}+O(b^{-2})
```
uniformly in $`0\le a\le1`$ for the second estimate.
Taking $`k`$ nearest to $`\pi(m+1)/(\pi+1)`$ gives a deficit
from $`1/2`$ of order $`1/m`$. At a maximizing $`k`$, both
$`k`$ and $`b=m-k+1`$ must therefore be of order $`m`$.
Indeed $`1/2-a_k`$ is bounded below by a positive constant
times $`1/k`$. Also $`a_k-g_b(a_k)`$ is bounded below by a
positive constant times $`1/b`$, since the $`a_k`$ stay in
a compact subinterval of $`(0,1)`$ and the chord inequality
is strict there. Consequently the deficit is
```math
          \frac18\left(\frac{\pi^2}{k}+\frac1b\right)+O(m^{-2}).
```
The first term is at least $`(\pi+1)^2/(8(m+1))`$ by
Cauchy–Schwarz, attained up to $`O(m^{-2})`$ by the rounded
choice above. This proves (3).

## Uniformity above the threshold

The distributions with $`e^{f_\vartheta}\ge\tau>\tau_m`$
form a compact set. Indeed the maximized function is upper
semicontinuous with zero terms omitted. All these distributions
have full support, and their maximizers $`x`$ vary continuously
by compactness and strict concavity since $`x_i\ge p_i`$ by
the [type bound](schrijver.md#uniform-comparison-on-empirical-types).

For each such $`p`$, the separating $`g,\beta`$ from the
fixed-type argument work in a neighborhood. Indeed a
nontight clique stays nontight nearby and the strict
expectation inequalities persist. We explain the uniform
choice of constants in the [contraction proof](contractions.md)
on a sufficiently small closed neighborhood.

* Take $`W`$ to be the indicator matrix of distinct
  nonadjacent pairs. Every permissible correlation $`B`$
  satisfies $`W\ge |B-I|`$ entrywise. The argument of
  (3) there gives a uniform positive $`\eta`$ by compactness
  in $`B,x`$ and the nonnegative unit vector.
* In the subdivision, strict diagonal dominance of $`\Psi_0`$
  and interiority for the intermediate matrices are uniform
  by compactness and positivity of $`x`$. For the final step
  the random sign argument for $`\Phi_k-R/2`$ uses only
  a positive lower bound on the entries of $`x`$ and a bound
  on the diagonal of $`B-R`$. Thus one subdivision and
  one positive diagonal reserve work on this neighborhood.
* The spectral and entrywise ratios in the two Jensen bounds
  of (6) there are uniformly bounded, by positive definiteness
  and entrywise positivity of the finitely many interior
  $`T_j`$. Thus a common exponential factor and common
  $`\delta>0`$ work in (7)–(10) there.

Take a finite cover. Decreasing $`c`$ for the finitely many
small lengths proves (4).
