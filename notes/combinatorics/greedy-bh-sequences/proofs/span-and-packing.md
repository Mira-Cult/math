# Span bounds and packing

For a finite set $`A\subset\mathbb Z`$, its span is $`G=\max A-\min A`$. For a signed vector $`v`$, put $`P(v)=\sum_i\max(v_i,0)`$, $`N(v)=P(-v)`$, and $`\rho(v)=\max(P(v),N(v))`$. The main result applies to every $`B_h`$ set, without a greediness assumption.

## From $`B_h`$ sets to cross-polytope packings

Let $`\Delta_d`$ be the supremal translative packing density of the unit ball of $`\ell_1^d`$. For every sufficiently large $`j`$, every $`h\ge1`$, and every integer $`B_h`$ set $`A`$ of size $`j+2`$,

```math
j!G>2.938^j(h+1)^j.
```

The proof first shows

```math
\limsup_{d\to\infty}\Delta_d^{1/d}<\frac{2}{2.938}.
```

Here is the lattice transfer. Suppose $`a_0,\ldots,a_{d-1}`$ form a $`B_h`$ set in a finite abelian group of order $`M`$. The lattice of $`z\in\mathbb Z^{d-1}`$ with $`\sum_{i=1}^{d-1}z_i(a_i-a_0)=0`$ has index at most $`M`$. Complete $`z`$ to $`(-\sum_i z_i,z)`$. Every nonzero such relation has positive and negative costs at least $`h+1`$, for otherwise its two sides give distinct equal-length sums that can be padded to length $`h`$. Thus the completed relation has $`\ell_1`$ norm at least $`2(h+1)`$. Scaling by $`h+1`$ and adjoining $`2e_0`$ gives a full lattice packing of the unit cross-polytope. Its determinant is at most $`2M/(h+1)^{d-1}`$, and hence

```math
\frac{M}{(h+1)^{d-1}}\ge\frac{2^{d-1}}{d!\Delta_d}.
```

For an integer set, translate its minimum to zero and embed it into the cyclic group of order $`M=hG+1`$. Since all $`h`$-sums lie in $`[0,hG]`$, distinct integer sums remain distinct modulo $`M`$. Taking $`d=j+2`$ gives

```math
j!\frac{G}{(h+1)^j}\ge
\frac{2^{j+1}}{(j+1)(j+2)\Delta_{j+2}}.
```

The strict exponential saving in the packing density absorbs the polynomial factor and proves the span bound.

## A finite-alphabet code estimate

The packing bound comes from a code estimate that turns a positive semidefinite matrix into a small Gram projection. Let $`\mathcal A`$ be a fixed finite alphabet with real coordinates $`x_a`$. On words $`u,v\in\mathcal A^d`$, use the additive distance $`D(u,v)=\sum_i|x_{u_i}-x_{v_i}|`$. Let $`B`$ be a positive semidefinite matrix indexed by the alphabet with $`\operatorname{tr}(B^2)=1`$, and set

```math
p_a=(B^2)_{aa},\qquad
\lambda=\operatorname{spec}(B^2),\qquad
L=\sum_{a,b}|x_a-x_b|B_{ab}^2.
```

For any $`\beta>L`$, there is a type $`p^{(d)}\to p`$ such that every code on that type with minimum distance at least $`\beta d`$ has size

```math
\exp\bigl(d(H(\lambda)+o(1))\bigr),
```

where $`H`$ is entropy with natural logarithms. The bound is proved as follows. The tensor matrix $`Z=B^{\otimes d}`$ has Frobenius norm one, and its squared entries have expected distance $`dL`$. Keep the product eigenvectors whose eigenvalue-index type is within $`d^{-1/4}`$ of $`\lambda`$. Their span has dimension at most $`\exp(d(H(\lambda)+o(1)))`$ and captures all but $`o(1)`$ of the Frobenius mass. Enlarge it by the invariant matrix algebra for permutations of positions. The algebra has dimension at most polynomial in $`d`$, so the dimension bound is unchanged exponentially. The resulting projection $`P`$ commutes with every invariant matrix.

Restrict also to a type class of original words. The two projections commute. On their intersection, consider the least eigenvalue of the map $`X\mapsto E(D\circ X)E`$ on symmetric matrices, where $`E`$ is the joint projection and $`\circ`$ is entrywise multiplication. A positive semidefinite minimizer exists because squared Euclidean distance has a positive semidefinite Gram representation. Averaging it over position permutations and using the sign of $`D\circ X`$ on the kernel of $`X`$ yields a positive semidefinite matrix $`K`$ with

```math
\theta K-D\circ K\succeq0,\qquad \theta\le dL+o(d).
```

Choose a type on which the diagonal of $`K`$ is positive and normalize it to one. For a code of size $`N`$ on that type, restricting the inequality to the code and taking a Frobenius inner product with $`K`$ shows $`\|K_C\|_F^2=O(N)`$. Its rank is at most $`\operatorname{rank}E`$, while its trace is $`N`$. Cauchy–Schwarz on its eigenvalues gives $`N^2\le\operatorname{rank}(E)\|K_C\|_F^2`$, proving the code bound.

To pass from words to volume, take disjoint real intervals of lengths $`\ell_a`$ and centers $`x_a`$ with $`L+\max_a\ell_a<2`$. Product boxes of a fixed type give a region whose log-volume per dimension tends to $`H(p)+\sum_a p_a\log\ell_a`$. Rounding points in a packing of radius-$`d`$ balls to their interval centers gives a code of minimum word distance greater than $`Ld`$. Averaging the code count over translations bounds the packing density by

```math
\limsup_{d\to\infty}\frac1d\log\Delta_d
\le\log2+1+H(\lambda)-H(p)-\sum_a p_a\log\ell_a.
```

Polynomial kernels on $`[0,1]^2`$ turn this into an integral inequality. Exact rational certificates for two kernels give bases $`2.917`$ and $`2.928`$. The second proves

```math
\limsup_d\Delta_d^{1/d}<2/2.928.
```

The kernel and entropy checks use exact rational arithmetic. The proofs of the projection and volume bounds are analytic.

## Auxiliary labels and the base $`2.938`$

An auxiliary-label refinement improves the exponential rate to

```math
\limsup_d\Delta_d^{1/d}<2/2.938.
```

Each visible alphabet symbol is given a finite-dimensional label space. A positive semidefinite matrix on symbol-label pairs has square $`\rho`$ of trace one. Write $`p_a=\operatorname{tr}\rho_{aa}`$, $`\sigma_a=\rho_{aa}/p_a`$, $`H_c=\sum_a p_a H(\sigma_a)`$, and $`L=\sum_{a,b}d_0(a,b)\|B_{ab}\|_F^2`$. The word bound becomes

```math
|C|\le\exp\bigl(d(H(\rho)-H_c+o(1))\bigr)
```

on suitable visible-symbol types. The gain $`H_c`$ comes from removing, word by word, low-rank invariant subspaces in the auxiliary labels. A pretty-good measurement argument supplies a positive semidefinite distance certificate on the remaining subspace. The same box-volume transfer then bounds packing density.

The explicit 512-cell matrix construction and rational inequalities in [conditional.py](../replay/conditional.py) certify the asymptotic base. The matrices are fixed integer data. The argument has no unproved condition; “auxiliary labels” refers only to added coordinates in the proof. The full invariant-projection argument for labels and the explicit translation-averaged rational certificate are in [label-assisted packing bounds](label-assisted-packing.md). The matrix-valued density $`R(x)`$ in that proof satisfies a packing inequality

```math
\Delta_d\le \frac{(2d)^d}{d!}\,\epsilon^{-1-1/s}M_s^{d/s},
\qquad L\le2(1-\epsilon),
```

where $`M_s=\int\operatorname{tr}(R(x)^{1+s}W^{-s})\,dx`$. This inequality follows by averaging the pretty-good measurement over translations and applying the trace inequality $`p^{1+s}\le\operatorname{tr}(A^{1+s}B^{-s})q^s`$. The certificate in [averaging.py](../replay/averaging.py) checks the resulting finite rational estimates.

## Explicit bounds for all $`h`$

The finite estimates are uniform in every $`h\ge1`$. The following pairs give

```math
j!G>b^j(h+1)^j
```

for every integer $`B_h`$ set of size $`j+2`$ and every indicated $`j\ge j_0`$.

| $`b`$ | $`j_0`$ |
|---:|---:|
| 2.914214 | 250,000 |
| 2.915 | 280,000 |
| 2.928 | 1,600,000 |
| 2.938 | 2,500,000,000 |

The 2.914214, 2.915, 2.928, and 2.938 rows are all certified by translation averaging, using successively smaller slack and finer subdivisions. Earlier finite-alphabet certificates gave 2.915 from $`j=10^8`$, 2.928 from $`j=10^9`$, and 2.938 from $`j=10^{13}`$; the displayed cutoffs are the sharper bounds. The exact moment and gap data are in [label-assisted packing bounds](label-assisted-packing.md).

## The printed-coefficient discrepancy

O'Bryant's published Theorem 1 and journal abstract display the coefficient

```math
T_j=\frac1{2^jj!}\sum_{i=0}^{j-1}\binom{j-1}i\binom ji2^i
```

in $`\gamma_{j+1}(h)\le T_jh^j+O_j(h^{j-1})`$. But

```math
j!T_j\le 2^{-j}(1+\sqrt2)^{2j}
=\left(\frac{3+2\sqrt2}{2}\right)^j
<2.914214^j.
```

The explicit span estimate therefore contradicts the displayed coefficient for every fixed $`j\ge250000`$, by letting $`h\to\infty`$. A separate continuous optimization proves that the first failure is already at $`j=11`$, the twelfth positive term. For every sufficiently large multiple of 30,

```math
\liminf_{\substack{h\to\infty\\30\mid h}}
\frac{\gamma_{12}(h)}{h^{11}}
>T_{11}+\frac{63615604313747}{266744016000000000000000},
\qquad T_{11}=\frac{2052737}{9083289600}.
```

The index-11 proof identifies a unique minimizing leading digit vector and then shows that the next leading coefficient is strictly above $`T_{11}`$. Earlier terms through $`\gamma_{11}`$ have strict leading-coefficient bounds below their printed $`T_j`$. The continuous certificates cover the full limiting digit regions. No sampling of a finite sequence is used to establish the first failure.

The paper's proof on pp. 11–12 uses a different recurrence, $`\alpha_{j+1}=\alpha_j/2+T_j`$, with an additional summand. The span estimates do not contradict that recurrence. No conclusion is established here for every intermediate index $`11<j<250000`$.

## Leading coefficient and algorithmic consequences

If $`c_k`$ is any leading coefficient of $`\gamma_k`$ and $`V_j=\binom{2j}j/j!`$, the signed-volume estimate gives

```math
\frac{V_{k-1}}{2^{k-1}}\le c_k\le\frac{V_{k-1}}2,
```

with strict upper inequality for $`k\ge3`$. Packing improves this to

```math
\liminf_{j\to\infty}(j!\min c_{j+1})^{1/j}>2.879,
\qquad
\limsup_{j\to\infty}\frac{\max c_{j+1}}{V_j}\le\frac1{e^2-1}.
```

The cross-polytope code bounds also improve the bit complexity of the prefix and single-constituent algorithms. If $`X\subset\mathbb R^n`$ satisfies $`\|x\|_1\le1+\delta`$ and $`\|x-x'\|_1\ge1`$ for distinct points, the scalar estimate gives

```math
|X|\le C_0n^{5/2}\exp(C_1n\delta)(1.554)^n.
```

The matrix estimate improves this to

```math
|X|\le C\exp(Kn\delta)(1.449)^n.
```

At $`\delta=0`$ these bound the translative kissing number of the cross-polytope. More explicitly, centers y of translates touching the central unit ℓ₁ ball satisfy ‖y‖₁=2 and have pairwise distance at least 2. Scaling the centers by 1/2 gives norm one and pairwise distance at least one, so the matrix estimate yields κ_T(K_n) ≤ C·1.449ⁿ. This improves Miller's asymptotic upper bound $`\kappa_T(K_n) \le 2.9162^{(1+o(1))n}`$ ([arXiv:2501.09245v3, Theorem 1](https://arxiv.org/abs/2501.09245v3)); the absolute factor C does not change the exponential base. Inserting the sharper code size into the digit-list enumeration changes the leading time factor from $`1.554^{k^2}`$ to $`1.449^{k^2}`$ in the algorithms above. The matrix method assigns a positive matrix state to each possible real coordinate and proves a pointwise cut inequality. The rational certificate [matrix-kissing.txt](../replay/matrix-kissing.txt) checks the fixed integer data. The optional numerical search file only discovers candidate data and is not used by the proof.

## Simplex packing rates

Let $`S_n`$ be the standard simplex, $`D_n=S_n-S_n`$ its difference body, and $`B_d`$ the unit $`\ell_1`$ ball for $`d=n+1`$. For lattice packing or translative packing, using the same packing notion on both sides,

```math
\begin{aligned}
\limsup_n\delta(D_n)^{1/n}&=\limsup_d\delta(B_d)^{1/d}<2/2.938,\\
\limsup_n\delta(S_n)^{1/n}&=\tfrac12\limsup_d\delta(B_d)^{1/d}<1/2.938.
\end{aligned}
```

The equalities also hold for liminf. The comparison follows from two complementary lifts. Completing each point of a $`D_n`$ packing by an integer layer gives a $`B_{n+1}`$ packing. Conversely, slice a periodic $`B_{n+1}`$ packing by the sum of its coordinates and project one sufficiently thin slab to $`D_n`$. For lattice packings, a dual-lattice vector gives a primitive hyperplane whose projected kernel lattice yields the reverse comparison. The geometric factors have $`n`$th root tending to one. The standard simplex relation

```math
\delta(S_n)=\frac{2^n}{\binom{2n}n}\,\delta(D_n)
```

then gives the factor $`1/2`$ in the exponential rate.

This answers the continuous lattice-packing question posed by Kovačević and Tan. It does not exchange limits in their discrete group problem. Their fixed-dimension relation between group orders and simplex lattice density instead implies that the liminf of the $`n`$th roots of those constants is strictly greater than $`2.938`$.

## Scope and remaining gap

The span inequalities hold for all integer $`B_h`$ sets and all sufficiently large dimensions with the stated cutoffs. The eventual packing-density statements concern translative or lattice packings in real space. No statement is made for arbitrary rotated packings. The coefficient discrepancy concerns the displayed formula in the published theorem, not its different proof recurrence. Failure at every individual index from 11 onward has not been proved.
