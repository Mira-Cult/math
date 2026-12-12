# Label-assisted bounds for cross-polytope packings

This page supplies the details behind the label method and the finite packing estimates used in [the span bound](span-and-packing.md). The labels are auxiliary vector coordinates in a proof. They do not change the words, their visible symbols, or the distance.

## A word bound from auxiliary labels

Let $`\mathcal A`$ be a fixed finite alphabet, with an additive distance

```math
D(u,v)=\sum_{i=1}^d d_0(u_i,v_i),
```

where $`d_0(a,b)=\|x_a-x_b\|^2`$ for fixed real Euclidean vectors. The special choice $`d_0(a,b)=|x_a-x_b|`$ is also available through the interval-indicator construction in [the scalar code argument](span-and-packing.md#a-finite-alphabet-code-estimate).

Attach a $`q`$-dimensional label space to each letter. Let $`B`$ be a positive semidefinite matrix on the letter-label pairs and set $`\rho=B^2`$, normalized by $`\operatorname{tr}\rho=1`$. For each letter $`a`$, write $`\rho_{aa}`$ for the corresponding diagonal block, and put

```math
p_a=\operatorname{tr}\rho_{aa},\qquad
\sigma_a=\rho_{aa}/p_a,\qquad
H_c=\sum_a p_a H(\sigma_a),\qquad
L=\sum_{a,b}d_0(a,b)\|B_{ab}\|_F^2.
```

Entropy uses natural logarithms and the eigenvalues of a trace-one matrix. Letters with $`p_a=0`$ may be deleted.

For every $`\beta>L`$, there are visible-letter types tending to $`p`$ such that every code on the selected type with minimum distance at least $`\beta d`$ has size

```math
|C|\le \exp\bigl(d(H(\rho)-H_c+o(1))\bigr).
```

The reduction is by invariant projections. For a word $`u`$, let $`p(u)=\prod_i p_{u_i}`$ and $`\sigma_u=\bigotimes_i\sigma_{u_i}`$. With $`Z=B^{\otimes d}`$ and rows grouped by visible words,

```math
(Z^2)_{uu}=p(u)\sigma_u,\qquad
\|Z\|_F^2=1,\qquad
\sum_{u,v}D(u,v)\|Z_{uv}\|_F^2=dL.
```

First project onto a space that captures almost all of $`Z`$ and commutes with every matrix invariant under coordinate permutations. Take the typical eigenspace of $`B^{\otimes d}`$, then adjoin its images under the algebra of invariant matrices. The algebra dimension is polynomial in $`d`$ because each orbit of a pair of words is specified by the finitely many joint letter-label counts. The resulting projection $`P`$ has rank at most $`\exp(d(H(\rho)+o(1)))`$ and $`\|(1-P)Z\|_F=o(1)`$.

There is a second projection that removes small invariant label spaces separately over each visible word. Set $`\eta=d^{-1/4}`$ and $`b=\exp(d(H_c-2\eta))`$. For a word $`u`$, let $`G_u`$ be its coordinate stabilizer. The algebra of label matrices commuting with $`G_u`$ has dimension at most $`(d+1)^{|\mathcal A|q^2}`$, since a pair of label words is specified by its joint counts inside each visible letter. Let $`F_u`$ be the span of the ranges of all matrices of rank less than $`b`$ in this algebra. A basis chosen from those matrices gives

```math
\dim F_u\le b(d+1)^{|\mathcal A|q^2}.
```

Let $`R_u=0`$ when the visible type differs from $`p`$ by more than $`\eta`$ in any coordinate, and otherwise let $`R_u`$ project onto $`F_u^\perp`$. The block projection $`R=\bigoplus_u R_u`$ is permutation-invariant. Chebyshev's inequality gives vanishing total mass on the discarded visible types. On the remaining words, sample an eigenvalue of each $`\sigma_{u_i}`$ according to its eigenvalue distribution. The negative logarithm of the product eigenvalue has mean $`dH_c`$ and finite variance, so the mass of eigenvalues exceeding $`e^{-d(H_c-\eta)}`$ tends to zero. The contribution of the smaller eigenvalues on $`F_u`$ is at most

```math
e^{-d(H_c-\eta)}\dim F_u
\le (d+1)^{|\mathcal A|q^2}e^{-d\eta}=o(1).
```

Thus $`\|(1-R)Z\|_F=o(1)`$. Since $`P`$ and $`R`$ commute, $`E=PR`$ has rank at most $`\operatorname{rank}P`$ and $`\|Z-EZE\|_F=o(1)`$.

Apply the least-eigenmatrix argument from the scalar code proof to the operator $`X\mapsto E(D\circ X)E`$ on symmetric matrices $`X=EXE`$. The multiplier $`D`$ acts by multiplying each label block $`X_{uv}`$ by $`D(u,v)`$. A positive semidefinite trial matrix $`EZE`$ gives a least eigenvalue $`\theta\le dL+o(d)`$. The sign on the kernel permits replacing a minimizing matrix by its absolute value; averaging over coordinate permutations then yields a nonzero invariant positive semidefinite $`K=EKE`$ with

```math
\theta K-D\circ K\succeq0.
```

For the full-space inequality, $`D\circ K`$ commutes with $`P`$, and $`R(D\circ K)R=D\circ(RKR)=D\circ K`$, since the multiplier is scalar on each visible-word block. This gives the required sign on the complement of $`E`$ as well.

Choose a visible type with positive diagonal trace of $`K`$ and normalize that trace to one. Invariance makes the trace the same at every word of this type. Every positive eigenspace of $`K_{uu}`$ has dimension at least $`b`$. Its spectral projection commutes with $`G_u`$ and has range in $`F_u^\perp`$, while a smaller rank would put that range inside $`F_u`$. Consequently $`\|K_{uu}\|_F^2\le1/b`$. If $`C`$ is a code on this type, restrict the matrix inequality to its words, including all labels, and take the Frobenius inner product with $`K_C`$. The diagonal estimate gives

```math
0\le\theta\|K_C\|_F^2-\sum_{u,v\in C}D(u,v)\|K_{uv}\|_F^2
\le(\theta-\beta d)\|K_C\|_F^2+\beta d|C|/b.
```

Thus $`\|K_C\|_F^2=O(|C|/b)`$.

```math
|C|\le\exp\bigl(d(H(\rho)-H_c+o(1))\bigr).
```

Indeed $`\operatorname{tr}K_C=|C|`$ and $`\operatorname{rank}K_C\le\operatorname{rank}P`$. Cauchy--Schwarz on its eigenvalues gives $`|C|^2\le\operatorname{rank}P\,\|K_C\|_F^2`$, proving the estimate.

## A finite packing inequality

Let $`R(x)`$ be a compactly supported, piecewise-constant positive semidefinite matrix function on the line, with finitely many pieces. Suppose

```math
S=\int R(x)\,dx,\qquad \operatorname{tr}S=1,
```

and define inverse powers on the range of $`S`$, as zero on its kernel. Put

```math
L=\iint |x-y|\,\operatorname{tr}\bigl(R(x)S^{-1/2}R(y)S^{-1/2}\bigr)\,dx\,dy.
```

If $`L\le2(1-\epsilon)`$ for $`0<\epsilon<1`$, then for every positive definite trace-one matrix $`W`$ of the same size and every $`0<s\le1`$,

```math
\Delta_d\le \frac{(2d)^d}{d!}\epsilon^{-1-1/s}M_s^{d/s},\qquad
M_s=\int\operatorname{tr}(R(x)^{1+s}W^{-s})\,dx,
```

where $`\Delta_d`$ is the supremal translative packing density of the unit $`\ell_1^d`$ ball.

It is enough to consider a periodic packing of balls of radius $`d`$. Let $`\eta`$ be the center density and average over a uniform translation $`z`$ in a period cell. For compactly supported $`f`$,

```math
\mathbb E_z\sum_u f(u)=\eta\int f(u)\,du.
```

At each translation set $`A_u=\bigotimes_iR(u_i)`$, $`T=\sum_u A_u`$, $`E_u=T^{-1/2}A_uT^{-1/2}`$, and $`P_{uv}=\operatorname{tr}(A_uE_v)`$. The operators $`E_v`$ form a pretty-good measurement on the range of $`T`$. The weights are symmetric, nonnegative, and have row sums $`\operatorname{tr}A_u`$.

For each coordinate and threshold $`a`$, put $`C_z=\sum_{u_i\le a}A_u`$ and $`S_a=\int_{x\le a}R(x)\,dx`$. The probability weight crossing the threshold from left to right is $`\operatorname{tr}C_z-\Phi(T,C_z)`$, where $`\Phi(D,C)=\operatorname{tr}(CD^{-1/2}CD^{-1/2})`$. The averaging identity gives $`\mathbb E\operatorname{tr}C_z=\eta\operatorname{tr}S_a`$ and

```math
\mathbb E\Phi(T,C_z)\ge\eta\Phi(S,S_a).
```

For the second inequality, use the variational expression

```math
F_t(D,C)=\max_X\left(2\operatorname{tr}(X^TC)-\operatorname{tr}(X^TDX)-t\operatorname{tr}(X^TXD)\right)
```

and $`\Phi(D,C)=\pi^{-1}\int_0^\infty F_t(D,C)t^{-1/2}\,dt`$. Restricting $`X`$ to act as a fixed matrix in the selected coordinate and as identity in the others makes the three terms average to their counterparts for $`(S,S_a)`$. Maximization and integration prove the inequality. Integrating threshold crossings over $`a`$, adding both orientations, and summing over coordinates yields

```math
\mathbb E_z\sum_{u,v}\|u-v\|_1P_{uv}\le\eta dL.
```

Distinct centers are at distance at least $`2d`$, so the expected correct-match mass satisfies

```math
\mathbb E_z\sum_u\operatorname{tr}(A_uE_u)\ge\eta(1-L/2)\ge\eta\epsilon.
```

For positive semidefinite $`A`$, positive definite $`B`$, and $`0\preceq E\preceq I`$, write $`p=\operatorname{tr}(AE)`$ and $`q=\operatorname{tr}(BE)`$. Expanding in eigenbases of $`A`$ and $`B`$, Cauchy--Schwarz followed by Holder's inequality gives

```math
p^{1+s}\le\operatorname{tr}(A^{1+s}B^{-s})q^s.
```

Apply this with $`A=A_u`$, $`B=W^{\otimes d}`$, and $`E=E_u`$. Sum over $`u`$ and average in $`z`$. The sum of the $`q`$ terms is at most one, while the averaged first factor is $`\eta M_s^d`$. Therefore $`(\eta\epsilon)^{1+s}\le\eta M_s^d`$. Multiplication by the volume of the radius-$`d`$ cross-polytope, $`(2d)^d/d!`$, gives the packing inequality.

## Integer matrices and interval densities

The certificate uses the 512 integer matrices $`V_i`$ of [conditional.py](../replay/conditional.py), with $`S_i=V_iV_i^T`$, $`T=\sum_iS_i`$, $`g=\operatorname{tr}T^2`$, $`p_i=\operatorname{tr}(S_iT)/g`$, and $`\sigma_i=V_i^TTV_i/(gp_i)`$. Factor $`T=CC^T`$ and set $`U_i=C^TV_i/\sqrt g`$, $`D_i=U_iU_i^T`$. Then $`\operatorname{tr}D_i=p_i`$, $`U_i^TU_i=p_i\sigma_i`$, and $`S=\sum_iD_i=(C^TC)^2/g`$ has trace one.

Subdivide each cell $`i`$ into $`n_i`$ equal parts, where $`n_i=2048`$ in each of the two end cells, $`64`$ in the next seven cells at either end, and $`8`$ in all other cells. For part $`l`$ define

```math
c_{il}=A_i((l+1/2)/n_i),\qquad
\ell_{il}=(1-\epsilon)p_i/(n_i c_{il}),
```

where $`A_i(t)=\operatorname{tr}(Y_i(t)(T-Y_i(t)))/g`$ and $`Y_i(t)=\sum_{r<i}S_r+tS_i`$. Lay out consecutive intervals of these lengths and put $`R(x)=D_i/(n_i\ell_{il})`$ on the interval for part $`(i,l)`$. The matrix pair distribution defining $`L`$ selects cells $`i,j`$ with weights $`\operatorname{tr}(S_iS_j)/g`$ and independent uniform parameters within the cells. Its probability of crossing the cut at $`i+t`$ from left to right is $`A_i(t)`$. Concavity of $`A_i`$ makes its mean on a part at most $`c_{il}`$. Integrating over cuts gives

```math
L\le2\sum_{i,l}\ell_{il}c_{il}=2(1-\epsilon).
```

With $`W`$ diagonal and $`W_{jj}=S_{jj}`$, the moment in the packing inequality is

```math
M_s=(1-\epsilon)^{-s}m_s,\qquad
m_s=\sum_i\left(\frac1{n_i}\sum_l c_{il}^s\right)
\operatorname{tr}(W^{-s}U_i\sigma_i^sU_i^T).
```

For $`d=j+2`$, put

```math
\mu=-s^{-1}\log m_s-1-\log b+\log(1-\epsilon).
```

The integer lattice transfer in [the span proof](span-and-packing.md#from-b_h-sets-to-cross-polytope-packings), together with $`(2d)^d/d!\le(2e)^d/\sqrt d`$, gives

```math
j!\frac{G}{(h+1)^j}\ge
\frac{b^d}{2d^{3/2}}\epsilon^{1+1/s}e^{d\mu}.
```

Since $`b^2>2`$, it is enough that

```math
j_0\mu>\frac32\log j_0+(1+1/s)\log(1/\epsilon),\qquad
j_0\mu>\frac32.
```

The second inequality makes the first gap increase with $`j`$ after $`j_0`$.

The included [exact-arithmetic checker](../replay/averaging.py) factors $`T`$ by symmetric elimination, representing the result as $`\sum_r x_rx_r^T/h_r`$ for integer vectors $`x_r`$ and positive integer pivots $`h_r`$. It checks each pivot and the zero final residual, and evaluates $`m_s`$ from

```math
\frac{w_j^{-s}}{g h_j}(V_i^Tx_j)^T\sigma_i^s(V_i^Tx_j),\qquad
w_j=x_j^TTx_j/(g h_j).
```

The exponents $`s`$ are inverse powers of two. Scalar square roots are rounded upward. For a positive semidefinite two-by-two matrix $`D`$, round $`\sqrt{\det D}`$ upward to $`r`$ and $`\sqrt{\operatorname{tr}D+2r}`$ downward to $`q>0`$, then use $`(D+rI)/q`$ as an upper bound on $`\sqrt D`$. Indeed,

```math
(D+rI)^2-(\operatorname{tr}D+2r)D=(r^2-\det D)I.
```

All arithmetic roundings use a $`10^{-18}`$ grid. The checker obtains the following outward bounds on $`u\ge m_s`$ and on the first gap in the sufficient inequality:

| $`1/s`$ | $`10^{18}u`$ | $`j_0`$ | Gap lower bound |
|---:|---:|---:|---:|
| 128 | 983926593763164224 | 250,000 | 3.277 |
| 128 | 983926593763164224 | 280,000 | 47.891 |
| 256 | 991923519816992758 | 1,600,000 | 93.256 |
| 8,192 | 999746397202548158 | 2,500,000,000 | 9,322.265 |

For $`0<u<1`$, the truncated positive series $`\sum_{r=1}^5(1-u)^r/r`$ is a lower bound for $`-\log m_s`$. The rational logarithm upper bounds and the exact certificate are in [averaging.py](../replay/averaging.py). This proves, uniformly for every $`h\ge1`$ and every integer $`B_h`$ set of size $`j+2`$ and span $`G`$,

```math
j!G>b^j(h+1)^j
```

for the four pairs $`(b,j_0)=(2.914214,250000),(2.915,280000),(2.928,1600000),(2.938,2500000000)`$.

The threshold 2,500,000,000 is a finite threshold for the base 2.938. It is not implied by the separate asymptotic statement $`\limsup_d\Delta_d^{1/d}<2/2.938`$ alone; it comes from the rational moment certificate and the explicit absorption estimate above.

## Scope

The packings in this argument are translative or lattice packings, with the same packing notion used on both sides of the simplex comparison. The estimates do not cover arbitrary rotations of the cross-polytope. Exact rational certificates verify the finite arithmetic; the projection, measurement, and volume arguments are analytic. The replay files are not formal proof-checker output.
