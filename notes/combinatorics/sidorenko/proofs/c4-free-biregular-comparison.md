# A four-cycle comparison for square-free biregular hosts

Let $`H=K_{5,5}\setminus C_{10}`$ be the graph of
$`H_0`$, labelled with edges $`a_i b_j`$ when
$`j-i\in\{-1,0,1\}\pmod5`$. A finite binary rectangular host
$`B`$ has $`n_X`$ rows and $`n_Y`$ columns. Let its row and column
degrees be $`d`$ and $`e`$, respectively, so
$`E=n_Xd=n_Ye>0`$ and $`p=E/(n_Xn_Y)`$. Put $`W=B/p`$, with the
uniform probability law on each side.

**Proposition.** If $`B`$ is biregular and has no four-cycle, then

```math
t(H,W)\ge t(C_4,W)^5.
\qquad\text{(1)}
```

Consequently $`t(H,B)\ge p^{15}`$. This strengthens the
Sidorenko conclusion for this host class. It does not settle
the unrestricted inequality for $`H_0`$. The Sidorenko conclusion for
square-free biregular incidence hosts is included in [PW26a,
Theorem 3, item 6]; (1) is a stronger comparison.

## Compatibility transfer

Let $`\mathcal E`$ be the set of host edges. For $`s=(x,y)`$ and
$`t=(x',y')`$ in $`\mathcal E`$, let

```math
C_{s,t}=B(x,y')B(x',y).
```

This is a symmetric $`0,1`$ matrix with a loop at each state.
Let $`M`$ be the $`(n_X+n_Y)\times E`$ unsigned vertex-edge
incidence matrix of the host. Since two distinct disjoint host
edges are compatible exactly when they form a four-cycle,
the four-cycle-free hypothesis gives

```math
C=M^{\mathsf T}M-I_E.
\qquad\text{(2)}
```

Indeed coincident edges and edges sharing one endpoint are
compatible, while disjoint edges are not. The matrix $`C`$ is
$`D`$-regular with $`D=d+e-1`$.

The probability law $`\pi`$ on rung states induced by $`W`$ is
uniform on $`\mathcal E`$. Its transfer operator is

```math
T=\frac{1}{Ep^2}C.
```

The cyclic five-rung formula and the square formula give

```math
t(H,W)=\mathrm{tr}T^5,\qquad
 t(C_4,W)=\langle\mathbf1,T\mathbf1\rangle_\pi
         =\frac{D}{Ep^2}.
```

Thus (1) is equivalent to

```math
\mathrm{tr}C^5\ge D^5.
\qquad\text{(3)}
```

## Fifth spectral moment

Interchange sides so that $`d\ge e`$. If $`e=1`$, the host is a
disjoint union of row stars. Each block of $`C`$ is the all-ones
matrix of order $`d`$, so
$`\mathrm{tr}C^5=(E/d)d^5\ge d^5=D^5`$.

Assume $`d\ge e\ge2`$ and put $`k=n_X=E/d`$. Let $`B`$ also denote
the $`n_X\times n_Y`$ biadjacency matrix, with singular values
$`\sigma_1,\ldots,\sigma_k`$. Biregularity gives
$`\sigma_1=\sqrt{de}`$. The nonzero eigenvalues of

```math
MM^{\mathsf T}=
 \begin{pmatrix}dI&B\\ B^{\mathsf T}&eI\end{pmatrix}
```

include, for each $`i=1,\ldots,k`$,

```math
\lambda_i^+
 =\frac{d+e+\sqrt{(d-e)^2+4\sigma_i^2}}2\ge d.
```

For $`i=1`$, this equals $`d+e`$. Hence $`C`$ has a Perron
eigenvalue $`D=d+e-1`$ and at least $`k-1`$ further positive
eigenvalues at least $`d-1`$. Equation (2) also shows that every
negative eigenvalue is at least $`-1`$; there are at most
$`E-k=(d-1)k`$ negative eigenvalues.

If $`d\ge3`$, then $`k\ge2`$ because every column has at least
two neighbors. Therefore

```math
(k-1)(d-1)^5\ge (d-1)k.
```

The positive fifth powers outside the selected Perron eigenvalue
dominate every possible negative fifth power, proving (3).

The remaining case is $`d=e=2`$. The four-cycle-free condition
implies $`k\ge3`$. Now $`E=2k`$,
$`\sum_i\sigma_i^2=2k`$, $`\sigma_1=2`$, and each
$`\sigma_i\le2`$. Thus

```math
\sum_{i=2}^k\sigma_i\ge
 \frac{\sum_{i=2}^k\sigma_i^2}{2}=k-2.
```

The $`k-1`$ positive eigenvalues of $`C`$ coming from
$`\lambda_i^+=2+\sigma_i`$, $`i\ge2`$, have fifth powers
summing to at least

```math
\sum_{i=2}^k(1+\sigma_i)^5
 \ge(k-1)+5(k-2)=6k-11\ge k.
```

There are at most $`E-k=k`$ negative eigenvalues, each of
magnitude at most one. This proves (3) and the proposition.

Finally $`t(H,B)=p^{15}t(H,W)`$ and
$`t(C_4,W)\ge1`$ by the usual four-cycle
Cauchy--Schwarz inequality, giving the stated Sidorenko
consequence.
