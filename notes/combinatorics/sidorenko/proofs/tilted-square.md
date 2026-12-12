# Weighted row pairs and a power of the kernel

Use $`H_0`$ with the labelling and
probability laws $`\mu,\nu`$ of the
[two-square argument](two-square-entropy.md). A kernel $`G\ge0`$
is viewed as an integral operator from column functions to row functions.

**Proposition.** For every nonnegative measurable rectangular kernel
$`G`$ with finite third moment,

```math
\left(\mathbb E_{u,v}
     \Big(\int G(u,y)G(v,y)\,d\nu(y)\Big)^{5/2}\right)^4
 \le t(H,G)\left(\int\|G(\cdot,y)\|_{5/3}\,d\nu(y)\right)^5,
\qquad\text{(1)}
```

```math
\big\|G^{15/17}\big\|_{L^{17/12}(\nu)\to L^{17/5}(\mu)}^{17}
 \le t(H,G).
\qquad\text{(2)}
```

Powers of kernels here are pointwise. In (1) the notation $`u,v`$
means two independent rows. Both bounds hold with the sides reversed.

For finite probability spaces with positive atom masses, start
with strictly positive $`G`$. We prove a common inequality using any
positive kernel $`F`$. Set

```math
\begin{gathered}
P(u,v)=\int F(u,y)F(v,y)\,d\nu(y),\quad
 L=\mathbb E_{u,v}P(u,v)^{5/2},\\
 M(y)=\int F(u,y)^{20/3}G(u,y)^{-5}\,d\mu(u),\quad
 D_0=\mathbb E_y M(y)^{3/5}.
\end{gathered}
```

We claim

```math
L^4\le t(H,G)\,D_0^5 .
\qquad\text{(3)}
```

## Changing the square law

Sample a row pair $`(U,V)`$ with density $`P^{5/2}/L`$.
Given the pair, sample two columns $`Y,Z`$ independently with
density $`F(U,y)F(V,y)/P(U,V)`$.
Use the relative entropy notation of the two-square argument,
so $`R,d,h,r,b`$ are the relative entropies of the square, row
pair, column pair, edge, and one column, respectively.
Write $`c=D(Y\mid U,V)`$, $`J_F=\mathbb E\log F(U,Y)`$,
$`J_G=\mathbb E\log G(U,Y)`$. Then

```math
R=d+2c,\qquad d=\tfrac52\mathbb E\log P(U,V)-\log L,\qquad
 c=2J_F-\mathbb E\log P(U,V).
\qquad\text{(4)}
```

Use exactly the two-copy gluing and conditional sampling of the
two-square argument. Every edge of the resulting tuple has the
present square edge law, and its relative entropy satisfies

```math
K\le 5R-d-3r-2b .
\qquad\text{(5)}
```

Here the rows need not be conditionally independent given the columns.
In the proof there the identity $`D(U,Y,Z)=(R+h)/2`$ is replaced by
the upper bound $`D(U,Y,Z)\le(R+h)/2`$, by row symmetry and the
conditional relative entropy inequality. This is sufficient since
the two terms $`D(U\mid Y_1,Y_2)`$ and $`D(Y_3\mid U,Y_0)`$
are both being bounded from above. The base entropy in (3) there
is unchanged since the columns are conditionally independent.

Jensen on the edge law conditional on the column gives

```math
r-b\ge\tfrac{20}3 J_F-5J_G-\mathbb E\log M(Y).
```

Jensen on the column law gives
$`b\ge(3/5)\mathbb E\log M(Y)-\log D_0`$.
Combining the first inequality three times with the second five
times gives $`3r+2b\ge20J_F-15J_G-5\log D_0`$.
Thus by (4)–(5),

```math
\log t(H,G)\ge15J_G-K
 \ge20J_F-4d-10c-5\log D_0=4\log L-5\log D_0 .
```

This proves (3), and setting $`F=G`$ gives (1).

## Extracting the operator norm

Let $`f>0`$ be a row function of $`L^{5/3}`$ norm one.
Hölder on the two rows gives

```math
\left(\int\Big(\int f(u)F(u,y)\,d\mu(u)\Big)^2d\nu(y)\right)^{5/2}
 =\big(\mathbb E_{u,v} f(u)f(v)P(u,v)\big)^{5/2}\le L .
```

For arbitrary positive $`a(y)`$, impose $`M(y)^{3/20}=a(y)`$.
Maximizing the inner linear form in $`F(\cdot,y)`$ separately
for each $`y`$ gives by Hölder equality

```math
a(y)\,k(y),\qquad
 k(y)=\left(\int f(u)^{20/17}G(u,y)^{15/17}
                     \,d\mu(u)\right)^{17/20}.
```

Indeed the constraint fixes the $`L^{20/3}`$ norm of
$`F(\cdot,y)G(\cdot,y)^{-3/4}`$. Now $`D_0=\int a^4`$.
With $`\int a^4=1`$ the maximum of $`\int a^2 k^2`$ is
$`\|k\|_4^2`$. Hence (3) gives $`t(H,G)\ge\|k\|_4^{20}`$,
which is the seventeenth power of the $`L^{17/5}`$ norm of
the image of $`f^{20/17}`$ under the adjoint of $`G^{15/17}`$.
The functions $`f^{20/17}`$ range over the positive $`L^{17/12}`$
unit sphere. Taking the supremum gives (2) by positivity and duality.

## Consequences and limits

Writing $`p=\mathbb E G`$ and $`m=\mathbb E G^3`$, the last factor
in (1) is at most $`(\mathbb E G^{5/3})^3\le p^2m`$.
If $`G`$ has both degrees one, $`\mathbb E P=1`$ for $`F=G`$.
Then $`L^4\ge(\mathbb E P^2)^6=t(C_4,G)^6`$ by Hölder, so (1)
strengthens the two-square bound in this case.
Inequality (2) implies the [operator entropy bound](star-entropy.md)
directly. In the bilinear form for $`G`$ take nonnegative
$`L^{3/2}`$ unit functions $`f,g`$. Write

```math
G f g=\big(G^{15/17} f^{18/17}g^{18/17}\big)^{17/18}
        (G^3)^{1/18}.
```

Hölder and (2) bound the integral by
$`t(H,G)^{1/18}m^{1/18}`$.

Zero entries on finite spaces follow by continuity in (1) and (2).
For measurable kernels take finite product partition approximants
converging in $`L^3`$. The right side of (1) converges by Hölder
at each vertex and convergence in $`L^{5/3}`$. Its left side
converges since $`\|P\|_{L^3(\mu^2)}\le\|F\|_3^2`$
by Minkowski and Hölder, with the corresponding bilinear bound
for differences. In (2), the operator norm is bounded by the
$`L^{17/5}`$ kernel norm by Hölder, and the pointwise powers converge
in $`L^{17/5}`$ by the $`15/17`$-Hölder continuity of the power map.
This proves the proposition.

## Dependencies

The weighted gluing builds on the [two-square entropy argument](two-square-entropy.md).
