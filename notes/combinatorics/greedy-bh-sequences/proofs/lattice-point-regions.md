# Lattice-point regions and boundary conventions

For a bounded region $`X\subset\mathbb R^m`$, let

```math
L_X(h)=|hX\cap\mathbb Z^m|.
```

O'Bryant asked for lattice-point interpretations of the fourth and fifth terms. The answer depends on boundary conventions.

## Half-open regions for the fourth and fifth terms

Let $`H=h+1`$, $`B=h^2+h+1`$, $`C=\gamma_4(h)`$, and let

```math
D=d_4C+d_3B+d_2H+d_1
```

be the fifth-term expression from the [exact fifth-term note](../../greedy-bh-fifth-term/README.md), formally evaluated at every order. It equals $`\gamma_5(h)`$ for all $`h\ge2`$ except at $`h=4`$, where $`D=172`$ but $`\gamma_5(4)=153`$.

Define

```math
Y=((0,1]\times[0,1])\cup\{(0,0)\},
```

and

```math
Z=([0,1/2)\times[0,1]^2)\cup(\{1/2\}\times\{0\}\times[0,1]).
```

Direct coordinate counting gives

```math
L_Y(h)=hH+1=B,\qquad
L_Z(h)=\left\lceil\frac h2\right\rceil H^2+\mathbf1_{2\mid h}H=C.
```

The edge added to $`Z`$ contributes exactly when $`h`$ is even. The formula for $`C`$ in the fifth-term note follows by expanding this expression.

To realize the four digits, take the rational intervals

```math
A=(0,1/2],\quad J=(1/6,1/3],\quad
U=[0,1/6]\cup(1/3,1/2),\quad
V=(1/2,4/3),\quad W=(0,2/3).
```

Their one-dimensional lattice counts satisfy

```math
d_4=L_A+L_J,\qquad d_2=L_J,\qquad
d_3+d_2=L_U,\qquad
d_1=1+L_V-\mathbf1_{2\mid h}L_W.
```

For example,

```math
L_J=\left\lfloor\frac h3\right\rfloor-\left\lfloor\frac h6\right\rfloor,
\qquad
L_V=\left\lceil\frac{4h}3\right\rceil-1-\left\lfloor\frac h2\right\rfloor.
```

The identities follow by substituting $`h=6t+r`$ into the six digit rows. Now form the disjoint union

```math
\begin{gathered}
A\times Z,\qquad
J\times\bigl(Z\setminus(\{0\}\times(0,1]^2)\bigr),\\
(U\times Y)\setminus(\{0\}\times\{1/2\}\times W),\qquad
V,\qquad \{0\}.
\end{gathered}
```

Pad lower-dimensional pieces by zero coordinates and translate the pieces apart by distinct integer amounts in the first coordinate. These translations do not change their lattice counts. The removed sets are contained in the products from which they are removed. The total count is

```math
L_A C+L_J(C-h^2)+L_U B-\mathbf1_{2\mid h}L_W+L_V+1=D.
```

Thus a finite union of half-open rational boxes realizes $`\gamma_4`$ exactly and realizes the eventual fifth-term formula except for the single order-four value. No finite Boolean combination of bounded rational polytopes can count the exact $`\gamma_5`$ at every $`h\ge2`$. Each such count is quasipolynomial by inclusion-exclusion and Ehrhart theory. If it agreed eventually with $`D`$, polynomial identity on every common residue class would force agreement at $`h=4`$, contrary to the exception.

## An obstruction for closed polytopes

Neither $`\gamma_4`$ nor $`\gamma_5`$ eventually equals the lattice-point count of a closed rational polytope in its quasipolynomial degree. The same obstruction applies to finite unions of closed rational polytopes in that dimension.

Let $`X`$ be such a union in $`\mathbb R^d`$. Refine a rational triangulation so it respects all polytopes. Let $`b_r`$ be the coefficient of $`h^{d-1}`$ in its lattice-count quasipolynomial on residue $`r`$, with a modulus divisible by all vertex denominators. Then

```math
b_r+b_{-r}\le2b_0.
```

To prove this, let $`m_F\in\{0,1,2\}`$ be the number of top-dimensional simplices incident to each triangulation facet $`F`$. Up to an $`O(h^{d-2})`$ contribution from lower-dimensional faces,

```math
L_X(h)=\sum_{\dim S=d}L_S(h)
+\sum_{\dim F=d-1}(1-m_F)L_F(h)+O(h^{d-2}).
```

For a facet, its degree-$`d-1`$ coefficient $`c_F(r)`$ is its relative lattice volume if its dilated affine span meets the lattice, and zero otherwise. This condition is invariant under negating the dilation parameter, and the volume coefficient on class $`r`$ is at most its value on class zero. Ehrhart–Macdonald reciprocity gives, for each top simplex, that its degree-$`d-1`$ coefficient on $`r`$ plus that on $`-r`$ is the sum of its facet coefficients on $`r`$. Summing over top simplices yields

```math
b_r+b_{-r}=\sum_F(2-m_F)c_F(r)
\le\sum_F(2-m_F)c_F(0)=2b_0.
```

The coefficient of $`h^2`$ in $`\gamma_4`$ is $`1`$ for even $`h`$ and $`3/2`$ for odd $`h`$. With $`r=1`$, the inequality would require $`3\le2`$. For $`\gamma_5`$, the coefficient of $`h^3`$ is $`5/6`$ at $`h\equiv0\pmod6`$ and $`7/6`$ at $`h\equiv3\pmod6`$. With $`r=3`$, it would require $`7/3\le5/3`$. Both are impossible. Refining a period does not change the contradiction.

The argument also rules out a single rational polytope in a larger ambient space. Its dimension must equal the degree of the quasipolynomial by evaluating at multiples of its vertex denominators. Its affine span must contain a lattice point; translating by that point and choosing a basis for the lattice in the direction space reduces to the full-dimensional case.

## Scope

The half-open constructions permit degenerate faces, specified open or closed endpoints, finite unions, and set differences. The obstruction concerns closed convex polytopes and their finite unions. It does not rule out all lattice-point descriptions with other boundary conventions. The reciprocity input is Beck and Ehrenborg, Corollary 1.2 and equation (1.3).
