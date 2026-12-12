# Unary moments over a power of the characteristic

This is an upper bound in the scalar setting of
[the field argument](scalar-moments.md). Write $`F=\mathbb F_Q`$ with
$`Q=p^s`$ and put $`D=s(p-1)`$. For $`e,n\ge1`$ put $`H=\lfloor\log_2 n\rfloor`$
and

```math
U_e(n)=\sum_{j=0}^{H-1}\min(2^j,e)+\min(n-2^H,e).
```


**Theorem.** For satisfiable systems of scalar affine equations over
$`F`$ of arity at most $`r\ge3`$, with compatible tables of arbitrary mass
on true projections and coefficients in an abelian group killed by
$`p^e`$, a global measure realizing the unary marginals exists at width

```math
r+(e-1)(p-1)+U_e(D).                    \tag{1}
```

Here $`U_1(n)=\lceil\log_2 n\rceil`$, and $`U_e(n)\le n-1`$ for all
$`e`$. The bound is exact for nonzero groups when $`e=1`$, and for
$`Q=2`$ with coefficients of exact exponent $`2^e`$ by the
[transfer theorem](pointed-transfer.md).

## Coefficients and polynomial functions

Translate by a solution. Let $`S\subseteq F^I`$ be the linear solution
space, defined by homogeneous linear rows $`\ell(x)=0`$. Take
$`R=(\mathbb Z/p^e\mathbb Z)[T]/(f)`$ with $`f`$ a monic lift of an
irreducible polynomial defining $`F`$ over $`\mathbb F_p`$. Thus $`R`$
is free on $`1,T,\ldots,T^{s-1}`$ over $`\mathbb Z/p^e\mathbb Z`$
and $`R/pR=F`$. Every element nonzero modulo $`p`$ is a unit, since
$`pR`$ is nilpotent. Consequently every nonzero element is a unit
times a power of $`p`$. Write $`R_u=R/p^uR`$ for $`1\le u\le e`$.

For $`x\in F`$ define $`\tau(x)=\widehat x^{Q^e}`$ in $`R`$, using any
lift $`\widehat x`$. Congruence modulo $`p^j`$ for $`j\ge1`$ implies
congruence of $`p`$th powers modulo $`p^{j+1}`$ by binomial expansion.
Hence this lift is well defined and multiplicative, with
$`\tau(x)^Q=\tau(x)`$, and agrees after reduction with the
corresponding lift in every $`R_u`$. Interpolation in the lifted
values works over each of these rings, since distinct values have
unit differences. Thus every function on $`F^I`$ has a unique
polynomial in the $`\tau(x_i)`$ with each exponent at most $`Q-1`$.
Its **support size** for a monomial counts the distinct variables
with positive exponent.

For $`1\le b<Q`$ let $`w(b)`$ be its base-$`p`$ digit sum. If $`y`$ is an
$`F`$-linear form, the expansion of $`\tau(y)^b`$ modulo $`p^{h+1}`$
uses monomials of support size at most

```math
w(b)+h(p-1) .                         \tag{2}
```

Indeed expand
$`(\sum_i\tau(c_i)\tau(x_i))^{bQ^e}`$ for $`y=\sum_i c_ix_i`$.
A multinomial term with exponents $`n_i`$ has coefficient with
$`p`$-valuation $`(\sum_i w(n_i)-w(b))/(p-1)`$ before incorporating
the lifted $`c_i`$, extending $`w`$ to all nonnegative integers.
This follows from
$`v_p(n!)=\sum_{j\ge1}\lfloor n/p^j\rfloor=(n-w(n))/(p-1)`$.
Each positive exponent costs at least one. Reducing exponents
using $`X^Q=X`$ does not increase digit sum. Indeed one can move each
power of $`p`$ in the expansion to the position modulo $`s`$, then
carry cyclically, decreasing the sum by $`p-1`$ at each carry.
For a positive exponent the result stays positive and is at most
$`Q-1`$.

## Certificates indexed by binary trees

For $`1\le k<Q`$, take the $`w(k)`$ summands $`p^j`$ of its digit
expansion as leaves of any full binary tree $`T`$. Thus every
internal node splits a number into two positive summands without
base-$`p`$ carries. Write $`g_u(T)`$ for the largest number of internal
nodes covered by at most $`u`$ paths from the root to leaves. In
particular $`g_0(T)=0`$, and a leaf alone has $`g_u=0`$ for all $`u`$.
For children $`A,B`$ and $`i+j\ge1`$,

```math
1+g_i(A)+g_j(B)\le g_{i+j}(T).              \tag{3}
```


Suppose that $`1\le v\le e`$ and

```math
P(x)=\sum_{i\in I}\lambda_i\tau(x_i)^k
```

vanishes on $`S`$ in $`R_v`$. We claim that on **all** of $`F^I`$, in
$`R_v`$, $`P`$ is a sum of terms

```math
p^h\tau(\ell(x))^b G(x),\quad
    0\le h\lt v,\quad 1\le b\lt Q,\qquad
    w(b)-1+|\mathrm{supp}G|
                    \le h(p-1)+g_{h+1}(T),                   \tag{4}
```

where $`\ell`$ is one defining row and $`G`$ is a scalar times a
monomial in the lifted variables. Here the support of $`G`$ is its
set of variables. Each term thus vanishes on one row and uses at
most $`r+h(p-1)+g_{h+1}(T)`$ variables.

### Leaf case

If $`k=p^j`$, choose a linear retraction $`\eta:F^I\to S`$ by Gaussian
elimination. Each $`x_i-\eta_i(x)`$ is a linear combination of the
rows. Telescope from $`P(x)`$ to $`P(\eta(x))=0`$ by changing one
form at a time by a multiple of a row. For the change from $`y`$ to
$`y+c\ell`$, expand the difference of the $`kQ^e`$th powers of
$`\sum_i\tau(c_i)\tau(x_i)+\tau(c)\tau(\ell)`$ and
$`\sum_i\tau(c_i)\tau(x_i)`$, where $`y=\sum_i c_ix_i`$.
Every surviving term contains a positive power of $`\tau(\ell)`$.
By the same computation as in (2), its exponent digit sum plus
the support size of the other factors is at most $`1+h(p-1)`$
when the multinomial coefficient has valuation $`h`$. This gives
(4), including after reduction of all powers.

### Splitting a relation

Proceed by induction on the tree, simultaneously for all $`v`$.
Split $`k=a+b`$ at the root into subtrees $`A,B`$. Applying the
relation to $`zu+tw`$ for $`u,w\in S`$ and $`z,t\in F`$ gives

```math
\sum_i\lambda_i\tau(u_i)^a\tau(w_i)^b=0
                              \quad\text{in }R_v.              \tag{5}
```

Indeed take the coefficient of $`\tau(z)^a\tau(t)^b`$ by
interpolation. In $`\tau(zu_i+tw_i)^k`$ it is the corresponding
coefficient in $`\tau(z+t)^k`$ times $`\tau(u_i)^a\tau(w_i)^b`$,
by multiplicativity. That scalar coefficient reduces modulo $`p`$
to $`\binom{k}{a}\ne0`$, since the split has no carries, as seen by
expanding in the base-$`p`$ digits. Hence it is a unit.

Let $`L_a:R_v^I\to R_v^S`$ send the $`i`$th basis vector to
$`x\mapsto\tau(x_i)^a`$ restricted to $`S`$, and similarly for $`L_b`$.
By (5) the diagonal tensor with coefficients $`\lambda_i`$ is in
the kernel of $`L_a\otimes L_b`$. It is a sum of pure tensors
$`\alpha\otimes\beta`$ for each of which, for some $`0\le u\le v`$,

```math
L_a\alpha\in p^u R_v^S,\qquad
           L_b\beta\in p^{v-u} R_v^S .                         \tag{6}
```

To see this, diagonalize each map separately by invertible row and
column operations, choosing a nonzero entry of least valuation as
pivot and clearing its row and column. In the resulting bases a
pair of generators maps to a product with factors $`p^i,p^j`$, using
$`v`$ for zero. A coefficient of valuation $`d`$ at this pair must
satisfy $`d+i+j\ge v`$. Absorb that coefficient into the first
generator and take $`u=\min(v,d+i)`$.

Under pointwise multiplication on the unrestricted assignments,
the diagonal tensor maps to $`P`$. Thus it suffices to express as in
(4) each product $`P_A P_B`$ with

```math
P_A=\sum_i\alpha_i\tau(x_i)^a,\qquad
 P_B=\sum_i\beta_i\tau(x_i)^b
```

satisfying (6). For $`u=v`$ or $`u=0`$ use induction on the factor
vanishing on $`S`$ in $`R_v`$, and multiply by the other factor term
by term. The extra support costs one by (3).

### Combining complementary precisions

Suppose $`0<u<v`$. Obtain (4) for $`P_A`$ at precision $`u`$ and lift
all its coefficients arbitrarily to $`R_v`$. Denote the resulting
sum by $`Z_A`$. The product $`Z_A P_B`$ satisfies (4) by the same
one-variable cost. It remains to treat $`(P_A-Z_A)P_B`$.

The difference $`P_A-Z_A`$ is divisible by $`p^u`$ on **all**
assignments. By interpolation its reduced polynomial has every
coefficient divisible by $`p^u`$. For $`u\le h<v`$ every monomial
with coefficient nonzero modulo $`p^{h+1}`$ has support size at most

```math
1+h(p-1)+g_u(A).                       \tag{7}
```

Indeed $`P_A`$ uses only unary terms. In a term of $`Z_A`$ with
factor $`p^m`$, $`m<u`$, expand the row power using (2) at precision
$`h+1-m`$. The support count follows by adding its bound to the
multiplier support in (4) and using $`g_{m+1}(A)\le g_u(A)`$.

For each monomial of this difference let $`h`$ be the valuation
of its nonzero coefficient. Multiply it by the inductive
expression for $`P_B`$ at precision $`v-u`$, which suffices since
$`h\ge u`$. A term from that expression with factor $`p^n`$ vanishes
if $`h+n\ge v`$. Otherwise the cost on the left in (4) for the
product is at most

```math
1+(h+n)(p-1)+g_u(A)+g_{n+1}(B)
                 \le (h+n)(p-1)+g_{h+n+1}(T)
```

by (3). Reducing any powers in the multiplier does not increase
its support. This completes induction.

## Realization

For $`w(k)=n`$, choose a tree complete through depth
$`H=\lfloor\log_2 n\rfloor`$, and split $`n-2^H`$ of its leaves once
more. At each depth at most $`e`$ nodes lie on the selected paths.
Thus $`g_e(T)\le U_e(n)\le U_e(D)`$ by the formula. At width (1)
every relation in (4) with $`v=e`$ therefore pairs to zero with the
given $`R`$-tables. Indeed every summand vanishes on the true
projection on its variables. Compatibility makes the pairing
unambiguous for sums of such functions, by interpolation in the
lifted variables on the unrestricted product and extension of the
tables by zero.

An arbitrary vanishing sum of unary tests splits into these
relations and a zero constant. To see this, expand all tests in
the powers $`0,\ldots,Q-1`$ of the lifted coordinates, evaluate at
$`zx`$ for $`x\in S`$ and all $`z\in F`$, and interpolate in $`\tau(z)`$.
Consequently all vanishing sums pair to zero. This suffices for
a global measure. In detail, the pairings give an $`R`$-linear map
to $`R`$ on the submodule of $`R^S`$ spanned by the unary tests and
the constants, taking $`1`$ to the common mass. By the same
diagonalization as for (6), this submodule is generated by
$`p^{j_i}e_i`$ in a basis $`(e_i)`$ of $`R^S`$. Their images are killed
by $`p^{e-j_i}`$ and therefore divisible by $`p^{j_i}`$. Choose an
image for each $`e_i`$ lifting this prescription. Evaluating the
extended map on point indicators gives the required measure.

For coefficients $`\mathbb Z/p^e\mathbb Z`$ embed the tables in $`R`$
and project the resulting measure to the constant coordinate in the
displayed basis of $`R`$. For arbitrary coefficients killed by $`p^e`$
the entries generate a finite abelian $`p`$-group. Apply the result to
each cyclic factor with its own exponent, using monotonicity of
(1) in $`e`$, and recombine.
