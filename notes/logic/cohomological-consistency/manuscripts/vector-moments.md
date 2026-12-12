# A logarithmic degree bound for affine moments

Consider a finite satisfiable system of affine equations over
$`\mathbb F_p`$ on vector variables $`x_i\in V_i`$, with $`V_i`$ finite
dimensional and each primitive row using at most $`r\ge1`$ variables.
The number of scalar coordinates of a variable does not affect the
cost of reading it. Equivalently, one can use affine subspaces as the
constraints. Use any abelian coefficient group killed by $`p`$ and
compatible tables of arbitrary mass on the
[true projections](moments.md#statement). Local legality alone
will suffice. For prime-power coefficients see the
[lifting argument](vector-power.md).

**Theorem.** For $`D\ge1`$ define

```math
C_p=\max\{2/\log 2,p/\log p\}
```

with natural logarithms. A single measure on the solutions realizes
all prescribed unary polynomial moments of total degree at most $`D`$
at width

```math
r+\lfloor C_p\log D\rfloor .                \tag{1}
```

In particular, if every dimension is at most $`n\ge1`$, use
$`D=n(p-1)`$ to realize every unary marginal. The additive term in
(1) is $`O(p\log_p D)`$. For $`p=2`$ and $`n\ge1`$ the lower bound for
[scalar systems on the extension field](scalar-moments.md) is
$`r+\lceil\log_2 n\rceil`$ when $`r\ge3`$ and coefficients are nonzero.
Such systems are a subclass of the vector systems here.

More generally, for moments of degree at most $`D`$ on at most $`d`$
variables, write $`b(1)=0`$ and for $`a\ge2`$ put

```math
b(a)=\min\left\{a-1,\
      \max_{2\le m\le \min(a,p)}
                \big(md+b(\lfloor a/m\rfloor)\big)\right\}.   \tag{2}
```

Then width $`\max\{d,r+b(D)\}`$ suffices. This gives (1) since
for $`d=1`$ induction gives $`b(a)\le C_p\log a`$, using
$`m\le C_p\log m`$ for $`2\le m\le p`$. For full marginals through
size $`d`$ one can use $`D=dn(p-1)`$. For example (2) then gives
$`b(D)=O(dp(1+\log_p(n(p-1))))`$. Indeed follow maximizing choices
until the argument first drops to at most $`d`$, paying at most
$`dp`$ for the last step, at most $`dC_p\log(D/d)`$ for earlier
steps and less than $`d`$ thereafter.

## A projection in the group algebra

Work first over $`\mathbb F_p`$, and translate by a solution so the
solution space $`S`$ is linear. For each set $`U`$ of at most
$`d`$ variables use the ambient vector space
$`W_U=\prod_{i\in U}V_i`$. Include the empty set with its
trivial space. Write

```math
A=\prod_U\mathbb F_p[W_U],\qquad
 E=\operatorname{im}\big(\mathbb F_p[S]\longrightarrow A\big).
```

Here the map is induced by the coordinate projections. The group
algebra of an additive group has point basis $`[y]`$, multiplication
$`[y][z]=[y+z]`$ and unit $`[0]`$. Augmentation is total mass. The
space $`E`$ is a unital subalgebra.

Use a scalar basis of each $`W_U`$ obtained from the bases of its
individual variables. Write $`Z_j=[e_j]-1`$ for its basis vectors
$`e_j`$. Then $`Z_j^p=0`$ and the monomials $`Z^\alpha`$ with individual
exponents below $`p`$ are a basis by triangularity. Indeed

```math
[x_U]=\prod_j (1+Z_j)^{x_{U,j}},
```

using digit representatives. Its coefficient at $`\alpha`$ is
$`\prod_j\binom{x_{U,j}}{\alpha_j}`$. These coefficient functions
through degree $`a`$, meaning $`|\alpha|\le a`$, span exactly the
polynomials of degree at most $`a`$ on the block. This follows from
their leading terms, since $`\alpha_j!`$ is a unit and reducing by
$`X^p=X`$ never raises degree.

Give $`A`$ the descending filtration by monomial degree, taking
$`F^j A`$ to consist of vectors supported in degrees at least $`j`$.
Choose a linear projection $`\pi:A\to E`$ preserving the filtration.
For instance complete an adapted basis of $`E`$ to an adapted basis
of $`A`$, extending bases in successive degrees from the deepest
step up, and use zero on the extra vectors.

On an unrestricted assignment $`x`$ define

```math
X=([x_U])_U,\qquad R=\pi X,\qquad T=X-R .
```

The entries of $`X,R,T`$ are functions of $`x`$. The vector $`R`$ has
mass one in each component, since $`X-1\in F^1 A`$ and $`1\in E`$.
Also $`T`$ vanishes on $`S`$. Its coefficient $`T_{U,\alpha}`$ at
degree $`a=|\alpha|`$ is a sum of polynomial tests each of degree
at most $`a`$ on at most $`d`$ variables, since $`\pi`$ is filtered.
The same holds for $`R_{U,\alpha}`$.

## An identity using division by p

For a mass-one element $`Y`$ in a component define

```math
H(Y)=(\widetilde Y^p-1)/p\pmod p
```

using an integral lift of mass one. For an element $`Z`$ of mass
zero similarly set $`\gamma(Z)=\widetilde Z^p/p\pmod p`$. Both
definitions make sense since $`p`$th powers modulo $`p`$ equal the
mass times the unit. They are independent of the lift by binomial
expansion, since changing by a multiple of $`p`$ changes the
$`p`$th power by a multiple of $`p^2`$. Thus lifts of the right
mass modulo $`p`$ also work. Apply these operations componentwise.
One has $`H(X)=0`$, and $`H(R)\in E`$. Indeed a preimage of $`R`$
in $`\mathbb F_p[S]`$ has mass one, and lifting it there shows
that $`H`$ commutes with all projections.

Use the lift of $`R=X-T`$ to expand $`H(R)`$. Since
$`\binom pj/p=(-1)^{j-1}/j`$ modulo $`p`$ for $`1\le j<p`$, one gets

```math
H(R)=-\sum_{j=1}^{p-1} X^{p-j}T^j/j -\gamma(T).
```

Multiply by $`R=X-T`$. Using $`X^p=1`$ and $`T^p=0`$ gives

```math
R H(R)=-T+\sum_{m=2}^{p-1}\frac{X^{p+1-m}T^m}{m(m-1)}
                    -R\gamma(T).
```

The left side belongs to $`E`$, and $`\pi T=0`$. Consequently

```math
T=(1-\pi)\left(\sum_{m=2}^{p-1}\frac{X^{p+1-m}T^m}{m(m-1)}
                    -R\gamma(T)\right).                       \tag{3}
```


We describe the coefficients on the right through degree $`a`$.
The projection $`1-\pi`$ only uses coefficients through this degree.
In $`X^{p+1-m}T^m`$ the first factor has each coefficient readable
on one block of at most $`d`$ variables, since a power of a point
is a point. The remaining factors contribute $`m`$ coefficients
of $`T`$ of positive degrees with sum at most $`a`$.

For $`\gamma(T)`$ lift the monomial expansion in one component
using the same $`Z_j=[e_j]-1`$ over the integers. There is no
constant term. Expand the $`p`$th power before division. In mixed
terms the multinomial coefficient is divisible by $`p`$, so after
division the product of monomials is computed in the truncated
algebra modulo $`p`$. A surviving mixed contribution thus uses $`p`$
coefficients of $`T`$ of positive degrees with sum at most the
resulting degree. For a pure term from $`Z^\beta`$, each $`Z_j^p`$
over the integers is divisible by $`p`$ because $`[e_j]^p=1`$.
Hence $`(Z^\beta)^p`$ is divisible by $`p^{|\beta|}`$. After division
only $`|\beta|=1`$ can contribute, and its scalar coefficient is
the original coefficient of $`T`$ by Frobenius. Multiplication by
$`R`$ adds just one factor that is a sum of tests on single blocks.

## Induction under pairing

Pair sums of local functions with the tables, extended by zero to
the full products on their scopes. The pairing depends only on
the sum on the unrestricted product, by the unique reduced polynomial
expansion and marginal consistency. We will show that every
coefficient of $`T`$ of degree at most $`a`$, multiplied by an arbitrary
function on $`t`$ further variables, pairs to zero at width

```math
t+r+b(a).                           \tag{4}
```

The tester may overlap any of the variables already used. The
functions in the claim are read by expanding the coefficient
polynomials into monomials, each using at most $`\min(d,a)`$
variables, which fits since $`b(a)\ge\min(d,a)-1`$.

First, $`t+r+a-1`$ always suffices. Each such coefficient vanishes
on $`S`$. Use Gaussian elimination to replace every scalar coordinate
by its expression in free scalar coordinates, in each polynomial
monomial one factor at a time. Each difference is a linear
combination of primitive equations multiplied by at most $`a-1`$
linear factors. Expand those factors to scalar coordinates. Each
term with its tester vanishes on a scope of size at most $`t+r+a-1`$
by row legality. The final polynomial vanishes on all free
assignments, hence is identically zero as a function on the
unrestricted product. This proves the assertion in particular
for $`a=1`$.

For $`a\ge2`$ it remains to justify (4) using the second entry of
the minimum in (2). Apply induction to (3) coefficientwise. For a
term with $`m`$ coefficients of $`T`$, $`2\le m\le p`$, their degrees
are positive with sum at most $`a`$. One has degree at most
$`\lfloor a/m\rfloor`$. After expansion the other $`m-1`$ coefficients
and the extra factor from $`X^{p+1-m}`$ or $`R`$ use at most $`md`$
variables per term. Use them together with the given tester in
the induction hypothesis for the smaller degree bound. The
resulting width is at most (4). Pure contributions from
$`\gamma(T)`$ need just the degree-one case with one additional
block, also within (4). This proves the induction. In particular
the proof only uses division by $`p`$ inside integral group rings,
with no assumption that the given tables lift to integer tables.

For $`a=D`$ and no tester, the result says that the vector of
prescribed tables $`\langle X\rangle`$ agrees through degree $`D`$
with $`\pi\langle X\rangle\in E`$. Choose a preimage in
$`\mathbb F_p[S]`$. Its degree-zero readings give the common
mass, and all the required polynomial moments agree by the
coefficient description. Finally apply the field result in a
basis of the finite span of the entries for arbitrary abelian
coefficients killed by $`p`$.
