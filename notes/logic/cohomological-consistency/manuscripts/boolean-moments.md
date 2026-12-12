# Exact moment width for Boolean affine constraints modulo a power of two

This gives a sharp case of the [moment problem](moments.md#statement).
It uses the affine elimination method of
[WP-M, §2](../references.md#wp-m) and tracks divisibility of the
coefficients before reduction modulo the specified power of two.

Let $`a,d\ge1`$ and $`r\ge3`$. For finite satisfiable scalar Boolean
affine instances with primitive arity at most $`r`$, take a coefficient
group of exact exponent $`2^a`$. The least width at which every
compatible system of tables on true projections has its $`d`$-variable
marginals realized by one global measure is

```math
r+d+a-2 .
```

This holds also at any prescribed mass. Over $`\mathbb Z/2^a\mathbb Z`$
the lower bound even has integral compatible input tables of mass one.

**Upper bound.** More generally, for primitive arity at most $`r\ge1`$ the same
conclusion holds at width $`r+d+a-2`$. For a satisfiable affine system on $`\mathbb F_2^N`$ write $`S`$ for its solutions. Let $`Y`$ be a set of free variables in Gaussian
elimination. Let $`\eta`$ send each bit tuple to the unique solution with the same
free variables, so each $`\eta_i`$ is an affine bit and each bit $`x_i\oplus\eta_i`$
is an XOR of primitive violation bits $`\ell_j`$. An affine relation can be written
as a conjunction of affine equations on the same scope. The row-span assertion
also follows because an affine linear function vanishing on a nonempty affine
solution space is in the span of its defining equations.

For a Boolean monomial $`\prod_{i\in C}x_i`$, $`|C|\le d`$, telescope substituting
$`x_i\mapsto\eta_i`$. Each change is $`x_i-\eta_i`$ times at most $`d-1`$ affine bits.
As integer-valued functions,

```math
x_i-\eta_i=(1-2\eta_i)(x_i\oplus\eta_i),\qquad
 \bigoplus_{j=1}^s\ell_j=\sum_{j=1}^s\ell_j\prod_{h\lt j}(1-2\ell_h).
```

Every change is thus a sum of products of a primitive violation bit, at most $`d-1`$
affine bits, and one sign $`(-1)^\ell`$ of an affine bit. The latter two groups of
factors together have an integer multilinear representative modulo $`2^a`$ of degree
at most $`d+a-2`$. Indeed the sign of an affine bit is $`\pm\prod_{i\in U}(1-2x_i)`$,
and the affine bit itself is half of one minus its sign. A term of degree $`b`$ in
the product before multilinear reduction has a coefficient divisible by
$`2^{b-(d-1)}`$ whenever $`b\ge d-1`$. Reduction $`x_i^2=x_i`$ cannot increase degree.

After expansion the products with a primitive violation bit therefore involve at
most $`r+d+a-2`$ variables. Each vanishes on the true projection of its displayed
scope. Compatible tables on true projections extend by zero to tables on all local
bit strings, so the moment pairing on Boolean polynomials of degree within the
width is unambiguous by the unique multilinear basis (Möbius inversion over the
integers). The telescoping identity shows the pairing on each monomial of degree
at most $`d`$ is unchanged by substituting $`\eta`$. Extend the induced functional on
monomials of degree at most $`d+a-1`$ in the free bits to the whole free-bit
function module by assigning zero to all higher monomials. This is possible since
$`r+d+a-2\ge d+a-1`$. Apply this functional to point indicators and push the
resulting table through the free-variable parametrization of $`S`$. It realizes all
prescribed marginals since the substituted monomials have degree at most $`d+a-1`$
by the same divisibility argument, and local indicators are combinations of these
monomials.

**Lower bound.** The [transfer theorem](pointed-transfer.md#consequences)
applies at $`p=2`$, using the integer tables of mass $`2^{a-1}`$ on
an inconsistent system from [the pointed construction](pointed-scalar.md).
This proves the stated sharpness.

**Smaller ternary example.** When $`r=3`$ and coefficients are
$`\mathbb Z/2^a\mathbb Z`$, one can exhibit the obstruction directly.
Let $`m=a+1`$ and take variables $`x_u`$ for $`u\in\mathbb F_2^m`$
satisfying every ternary equation $`x_u+x_v=x_{u+v}`$. Solutions are indexed by
$`z\in\mathbb F_2^m`$ with $`x_u=u\cdot z`$. Start with the rational measure $`2^a`$
times the uniform distribution on $`z`$, plus $`(1-2^a)\delta_0`$. All marginals
through width $`a`$ are integral. A marginal of size $`a+1`$ is integral as well
whenever its forms are dependent, since the image dimension is then at most $`a`$.
For an independent $`(a+1)`$-set its projection is the full cube, each entry is a
half-integer, and every proper marginal is integral. Add
$`\tfrac12\bigotimes_{i=1}^{a+1}(\delta_1-\delta_0)`$ separately to each such top
table. These corrections have all proper marginals zero, so this gives compatible
integral tables through $`a+1`$.

No global measure modulo $`2^a`$ agrees with even their unary marginals. The
required sum of the weights of $`x_u=1`$ over all $`u\ne0`$ is $`(2^m-1)2^{a-1}`$,
nonzero modulo $`2^a`$. Each actual solution contributes either zero or $`2^{m-1}`$,
both zero modulo $`2^a`$.

For larger $`d`$, add $`d-1`$ independent free bits, use the zero table on contexts
omitting a free bit, and on contexts containing all of them use the preceding
tables on the other variables tensored with the product of $`\delta_1-\delta_0`$ on
those free bits. This is compatible through $`a+d`$ and has mass zero. Add the
marginals of a true point to make mass one. A global realization through $`d`$
would, after subtracting that point and filtering to every free bit being one,
give the impossible unary realization above.

There is consequently no finite width for integral realization, even
with $`d=1`$ on this fixed Boolean template. For any proposed width, take
$`a`$ at least that large and restrict the integral tables above to that
width. An integral realizing measure would reduce to one modulo $`2^a`$.

The example concerns simultaneous representation of prescribed tables. Every local
tuple in a true projection has a separate witness given by a genuine solution.
