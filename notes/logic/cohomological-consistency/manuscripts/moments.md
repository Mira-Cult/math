# Signed moments on Taylor solution sets

The second question in [PW26 §6](../references.md#pw26) asks for the
moment property of [WP-M, Definition 1.1](../references.md#wp-m) for
Mal'tsev templates. We give a bound for all idempotent Taylor templates.
The requirement is to match the prescribed marginals by one measure on
the set of all solutions. Its total mass may be arbitrary, including zero.

## Statement

Fix integers $`n,r,d\ge1`$ and a field $`K`$. Consider a finite satisfiable
instance with variables $`X`$, nonempty domains $`A_i`$ of size at most $`n`$,
and constraints of arity at most $`r`$. Assume a common coordinatewise
idempotent Taylor operation $`w=(w_i)`$ preserves the constraints. This
means the operations have the same arity and satisfy the same witnessing
[Taylor identities](../README.md#model). Write $`S`$ for the
solution set, $`S_U`$ for its projection onto $`U\subseteq X`$. Tables
$`\lambda_U:S_U\to K`$ through width $`B`$ are given for every $`|U|\le B`$.
They agree under summation along restrictions, including to the empty
set. These are true projections.

**Theorem.** Let $`b`$ be the [permutation-action bound](group-moments.md#statement),
so one may always take

```math
b=d+\max\{d,r+(d+1)(n-1)-2\}.
```

There is a table on $`S`$ inducing $`\lambda_U`$ for all $`|U|\le d`$ provided

```math
B=b+d+d^2(n-1).
```

If the instance has a common Mal'tsev polymorphism, $`B=b+d`$ suffices.
In either case $`b=2d`$ suffices in characteristic zero or greater than $`n`$.

The group input here is proved [separately](group-moments.md).
The algebraic input is [Barto–Kozik–Stanovský, Theorem 1.4(1)](../references.md#bks).
The proof is independent of the connected weakening used for
[decision](taylor-bound.md).

## Identities and coordinate maps

For a function $`F_C`$ on $`S_C`$ write $`\lambda[F_C]`$ for its pairing with
the corresponding table. The criterion is

```math
\sum_C F_C(s_C)=0\quad(s\in S)
 \qquad\Longrightarrow\qquad
 \sum_C\lambda[F_C]=0,\qquad |C|\le d.\qquad\text{(1)}
```

The displayed scopes need not be constraint scopes. If (1) holds, the
pairings define a linear functional on the span of these functions on
$`S`$. Extend it to all functions on $`S`$ and evaluate on point indicators.
The resulting table has the required marginals by testing the indicators
of projected tuples. This is the dual formulation of WP-M §2.

Tighten each domain to $`S_{\{i\}}`$ and each primitive row on $`C`$ to
$`S_C`$. This preserves the solution set and the given polymorphisms.
A coordinate map $`e=(e_i:A_i\to A_i)`$ with $`eS\subseteq S`$ preserves
the tightened rows and is called an endomorphism. Write $`e_C`$ for its
action on $`S_C`$. It is proper if $`eS\ne S`$.

If $`e`$ is idempotent, $`eS`$ is exactly the solution set after restricting
each domain to $`e_i(A_i)`$. Every solution in those domains is fixed by
$`e`$. Moreover the restrictions admit the operations $`e_i\circ w_i`$.
They preserve the rows and retain idempotence and the Taylor identities.
The same holds for Mal'tsev operations and their two identities. Here
$`e^2=e`$ on $`S`$ implies $`e_i^2=e_i`$ on every domain by the full unary
projections. If $`e`$ is proper and idempotent at least one domain shrinks.
Tables push forward by every coordinate endomorphism, commuting with
projections, and through an idempotent they can be viewed on the true
projections of $`eS`$.

Call a scope $`C`$ **essential** in this proof if every endomorphism fixing
$`S_C`$ pointwise is onto $`S`$. For every proper endomorphism and every
essential $`C`$ some $`e_i`$ with $`i\in C`$ is nonbijective. Otherwise $`e_C`$
permutes $`S_C`$, so some power fixes $`S_C`$ pointwise while remaining
proper.

We use the following observation about words of endomorphisms. Every
sufficiently long word of proper endomorphisms gives the same composite
as a word with a proper idempotent factor. Indeed two prefix maps agree
by finiteness, with the factors applied in writing order. The intervening
nonempty product fixes the earlier image pointwise. Replace it by a
positive idempotent power, leaving the whole map unchanged. The power
is proper since the intervening product is non-surjective. This argument
also works for words preserving a specified subset of $`S`$.

## Reduction to essential scopes

We will prove (1) by induction, in each use with a fixed width and a
specified collection of permitted scopes. In the Mal'tsev case all scopes
of size at most $`d`$ are permitted. In the Taylor case we also impose an
upper bound $`D`$ on

```math
\omega(C)=\sum_{i\in C}(|A_i|-1).
```

Within each such assertion induct on the sum of the domain sizes.

Suppose some tables violate (1) for permitted scopes. Pushing through
a proper idempotent makes every such evaluation zero by the inner
induction on its image, since the weights cannot increase. The same is
true of every word containing such a factor. The prefix pushes the tables
forward, and the suffix can be pulled back into the identity on that
image without enlarging the scopes. Consequently we may first push the
tables through a longest word of proper endomorphisms still leaving a
violation for some permitted identity. Such a length exists by the word
observation, allowing the empty word. Denote the resulting tables again
by $`\lambda`$. For every permitted identity $`F=\sum_C F_C`$ and every
proper $`e`$, the sum of pairings of $`F\circ e`$ now vanishes.

Take a violated identity and combine its terms on each scope. Whenever
$`C`$ is inessential take a proper $`e`$ fixing $`S_C`$ pointwise and replace
$`F`$ by $`F-F\circ e`$. The new identity has the same nonzero sum of
pairings, the term on $`C`$ cancels and no new scope appears. We arrive at
a violated identity involving only essential scopes.

Choose one of its scopes $`T`$. For $`a\in S_T`$ let $`S^a=\{s\in S:s_T=a\}`$.
On $`U\cup T`$ keep entries with restriction $`a`$ on $`T`$ and marginalize to
$`U`$. This gives compatible tables on the true projections of $`S^a`$ through
width $`B-|T|`$, with no division by their mass. By summing over $`a`$, some
slice still violates the identity. Pinning $`T`$ by unary singletons
preserves idempotent polymorphisms and the primitive arity bound.

## Mal'tsev case

Use $`B=b+d`$ in the preceding reduction. Let $`m`$ be the common Mal'tsev
operation, so $`m(u,v,v)=m(v,v,u)=u`$. Take $`v\in S^a`$ in a violating slice.
For every $`t\in S^a`$ the coordinate map

```math
e_t(s)=m(s,v,t)
```

preserves $`S`$ and fixes $`S_T`$ pointwise. Essentiality of $`T`$ makes this
a permutation of $`S`$ and hence a permutation at each coordinate.

Let $`H`$ consist of the tuples of permutations of the $`A_i`$ preserving
each tightened primitive row setwise and acting identically at all
$`i\in T`$. These are subgroup constraints of arity at most $`r`$.
Each $`e_t`$ belongs to $`H`$, by finiteness of the rows, and $`e_t(v)=t`$.
Conversely $`h(v)\in S^a`$ for all $`h\in H`$. The map $`t\mapsto e_t`$
is coordinatewise on the slice, so pushes the sliced tables to compatible
tables through width $`b`$ on true projections of $`H`$. Pairing the terms
$`F_C(h_Cv_C)`$ gives exactly the violated sum. This contradicts the
[permutation-action lemma](group-moments.md#statement), completing the
Mal'tsev induction.

## An absorption lemma

An absorbing subalgebra $`R`$ of a finite idempotent algebra $`D`$ is a
nonempty subalgebra with a term $`u`$ sending tuples having at most one
entry outside $`R`$ into $`R`$. Images and inverse images under surjective
homomorphisms preserve absorption, by lifting inputs to the term.

**Lemma.** Suppose $`R\le D\le\prod_i D_i`$, $`R`$ absorbs $`D`$, and their
projections onto each individual coordinate agree. Then the vectors
$`(\mathbf 1_{z_i=b})_{i,b}`$ of points $`z\in R`$ and $`z\in D`$ have the
same linear span over $`K`$.

**Proof.** Otherwise there is an additive identity $`F(z)=\sum_i f_i(z_i)`$
vanishing on $`R`$ but failing on $`D`$. Choose one with as few summands
as possible. In $`F(u(z^1,\ldots,z^\ell))`$ choose inputs from $`D`$ giving a
nonzero value with the least possible number of arguments outside $`R`$.
Such inputs exist by idempotence and at least two lie outside $`R`$ by
absorption. Vary one of these as $`z\in D`$. Subtract the expression with
a second outside argument replaced by a tuple from $`R`$ agreeing with
it at one selected summand's coordinate. Both expressions vanish for
$`z\in R`$ by minimality. Their difference is nonzero at the original
input since the subtracted expression there vanishes. It is additive
in $`z`$, and the selected summand cancels identically. This contradicts
minimality of the number of summands. $`\square`$

## Taylor case

Use the preceding reduction at width $`B_D=b+d+dD`$, inducting first on
$`D`$ and then on the sum of the domain sizes. At $`D=0`$ all terms are
constant on their scopes and (1) follows from compatibility. At $`D>0`$
let $`T,a`$ give a violating slice as above. Its tables are available
through $`B_{D-1}`$.

If no subalgebra of $`S^a`$ has a proper absorbing subalgebra, the finite
idempotent Taylor algebra $`S^a`$ has a Mal'tsev term by
[Barto–Kozik–Stanovský](../references.md#bks). The term is Mal'tsev also on
the unary projections, by surjectivity. It preserves every tightened
row of the slice since these are projections of $`S^a`$. The Mal'tsev
case applies at width $`b+d\le B_{D-1}`$, a contradiction.

Otherwise take a subalgebra $`V\le S^a`$ with a proper absorbing
subalgebra $`W`$, and choose $`s\in W`$, $`v\in V\setminus W`$. Consider
the algebra of maps on $`S`$ generated under pointwise $`w`$ by the identity
and the constant $`s`$. Call this algebra $`P`$. Its elements are the maps
$`z\mapsto t(z,s)`$ for binary terms $`t`$, allowing unused variables. They
are coordinate endomorphisms. Evaluation at $`v`$ maps $`P`$ onto
$`\langle s,v\rangle\le V`$. The preimage $`R_0`$ of
$`W\cap\langle s,v\rangle`$ absorbs $`P`$, contains the constant $`s`$ and
excludes the identity. All its maps are proper. Indeed if
$`t(-,s)\in R_0`$ were a permutation, all its powers would belong to $`R_0`$
by substitution using the constant $`s`$, eventually giving the identity.

Project these maps to their actions on $`S_T`$. The image of $`P`$ is the
algebra generated by the identity and the constant $`a`$. The image of
$`R_0`$ absorbs it, contains the constant, and excludes the identity by
essentiality of $`T`$. By the same powers argument all maps in this image
are nonbijective on $`S_T`$.

Now let $`D'`$ be the algebra of maps on $`S`$ generated by the identity
and **all** constants from $`S^a`$. Each is a coordinate endomorphism
preserving the slice. The projection onto actions on $`S_T`$ has the same
image as for $`P`$. Pull the image of $`R_0`$ back under this projection,
obtaining $`R\le D'`$ that absorbs $`D'`$ and contains every generating
constant. Every member of $`R`$ is a proper global endomorphism, since it
is nonbijective on $`S_T`$.

Evaluate maps $`e\in D'`$ on all columns

```math
(C,u),\qquad C\text{ a displayed scope},\quad u\in(S^a)_C,
```

with output $`e_C(u)`$. This is a homomorphism into a product of algebras
$`(S^a)_C`$. The images of $`R`$ and $`D'`$ have the same individual column
projections by the generating constants. Apply the absorption lemma to
these images. The point-indicator vector of the identity is a linear
combination of those for $`e\in R`$. Thus there are **common** coefficients
$`\alpha_e`$ with

```math
F_C(u)=\sum_{e\in R}\alpha_e F_C(e_C(u))
 \qquad(C\text{ displayed},\ u\in(S^a)_C).
```

Since each $`e`$ preserves the slice, the violating tables can be pushed
through at least one $`e\in R`$ while still violating this same identity.
Repeat to obtain arbitrarily long violating words.

By the word observation we may insert a proper idempotent factor $`f`$
preserving $`S^a`$ into such a word without changing the composite.
For **each** displayed scope $`C`$, essentiality supplies $`i\in C`$ on
which $`f_i`$ is nonbijective on $`A_i`$. Hence
$`|f_i((S^a)_{\{i\}})|<|A_i|`$. Tighten the slice and restrict it to the
images of $`f`$ there. This defines exactly $`fS^a`$ and admits the retracted
Taylor operation as before. Every displayed scope now has weight at most
$`D-1`$. Apply the outer induction at width $`B_{D-1}`$ to the tables pushed
through the prefix and $`f`$, pulling the suffix back into the identity.
This contradicts the violation and proves (1). Taking $`D=d(n-1)`$ proves
the theorem. $`\square`$

## Fixed moduli and surviving supports

For coefficients in any abelian group killed by $`p^e`$, $`e\ge1`$,
use the [additive argument](coefficient-rings.md#additive-version-of-the-moment-argument)
with the subgroup $`H`$ of the [Mal'tsev step](#maltsev-case).
By [the group bound](group-moments.md#statement) we may use $`b=2d`$
for $`p>n`$, and otherwise

```math
b=d+\max\{d,r+d(pL-1)+[1+(p-1)(e-1)]L-2\},
```

where $`L`$ is the largest power of $`p`$ at most $`n/p`$. Use the same
$`B=b+d+d^2(n-1)`$ or $`B=b+d`$ as in the theorem. This improves on
iterating the field bound $`e`$ times as in
[PW-S, Lemma 4.1](../references.md#pw-s). For any fixed modulus greater
than one take the maximum for its prime powers and combine by the
Chinese remainder theorem.

For a Taylor template of [Taylor-template question](../README.md#model), let $`k_0`$
be the [integer decision bound](taylor-bound.md) $`k_I`$ (or $`r`$ in
its direct cases) and $`B`$ any bound just obtained.
At width $`k_0+B`$ every surviving tuple on at most $`B`$ variables extends
to a solution. Indeed slice at the tuple and use decision at $`k_0`$ with
the resulting unary pins. Conversely every restriction of a solution
survives. Hence the same moment conclusion holds for compatible tables
supported on the actual surviving sets at this width, by truncating to
$`B`$. This conclusion concerns any one compatible system on the supports,
independently of the separate witnesses used to compute those supports.

The [Boolean affine example](boolean-moments.md) gives the exact width
$`d+e+1`$ for ternary constraints modulo $`2^e`$. Its lower bound rules
out an integral version at any one finite width, even through unary
marginals.
