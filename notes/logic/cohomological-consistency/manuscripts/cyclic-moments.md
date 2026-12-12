# Unary moments modulo a prime on cyclic groups of arbitrary prime-power order

**Theorem.** Let $`p`$ be a prime, $`a\ge2`$, $`N=p^a`$, $`L=N/p`$, and $`C=\mathbb Z/N`$.
Consider a finite satisfiable instance of subgroup cosets on $`C`$ of
arity at most $`r\ge1`$. For every compatible system of locally legal
tables of arbitrary mass at width

```math
r+6L-4
```

over an abelian group killed by $`p`$, one global measure on the
solutions realizes all unary marginals. This applies in particular
to tables on true projections. See also the
[prime-power lift](cyclic-power.md). We will prove a polynomial identity
which is independent of the arities presenting the solution group.

Translate by a solution so that the solution group $`S\le C^I`$
is linear. It suffices to work over $`\mathbb F_p`$, taking coordinates
in the finite span of the entries. We can assume $`I`$ is nonempty.

## A polynomial identity

Use digits $`x_{ij}`$, $`0\le j<a`$, of weight $`p^j`$ for each $`x_i`$.
Throughout, degree means weighted degree. The polynomials are
functions on unrestricted assignments, reduced to exponents below
$`p`$ in every digit. Reduction does not increase degree. A tester
is a product of powers of digits and its cost is the number of
distinct variables $`i`$ touched. Constants have cost zero. A unary
sum is a sum of functions of individual variables.

We prove the following claim for every subgroup $`S`$ and $`0\le D<N`$.
Every unary sum of degree at most $`D`$ vanishing on $`S`$ is a sum of
products $`HG`$ on the full product, where

```math
\begin{gathered}
H|_S=0,\qquad \deg H\le 2L,\qquad \deg H+\deg G\le D,\\
G\text{ is a tester of cost }\le B_L(D)
                 :=2L+\lfloor D/p\rfloor-1.
\end{gathered} \tag{1}
```

Scalars may be absorbed in $`H`$. A term that is zero may be omitted.

Here is how (1) gives the theorem. Each primitive coset after
translation is an intersection of homogeneous equations with values
in $`C`$, by decomposing the quotient into cyclic groups. Diagonalize
the combined row matrix over $`C`$ by invertible row and column
operations, taking pivots of least valuation. In new linear
coordinates $`y`$ this gives equations $`p^k y_i=0`$, $`0\le k<a`$,
forbidding the first $`a-k`$ digits of $`y_i`$.

Every $`C`$-linear map preserves the bound on degree under
substitution. Indeed the digit of index $`j`$ of a linear form
is the coefficient of $`Z^{p^j}`$ in $`(1+Z)`$ raised to that form
over $`\mathbb F_p[Z]/(Z^N)`$. Each input digit $`u`$ of weight
$`p^l`$ supplies a factor $`(1+Z^{p^l})^{c u}`$ for a suitable
nonnegative integer $`c`$. Rewriting this as
$`(1+((1+Z^{p^l})^c-1))^u`$ shows that a coefficient at $`Z^b`$
has degree at most $`b`$.

Express $`H`$ in $`y`$ and reduce. All its monomials involve a
forbidden digit since the other digits are free. Substitute back
in all factors except one forbidden digit, costing at most
$`\deg H-1`$ variables per term. That digit is a coefficient of
degree at most $`L`$ in the character $`(1+Z)^{p^k y_i}`$ of an
equation, hence of a linear combination of primitive equations.
Write the character minus one as a telescoping sum of row
characters minus one times products of the other row characters,
including their scalar multiples. The distinguished difference
has positive order and vanishes on its row. The remaining
coefficient of degree at most $`L-1`$ costs at most $`L-1`$ variables
per term. This proves that a polynomial of degree $`b\ge1`$
vanishing on $`S`$ is a sum of functions on at most $`r+L+b-2`$
variables each vanishing on a primitive row in its scope.

With $`b\le2L`$ and $`B_L(N-1)=3L-2`$, each product in (1) is
therefore a sum of legal vanishing terms of cost at most
$`r+6L-4`$. Compatible tables at this width give an unambiguous
linear functional on sums of local functions of that cost. Indeed
extend tables by zero and use the tensor basis of constants and
nondefault point indicators. The functional kills the legal
vanishing terms. All unary sums have degree at most $`N-1`$.
Consequently the unary marginals annihilate every linear
relation on unary marginals of solutions, proving realization
by linear duality. The realizing measure has the specified mass
by marginalization.

## A divided power in the lower group

We prove (1) by induction on $`a`$. The low digits have indices
$`0,\ldots,a-2`$. Write $`U\le(\mathbb Z/L)^I`$ for the low projection
of $`S`$. Use lifts $`\tau(u)`$ of all digit values modulo $`p^2`$ with
$`\tau(u)^p=\tau(u)`$, for example the $`p`$th powers of the standard
representatives. Polynomial identities modulo $`p^2`$ on these lifts
can be reduced by $`u^p=u`$ and have unique reduced expressions by
the unit Vandermonde determinant.

For an integer $`z`$ put $`q(z)=(z^p-z)/p\bmod p`$. We use
$`q(z+p e)=q(z)-e`$, $`q(zw)=z q(w)+w q(z)`$ modulo $`p`$.
For a sum the additional terms are products of $`p`$ summands with
at least two distinct indices, with the corresponding multinomial
divided by $`p`$.

Suppose $`1\le b<L`$ and $`P`$ is an integer sum of unary
polynomials of degree at most $`b`$ in lifted low digits such
that $`P\bmod p`$ vanishes on $`U`$. Then

```math
q(P)=Q+\sum HG,\qquad
                      \deg Q\le\min(pb,2L),                    \tag{2}
```

where the products meet (1) at $`D=pb`$ with the improved tester
cost $`2L+b-2`$. All functions here use only the low digits.

First take $`a=2`$, so $`L=p`$ and $`U`$ is an ordinary field
subspace. In this case we obtain $`\deg Q\le p+b-1\le pb`$.
At $`b=1`$, direct expansion has degree at most $`p`$.
For $`2\le b<p`$ write

```math
P=pF+\sum_j P_j g_j
                      \qquad \pmod {p^2},
```

where $`F`$ has degree at most $`b`$, the $`P_j`$ are unary sums of
degrees at most $`1\le b_j<b`$ vanishing modulo $`p`$ on $`U`$,
and $`g_j`$ are constant or unary monomials of degree at most
$`b-b_j`$ with coefficient one.

For this factorization separate homogeneous parts of $`P\bmod p`$
by scaling on $`U`$, using $`b<p`$. A linear relation is retained
with $`g_j=1`$. For a part $`\sum_i c_i u_i^k`$, $`k\ge2`$, the
tensor $`\sum_i c_i u_i\otimes u_i^{k-1}`$ vanishes on $`U\times U`$.
To see this, substitute $`z x+t y`$, $`x,y\in U`$, in the relation and
extract the coefficient of $`z t^{k-1}`$, using that $`k`$ is a unit.
On the spans of the respective unary powers, the kernel of the
tensor product of the two restriction maps is the sum of the
individual kernels tensored with the opposite spaces, by extending
bases. Thus we may express this tensor as a sum with one factor a
relation and the other a unary power. Multiply the slots and lift
coefficients to obtain the factorization, with the error divided by
$`p`$ coefficientwise after reduction.

The correction contributes $`-F`$ to $`q(P)`$. In a mixed term of
$`q(\sum_j P_jg_j)`$ retain one $`P_j\bmod p`$ as $`H`$ and expand
the rest, using at most $`2p-1`$ variables per tester and total
degree at most $`pb`$. In a pure term $`q(P_jg_j)=q(P_j)g_j`$ since
$`g_j`$ is a product of lifted digits. Use induction on $`b`$,
increasing the tester cost by at most one and the total degree by
at most $`b-b_j`$. The new remainder has degree at most
$`p+b_j-1+b-b_j=p+b-1`$, proving (2) in this case.

Now take $`a\ge3`$. Apply (1) for the smaller group of order $`L`$
and subgroup $`U`$. Write, using arbitrary coefficient lifts for
the $`H_j`$ and coefficient one for the testers,

```math
P=pF+\sum_j \widetilde H_j \widetilde G_j
                              \qquad\pmod {p^2}.
```

Here $`F`$ has degree at most $`b`$, $`H_j|_U=0`$, $`d_j=\deg H_j\le2L/p`$,
$`d_j+\deg G_j\le b`$, and $`G_j`$ costs at most
$`2L/p+\lfloor b/p\rfloor-1`$. Again the correction contributes
$`-F`$. In every mixed term combine the $`p`$ factors $`H_j`$ into
one vanishing polynomial of degree at most $`2L`$. The product
of their testers costs at most $`2L+b-p`$, and the total degree
is at most $`pb`$.

For the pure terms put $`\Delta=(p-1)L/p`$. There is a low
polynomial $`Q_j`$ agreeing on $`U`$ with $`q(\widetilde H_j)`$
of degree at most

```math
\min(p d_j,d_j+\Delta).
```

The bound $`p d_j`$ holds on the full product by expansion in
monomials on lifted digits. This suffices if $`d_j\le L/p`$.
Otherwise choose a retraction $`\rho`$ onto $`U`$ by changing to
diagonal coordinates over $`\mathbb Z/L`$, setting the forbidden
digits to zero, and changing back. Every digit of weight $`w`$
after this substitution has field degree at most $`w`$, as proved
above. Its lift is the $`p`$th power of a polynomial lifting that
digit, modulo $`p^2`$. In the expansion the pure terms reduce to
degree at most $`w`$, using $`\tau(u)^p=\tau(u)`$. The mixed terms
are divisible by $`p`$ and have degree at most $`pw\le w+\Delta`$.
When substituting in $`\widetilde H_j`$ only one mixed correction
can contribute modulo $`p^2`$. Thus $`\widetilde H_j\circ\rho`$ has
degree at most $`d_j+\Delta`$ modulo $`p^2`$. All its values are
divisible by $`p`$, hence so are its reduced coefficients. Take

```math
Q_j=-\frac{\widetilde H_j\circ\rho}{p}
                                       \pmod p.
```

This agrees as asserted since $`q(pz)=-z\bmod p`$.

Now split

```math
q(\widetilde H_j\widetilde G_j)
   =\big(q(\widetilde H_j)-Q_j\big)G_j+Q_jG_j .
```

The first product has a vanishing factor of degree at most
$`p d_j\le2L`$, with total degree at most $`pb`$ and the required
tester bound. The second has degree at most
$`\min(pb,b+\Delta)\le\min(pb,2L)`$. This proves (2).

## Filtered projection

Let

```math
A=\prod_{i\in I}\mathbb F_p[C],\qquad
 E=\operatorname{im}(\mathbb F_p[S]\longrightarrow A)
```

by projection to each variable, so $`E`$ is a unital subalgebra.
Use $`Z=[1]-1`$ in each component, where $`[c]`$ denotes point mass
at $`c`$ and the unit is $`[0]`$. Thus $`Z^N=0`$. Set $`X=([x_i])_i`$.
The coefficients of $`X_i`$ at $`Z^b`$ are the binomial functions
$`\binom{x_i}b`$. By expanding
$`\prod_j(1+Z^{p^j})^{x_{ij}}`$ these are products of digit
binomial functions and are triangular in the digit monomials
with invertible diagonal and degree $`b`$. In particular those
through $`D`$ span the unary functions of degree at most $`D`$.

Filter $`A`$ by $`F^k`$ consisting of tuples supported in powers at
least $`k`$ in every component. Choose a linear projection
$`\pi:A\to E`$ preserving this filtration, by extending bases
adapted to the filtration. Set

```math
R=\pi X,\qquad T=X-R .
```

Each coefficient of $`T`$ at $`Z^b`$ is a unary sum of degree at
most $`b`$ vanishing on $`S`$. Its constant coefficient in $`Z`$ is
zero, since $`\pi(1)=1`$. It suffices to prove (1) for these
coefficients through $`D`$. Indeed any unary sum in the claim equals
$`f(X)`$ for some linear form $`f`$ supported through $`D`$, meaning
$`f(F^{D+1})=0`$. Vanishing on $`S`$ gives $`f(E)=0`$, so
$`f(X)=f(T)`$.

Use the integral analogues $`A_{\mathbb Z},E_{\mathbb Z}`$, with
the same monomial bases of the ambient components. Use the point
lift of $`X`$ and any lift $`\widetilde R`$ of $`R`$ in $`E_{\mathbb Z}`$
at each assignment. Put $`\widetilde T=X-\widetilde R`$. Write
$`\Psi`$ for multiplication by $`p`$ on group labels, acting both
integrally and in the field. Define

```math
\delta(Y)=(Y^p-\Psi Y)/p\bmod p
```

for integral inputs. This is integral before reduction by
Frobenius, and maps $`E_{\mathbb Z}`$ to $`E`$ by applying the
operation on a preimage in $`\mathbb Z[S]`$. Changing $`Y`$ by
$`pV`$ changes $`\delta(Y)`$ by $`-\Psi V\bmod p`$.

### The scalar correction

Let $`f`$ be any linear form supported through $`D`$ with $`f(E)=0`$.
We show that $`f(\delta(\widetilde T))`$ is a sum of products as
in (1) with tester cost at most $`B_L(D)-1`$. It is independent
of the chosen lift of $`R`$, since $`pV\in E_{\mathbb Z}`$ implies
$`-\Psi V=\delta(pV)\in E`$. In particular it vanishes on $`S`$,
where we can take $`\widetilde R=X`$.

Let $`\Psi_0`$ denote the integral linear map sending $`Z^b`$ to
$`Z^{pb}`$ for $`b<L`$ and to zero otherwise, reducing to $`\Psi`$.
Choose an integral lift $`\widehat f`$ of $`f`$ supported through
$`D`$. For $`y\in E`$ take any lift $`Y\in A_{\mathbb Z}`$ and put

```math
h_f(y)=\widehat f(\Psi_0Y)/p+f(\delta(Y))
                                               \pmod p .
```

This is integral since $`\Psi E\subseteq E`$, and the lift changes
cancel. It is linear on $`E`$, since the mixed terms of $`\delta`$
under addition are products in $`E`$ and are killed by $`f`$.

In fact $`h_f`$ uses only coefficients through
$`u=\min(L-1,\lceil D/p\rceil)`$. On the kernel of that projection
take $`Y`$ supported at powers above $`u`$. Then the first term is
zero, and each mixed term from $`\delta`$ has degree above $`D`$
in $`Z`$. For a pure term with $`b\ge1`$ we use

```math
\delta(c Z^b)=c b Z^{p(b-1)}\delta(Z)+q(c)\Psi(Z^b).          \tag{3}
```

This follows by factoring a difference of powers. The first
term starts at least at $`p(b-1)+1`$, and it vanishes if $`b=L`$
since $`p\mid L`$. The second term also disappears through $`D`$
for $`b>u`$. Thus $`h_f`$ vanishes on that kernel, as claimed.
Extend it linearly to the ambient space retaining this support.

Choose an integral linear lift $`\widehat\pi`$ preserving the
filtration in the monomial bases and satisfying $`\widehat\pi(1)=1`$,
adjusting one constant-input entry in each row by a multiple
of $`p`$ if needed. Put $`R_0=\widehat\pi X,\ T_0=X-R_0`$ over the
integers. The lift-change rule gives

```math
f(\delta(\widetilde T))=f(\delta(T_0))+h_f(R)
                              -\widehat f(\Psi_0 R_0)/p\pmod p.  \tag{4}
```

Indeed use $`Y=\widetilde R`$ in $`h_f`$, for which $`f(\delta(Y))=0`$.
The last two terms are unary sums of degree at most $`u`$. For
the divided term the row $`\widehat f\Psi_0\widehat\pi`$ is
divisible by $`p`$ entrywise since $`f\Psi\pi=0`$, and supported
through $`\lfloor D/p\rfloor`$.

Expand $`\delta(T_0)`$ separately in every component. Its input
has zero constant coefficient. A surviving mixed term through
$`D`$ is a product of $`p`$ coefficients of $`T`$ whose positive
indices sum to at most $`D`$. Keep a smallest one, of index at
most $`\lfloor D/p\rfloor`$, as a vanishing factor and expand the
others, at cost at most $`p-1`$ and total degree at most $`D`$.
The first term of (3) when visible uses a coefficient of $`T`$
of index $`b\le u`$ as a vanishing factor. It meets the degree
bound since $`b\le p(b-1)+1`$.

It remains to treat $`q(c)`$ where $`1\le b\le\lfloor D/p\rfloor`$
and $`c`$ is the coefficient of $`T_0`$ at $`Z^b`$. This is an integer
combination of ordinary binomial functions $`\binom{x_i}k`$ with
$`k\le b<L`$. We have

```math
c=P+p Q_0\pmod {p^2},\qquad
              \deg Q_0\le b+(p-1)\min(b,L/p),                  \tag{5}
```

where $`P`$ is a sum of unary polynomials of degree at most $`b`$
in lifted low digits. Here $`Q_0`$ may use all digits.

To see (5), extract coefficients through $`b`$ in

```math
(1+Z)^x=\prod_{j=0}^{a-1}
                         \big((1+Z)^{p^j}\big)^{x_j}
```

with $`x_j`$ the standard digits of $`x`$. For $`j\ge1`$ the inner
factor is, modulo $`p^2`$,

```math
1+Z^{p^j}+p\sum_{t=1}^{p-1} c_{jt} Z^{t p^{j-1}} .
```

Indeed the valuation of $`\binom{p^j}{s}`$ for $`0<s<p^j`$ is
$`j-v_p(s)`$ by factoring out $`p^j/s`$ and using that
$`\binom{p^j-1}{s-1}`$ is a unit, as seen by expansion modulo $`p`$.
The leading product yields products of digit binomial functions
of total weight at most $`b`$ with unit denominators and using only
low digits. Replacing standard digits there by their lifts changes
the answer by $`p`$ times terms in which one digit polynomial has
been replaced by a field function on that digit. This increases
degree by at most $`(p-1)p^j`$ for a digit with
$`p^j\le\min(b,L/p)`$.

In a first-order correction from the inner factor, one digit
instead contributes

```math
x_j(1+Z^{p^j})^{x_j-1} Z^{t p^{j-1}}
```

up to a scalar. At index $`m p^j+t p^{j-1}`$ the degree in that
digit is at most $`m+1`$, by the binomial polynomial and the
prefactor, with zero contribution at $`x_j=0`$. Only $`m\le p-2`$
can contribute. Thus excess weight over the index is at most
$`p^j-t p^{j-1}\le(p-1)\min(b,L/p)`$, giving (5).

Since $`c\bmod p`$ is a coefficient of $`T`$, the polynomial
$`P\bmod p`$ vanishes on $`U`$. Apply (2) to $`q(c)=q(P)-Q_0`$.
All products it supplies meet (1) through $`D`$ with cost at most
$`2L+b-2\le B_L(D)-1`$. The remaining polynomial has degree at
most $`\min(pb,2L)`$ by (5). Collect these remainders over all
terms together with the last two terms of (4). The resulting
single polynomial vanishes on $`S`$, since the left side of (4)
and all products already separated vanish there. It has degree
at most $`\min(D,2L)`$ and takes the constant tester. This proves
the assertion for $`f(\delta(\widetilde T))`$.

## Recursion in the degree

Expand $`\delta(\widetilde R)`$ at $`X`$ using
$`\widetilde R=X-\widetilde T`$ and $`\delta(X)=0`$. Multiplying by
$`R=X-T`$ modulo $`p`$, using $`X^p=\Psi X`$ and $`T^p=\Psi T`$, gives

```math
R\delta(\widetilde R)=-\Psi(X)T+
       \sum_{m=2}^{p-1}\frac{X^{p+1-m}T^m}{m(m-1)}
       +\frac{X\Psi(T)}{p-1}+R\delta(-\widetilde T).
```

Indeed for $`1\le m<p`$ the coefficient
$`(-1)^m\binom pm/p`$ reduces to $`-1/m`$. For odd $`p`$ we have
$`\delta(-\widetilde T)=-\delta(\widetilde T)`$, and for $`p=2`$
we have $`\delta(-\widetilde T)=\delta(\widetilde T)+\Psi T`$.
Since the left hand side belongs to $`E`$, applying $`1-\pi`$ yields

```math
T=(1-\pi)\left(
   -(\Psi X-1)T+
   \sum_{m=2}^{p-1}\frac{X^{p+1-m}T^m}{m(m-1)}
   +\frac{X\Psi(T)}{p-1}+R\delta(-\widetilde T)\right).          \tag{6}
```


We prove (1) for the coefficients of $`T`$ through $`D`$ by
induction on $`D`$. For $`D\le2L`$ take the coefficient itself
as $`H`$ and $`G=1`$. For larger $`D`$ use (6). The functionals
obtained by taking coefficients through $`D`$ after $`1-\pi`$
are supported through $`D`$ and annihilate $`E`$.

In the term $`R\delta(\widetilde T)`$ write $`R=\sum_j r_j e_j`$
using a basis of $`E`$ adapted to the filtration. If $`e_j`$ has
order $`k_j`$ in $`Z`$, the scalar $`r_j`$ is a unary sum of degree
at most $`k_j`$ since the corresponding coordinate uses only
coefficients through $`k_j`$. For each functional $`f`$ as above,
$`z\mapsto f(e_jz)`$ annihilates $`E`$ and is supported through
$`D-k_j`$, with zero contribution if $`k_j>D`$. The scalar
correction therefore applies with room for the extra unary
tester from $`r_j`$. Terms involving $`\Psi T`$ have a vanishing
factor which is a coefficient of $`T`$ through $`\lfloor D/p\rfloor`$
and cost at most one further unary tester.

The factor $`\Psi X-1`$ starts at order $`p`$ and costs one unary
tester per coefficient. Thus its product with $`T`$ is covered
by induction since $`B_L(D-p)=B_L(D)-1`$. Finally in a product
with $`m`$ factors of $`T`$, $`2\le m<p`$, keep a factor of smallest
index $`b\le D/m`$. All others together with the point power of
$`X`$ cost at most $`m`$ unary testers. For $`b\le2L`$ take that
factor directly as $`H`$. Otherwise use induction and

```math
B_L(D)-B_L(b)\ge (m-1)\lfloor b/p\rfloor\ge m,
```

since $`L\ge p`$. Throughout, the degrees of all additional
testers are bounded by their indices in the product in $`Z`$,
so the total degree condition is preserved. This completes
the induction on $`D`$, then on $`a`$, proving (1) and the theorem.
$`\square`$
