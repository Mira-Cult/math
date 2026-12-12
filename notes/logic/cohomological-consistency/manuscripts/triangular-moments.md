# Mixed moments for one middle translation below two scalar top factors

Use the setup of the [lifted charts](lifted-charts.md),
with $`q=p^2`$ and $`p\ge5`$.
At each block the top is a cyclic group of order $`q`$ or an elementary
group of rank at most two. The next label is a field element or
absent. Assume a solution exists and center coordinates there. Thus
the projected rows $`R_C`$ are subgroups, the extended rows are
$`B_C u=s_C(x_C)`$, and the additive defect of $`s_C`$ on $`R_C`$ is $`B_C f`$ for the
fixed unary correction cochains $`f_i`$. Here each $`B_C`$ is a field
matrix and each row uses at most $`r`$ blocks. Let $`T`$ be the full
solution set of these two levels.

**Claim.** For $`d\ge p`$, compatible integer or $`p`$-adic tables of arbitrary
common mass on locally legal tuples through

```math
O(pd(r+p))
```

admit a single field measure on $`T`$ realizing all their reductions
modulo $`p`$ through $`d`$ blocks. The constant is absolute. Quotient levels
of lower cardinality can be padded with trivial readings.

We use the [projection argument for abelian moments](abelian-moments.md)
with a single weighted order that also controls marker costs. This avoids an extra factor $`p`$ for the third digit.
Write $`O`$ for the $`p`$-adic integers and $`k`$ for the residue field.
In expectations all statements remain true under additional
conditioning at the cost of its extra blocks, including conditioning
by arbitrary functions summed over many scopes. As usual this
follows by handling each summand separately. Write

```math
C(b)=r+b+br/p .
```

All widths below are rounded up and constants in $`O`$-estimates can
be enlarged.

## Reading coordinates

Lift each cyclic variable to order $`p^3`$, retaining the whole preimage
of its constraints. Push the tables by arbitrary individual lifts.
Write $`S`$ for the lifted top subgroup admitting a global middle
solution, and $`S_0`$ for the lifted top subgroup before the middle
relations. By the section argument of [the lifted charts](lifted-charts.md), after replacing
$`u_i`$ by $`u'_i=u_i-Q_i(\tilde x_i)`$, with $`Q_i`$ arbitrary unary
functions given there, the middle equations have the form

```math
B_C u'=H_C(\tilde x_C).
```

The components of $`H_C`$ have weight at most $`2p`$ in the readings
listed next. Each linear cancellation $`\lambda B=0`$ yields an
additive field character $`\lambda H`$ on $`S_0`$, and $`S`$ is their common
kernel.

Use the marker product $`M`$ comprising any needed readings from
[the lifted charts](lifted-charts.md), including all ambient lower digits. These are
characters on the individual lifted top rows with the following
target groups and digit costs.

* Type 1 comprises all individual low field coordinates of weight 1.
* Type 2 comprises field characters of weight $`p`$.
* Type 3 comprises cyclic characters of order dividing $`q`$. Give
  their digits weights $`1,p`$. Their first digits are fixed linear
  combinations of the individual low digits on the corresponding
  rows. Include the reductions of all ambient cyclic coordinates.

On $`S`$ these readings are group homomorphisms. On the input tables
choose any extensions from the individual row, computing the
first digit of type 3 by its low linear combination. Each marker
monomial of weight $`b`$ therefore has observation cost at most
$`b+br/p`$ by linear expansion. This convention applies also when
the low digit is read as a field function. Teichmüller lifts can
be expanded at precision two with an extra cost $`O(p)`$ as below.
Actual primary letters are the lifted top variables. Their digits
have weights 1,$`p`$,$`q`$ in order.

## Low polynomial facts

We need two forms of low descent. In these statements a polynomial
is expanded in digit coordinates reduced to exponents below $`p`$,
using Teichmüller representatives at positive precision. For
$`b\ge q`$ the following use width $`O(C(b))`$.

1. Field polynomials of weight at most $`b`$ in all marker and primary
   digits pair to zero if they vanish on $`S`$.
2. An $`O`$-polynomial $`P`$ modulo $`p^2`$ of weight at most $`b`$ using only
   marker digits, vanishing modulo $`p`$ on $`S`$, has on $`S`$ a quotient
   $`P/p\bmod p`$ represented by a marker polynomial $`Q`$ of weight
   $`O(b)`$. In expectations $`P\equiv pQ\bmod p^2`$.

For the first assertion restricted to markers only, this is the
conditional descent lemma of [the lifted charts](lifted-charts.md) with parameter
$`\lceil b/p\rceil`$. We record details of the extensions to the
other assertions. If a field reading $`L`$ of cost a pairs to zero
against all compatible $`O`$-systems through width $`w`$, then in
expectations an integral lift is replaceable by $`p`$ times a sum
of observations on $`w`$ blocks. Indeed the module of the table
systems is the kernel of homogeneous linear equations over $`O`$ with
torsion-free target. It is a direct summand in the ambient table
module. Divide the pairing by $`p`$ and extend to that ambient module.
One can activate $`j`$ distinct copies, at total cost $`jw`$, under further
conditioning. For instance $`L^p`$ integrates to zero modulo $`p^2`$ for
integral lifts using width $`2w+(p-2)a`$. This works for sums of
lifts as well.

For assertion 2 use independent coordinates on $`S`$ as in conditional
descent, choosing the additive ones first and then the independent
second digits. Both directions of the substitutions for marker
digits are field polynomials preserving weights. In particular a
coordinate of weight $`p`$ has a substitution of weight at most $`p`$.
Lift these substitutions to Teichmüller representatives modulo
$`p^2`$ by taking the $`p`$th power of an integral lift. It differs from
the integral lift by $`p`$ times a polynomial through weight $`p^2`$,
after reducing on Teichmüller representatives. For each individual
marker digit the difference between its original Teichmüller
reading and its substituted Teichmüller reading is zero in
expectations modulo $`p^2`$. Indeed the two field readings coincide
on $`S`$. Their difference has field weight at most $`p`$ and cost at most
$`r+p`$. In the difference of their lifted $`p`$th powers write the
first base as the second plus this difference. All mixed terms
contain a factor $`p`$ and this difference, so are killed by one
activation. The pure power of the difference is killed by two.
The cost is $`O(C(q))`$. Thus substitution is legal one factor at
a time. After expansion there is at most one correction term
in any surviving monomial, so the total weight increases by at
most $`q`$. Substituting and reducing $`P`$ gives a polynomial divisible
coefficientwise by $`p`$ by interpolation on the independent digits.
Divide by $`p`$ and express the resulting field polynomial in original
markers. This gives $`Q`$ and the asserted expectation congruence.
Here and below all polynomial reductions have unique coefficients
by the unit Vandermonde determinant. To expand a lifted linear
combination of low readings modulo $`p^2`$ use its $`p`$th power, so at
most one correction of extra weight at most $`p`$ occurs.

To adjoin third digits, we first justify a character replacement.
Any sum $`L`$ of lifted-row characters to $`C_{p^3}`$ vanishing on $`S`$
pairs to zero modulo $`p^3`$ using width $`O(C(q))`$. On $`S_0`$ this
follows from the extra precision argument of [the lifted charts](lifted-charts.md)
whenever $`L`$ vanishes there. In general its restriction to $`S_0`$ is
$`p^2\lambda H`$ for one cancellation $`\lambda`$, since $`S`$ is the
common kernel. We give the descent for this situation.

Take integral lifts of $`L`$ as a sum of unary characters and possibly
terms on one row at a time. Each constituent character extends
to the ambient product by the exponent bound. In expectations it
may be replaced by its unary sum modulo $`p^3`$ using the actual legal
row. In dividing by $`p`$ or $`p^2`$ below use this ambient expression
first. For any ambient character $`M`$ whose low digit vanishes on $`S_0`$
we may adjoin its virtual low quotient

```math
U_M=(M-[M\bmod p])/p\bmod q .
```

Here brackets denote Teichmüller representatives. Its first digit
has weight $`p`$ and its second weight $`q`$ in the ambient digits.
Indeed by extracting coefficients of $`(1+Z)^M`$ over $`k`$ the
ordinary digits have these bounds. Converting to Teichmüller
digits preserves them by the corresponding triangular digit
changes. In expectations we have $`p U_M=M\bmod p^3`$ under the
stated width. The subtracted residue is represented by the lift
polynomial $`(1-p)t^p+pt^{2p-1}`$ at a linear low expression $`t`$.
The low relation vanishes on $`S_0`$, hence is killed using three
activations for the first term and two for the second, with
the other factors left as individual low readings.

For $`L`$ above take $`M=L`$. The first digit of $`U_L`$ vanishes on $`S_0`$.
It is a weight-$`p`$ marker polynomial since it uses only first and
second ambient digits. Its Teichmüller lift pairs to zero modulo
$`p^2`$ by the two activations just used for assertion 2, now on $`S_0`$.
Thus $`p^2 V_L=L\bmod p^3`$ in expectations for the second digit
$`V_L`$ of $`U_L`$. This field reading is additive on $`S_0`$ and has
cost at most $`q`$ as an ambient polynomial. We have
$`V_L=\lambda H`$ on $`S_0`$. On the independent marker coordinates
of $`S_0`$ the expression $`\lambda H`$ is a linear form in the additive
ones, by the same independence argument as for conditional
descent. Replace it by this linear form in expectations. The
identity with $`V_L`$ then follows by multiplying by $`p^2`$ and using
the character rule on $`S_0`$, replacing virtual additive readings
as there. Finally $`\lambda H`$ pairs to zero on the raw system
by the middle rows and cancellation of the $`u'`$ terms. This proves
the character replacement for $`S`$.

For any ambient character $`M`$ vanishing modulo $`p`$ on $`S`$ the virtual
$`U_M`$ above still satisfies $`p U_M=M\bmod p^3`$ in expectations,
by the low relation on $`S`$ and three activations. Use this now to
construct a full independent digit chart. Start with the actual
cyclic order-$`p^3`$ characters. Choose some with linearly independent
first digits on $`S`$ spanning the first digits of all of them.
For each omitted one subtract the indicated combination of chosen
ones and divide by $`p`$ using $`U_M`$. This adds characters to $`C_q`$
whose first digits have weight $`p`$, second digits weight $`q`$. The
original omitted third digits can now be expressed through weight
$`q`$ by ordinary carries. These identities hold on $`S`$ and in
expectations against any conditioned tester. For clarity, the
expansion before dropping the subtracted residue $`[M\bmod p]`$
is an exact pointwise digit addition identity. Dropping it only
changes monomials involving the vanishing low relation, of weight
at most $`q`$, which are killed by conditional marker descent.

Next take all characters to $`C_q`$, including the reductions of
the chosen cyclic characters, the type 3 readings and the virtual
$`U_M`$. Select a maximal family with independent first digits,
in the indicated order. For each omitted character subtract its
combination of the chosen ones to obtain a $`C_q`$ character $`N`$ with
zero low part on $`S`$. Use the virtual additive field digit

```math
(N-[N\bmod p])/p\bmod p .
```

Its weight is at most $`p`$ times the weight of the first digits
used, hence at most $`p`$ for the type 3 omissions and $`q`$ for the
others. Multiplied by $`p^2`$ it is replaceable by $`pN`$ modulo $`p^3`$ in
expectations. Indeed $`N\bmod p`$ is a vanishing marker
polynomial through weight $`p`$, and its Teichmüller lift is killed
modulo $`p^2`$ by two activations. Again reconstruct the omitted
digits by the exact pointwise carry identities and discard terms
involving the vanishing low part by conditional marker descent.
When a discarded term also uses primary digits it suffices to
treat those factors as conditioning, at their observation cost.

Take an independent basis of all additive field readings in this
construction, including type 1 and 2 and all the first digits
and virtual additive digits, in order of increasing weight.
All linear relations on $`S`$ among them hold modulo $`p`$ in
expectations. Multiply by $`p^2`$ and use the proved character
replacement on $`S`$, first replacing the virtual digits. The chosen
independent additive readings, second digits of the selected
$`q`$ characters, and third digits of the selected $`p^3`$ characters
range over the full cube. Indeed the additive projection is onto,
adding $`p`$ times a suitable group element varies the selected
second digits freely, and adding $`p^2`$ times one varies the third
digits freely. Therefore substitution and reduction prove assertion
1. No substitution increases weight. Each virtual expression of
weight a expands at cost $`O(a+ar/p)`$, and each invocation of a
replacement above costs $`O(C(q))`$ in addition to its conditioning.
This proves both low polynomial facts.

## Mixed interpolation

We prove a field descent assertion for sums of products of
functions on up to $`d`$ arbitrary primary letters with marker
monomials of total weight at most $`A_0=3qd`$. The claim is
that their expectation on the given tables depends only on
their values on $`S`$ through width $`O(C(qd))`$.

For each subset $`U`$ of at most $`d`$ primary labels use the abelian
group $`G_U=\widetilde V_U\times M`$, including all marker
coordinates. Write

```math
\Lambda=\prod_U O[G_U],\qquad
   E=\operatorname{im}(O[S]\longrightarrow \Lambda).
```

Use variables $`Z_i=[e_i]-1`$ for cyclic generators of a component
and take exponents below their actual orders. These give the
integral monomial basis by triangularity. Give $`Z`$ weight one for
the primary coordinates. Put $`\lambda=\max(1,p/100)`$. Give a
marker $`Z`$ of type 1 or 3 weight $`\lambda`$ and one of type 2
weight $`p\lambda`$. Use total weighted order. Modulo $`p`$ a
multiplication adds orders or gives zero. In integral multiplication
a reduction of an exponent at its order contributes a factor $`p`$
and loses at most $`p^3`$ in order. A product surviving modulo $`p^2`$
therefore loses at most $`p^3`$.

Write $`X`$ for the tuple of point masses on the observed primary
and marker values. A coefficient of $`X`$ of order $`b`$ modulo $`p`$ is
a polynomial of ordinary digit weight at most $`b`$ and uses at
most $`d`$ primary letters with marker weight at most $`b/\lambda`$.
Indeed the coefficients are products of binomial functions, so
this follows from Lucas. Conversely for a fixed support, digit
polynomials satisfy the same upper orders in the coefficient
basis, by triangularity on every digit. Thus each coefficient
costs at most

```math
d+(1+r/p)b/\lambda .              \tag{1}
```

The same description holds for coefficients of $`X^{1-p}`$
modulo $`p`$. Indeed multiplying labels by $`1-p`$ acts on each cyclic
group ring by sending $`Z`$ to a series of order at least that
of $`Z`$ and uses no other coordinates.

Over $`k`$ project the reduction of $`\Lambda`$ onto the reduced
image of $`E`$ by a linear projection respecting the descending
filtration by monomial order. Choose a basis adapted to both
the image and this one flag, and lift each image basis vector
to $`E`$. Use the resulting projection on $`X`$ modulo $`p`$ and lift the
coefficients to obtain $`R\in E`$, making all component masses
one by adding a multiple of $`p`$ times the unit if needed. The
unadjusted masses agree integrally and are one modulo $`p`$ because
$`X`$ minus the unit has positive order and the unit belongs to $`E`$.
Write $`T=X-R`$. Define $`Y,T'`$ in the same way from $`X^{1-p}`$.
Each coefficient of $`T`$ or $`T'`$ modulo $`p`$ at order $`b`$ admits the
description (1) and vanishes on $`S`$. The zeroth coefficients
vanish identically. Every coefficient of $`R`$ and $`Y`$ modulo $`p`$
has the same order and observation bounds.

We prove descent for linear forms $`f`$ over $`O`$ of order at most $`D`$,
meaning supported on coefficients of order at most $`D`$. Suppose
$`f(E)\subset pO`$. We must show $`f(X)`$ pairs to zero modulo $`p`$.
For $`D\le D_0=100qd`$ use low assertion 1 directly.
For larger $`D`$ proceed by induction, paying width

```math
K C(qd)+K(1+r/p)D/\lambda
```

with $`K`$ a sufficiently large absolute constant. The original
claim follows since $`D\le 2p^3d+\lambda A_0`$. In each recursive
step the next order is at most $`2D/3`$. All accompanying
conditioners combined will have cost
$`O(pd+(1+r/p)D/\lambda)`$ by (1), which fits the gap between
the widths after choosing $`K`$. Here $`D/\lambda>100pd`$. The
same allowance suffices for the uses of low descent and
activations specified below.

## The divided identity

Let $`\Psi`$ multiply group labels by $`p`$. Apply
$`\delta(Z)=(Z^p-\Psi Z)/p`$. It is integral by Frobenius,
preserves $`E`$ by applying it on preimages, and kills $`X`$. Since
$`p`$ is odd,

```math
Y\delta(R)=-Y X^{p-1}T+
       Y\sum_{m=2}^{p-1}\frac{(-1)^m\binom pm}{p}X^{p-m}T^m
            +Y\frac{\Psi T-T^p}{p}.
```

The left side is in $`E`$. In the first term replace $`Y=X^{1-p}-T'`$
to get $`-T+T'X^{p-1}T`$. Upon applying $`f`$, every term on the
right except $`-f(T)`$ and the divided term vanishes in expectations
by induction. Indeed each involves at least two factors from
$`T,T'`$, all variables' orders in the product summing to at most
$`D`$ modulo $`p`$. A smallest order among these factors is at most
$`D/2`$, and the others with the $`Y`$ and point-mass powers are
conditioning. Here powers of $`X`$ are tuples of point masses with
the same filtration property as before.

In the divided term write $`Y=\sum_i Y_i e_i`$ modulo $`p`$ in
the adapted basis of the image with $`e_i\in E`$ liftings.
Only basis vectors of order at most $`D`$ can contribute,
since the fraction is integral. Each $`Y_i`$ involved has the
conditioner bound (1) with $`b\le D`$ by adaptation to the flag.
Put $`f_i(z)=f(e_i z)`$. Use $`q_0(t)=(t^p-t)/p`$ on $`O`$ and write

```math
f_i\big((\Psi T-T^p)/p\big)
       =\frac{f_i(\Psi T)^p-f_i(T^p)}p-q_0(f_i(\Psi T)).      \tag{2}
```

The displayed fraction is an integral homogeneous polynomial
of degree $`p`$ in coefficients of $`T`$ by Frobenius in the polynomial
ring on those coefficients. For determining it modulo $`p`$ only
monomials of total order at most $`D+p^3`$ can contribute. For
$`f_i(T^p)`$ this follows by reducing products modulo $`p^2`$,
including the unrestricted multiplicative factor $`e_i`$.
In $`f_i(\Psi T)^p`$ the coefficients divisible by $`p`$ may be
discarded before taking the $`p`$th power modulo $`p^2`$. Modulo $`p`$
the others use order at most $`D/p`$ on $`T`$ because $`\Psi`$
multiplies order by $`p`$ or kills the term. Thus a smallest $`T`$
factor has order at most $`(D+p^3)/p\le 2D/3`$ since $`p^3\le qd`$.
Induction kills this fraction even against $`Y_i`$.

It remains to handle the last term in (2). Write
$`P=f_i(\Psi X)`$. This is zero modulo $`p`$ on $`S`$. We claim that
modulo $`p^2`$ it is a marker polynomial of ordinary weight at most

```math
b=D/p+2q .                          \tag{3}
```

Indeed expand $`e_i`$ as a combination of point masses in $`E`$.
For a translated cyclic primary reading $`c+p x`$, its
binomial coefficient of index $`j`$ is modulo $`p`$ a polynomial of
weight at most $`j/p`$ in the lower two digits of $`x`$, both in $`M`$,
by Lucas. The precision-two correction is $`p`$ times a polynomial
of weight below $`q`$, since the translated generator modulo $`p^3`$
depends only on these two digits. An elementary primary or
a type 1 or 2 marker becomes constant after translation and
$`\Psi`$. For type 3, $`c+p x`$ depends only on the low digit of
that character. Its binomial coefficient modulo $`p`$ has degree
at most $`j/p`$ in this low linear combination, and a
precision-two correction uses at most $`p-1`$ low degree.
Replacing Teichmüller lifts of low linear combinations by
ordinary lifted polynomials incurs at most $`p`$ extra weight.
In any product only one correction matters at precision two.
These estimates prove (3). Moreover modulo $`p`$ the summands of
$`P`$ cost at most $`d+D/(p\lambda)`$ by reading arbitrary primary
letters and expanding type 3 low combinations. We may
compute $`P`$ to precision two with cost
$`O(d+D/(p\lambda)+q)`$ by the same expansions, retaining
arbitrary unary terms on the same primary letters.

By low assertion 2, on $`S`$ the function $`P/p`$ modulo $`p`$ is a
marker polynomial $`Q`$ of weight at most $`b+q`$. This numerical
bound follows from the one precision correction in that proof.
View $`Q`$ as a linear form on the coefficients of $`X`$ modulo $`p`$,
using just the marker part in the empty primary component.
Its order is at most $`\lambda(b+q)\le 2D/3`$ by the choice of
$`D_0`$ and $`\lambda`$. In expectations $`P\equiv pQ(X)\bmod p^2`$,
and $`P^p\equiv0\bmod p^2`$ using two activations of $`P`$.
For the latter, low descent through width $`O(C(b))`$ suffices
to divide its pairing by $`p`$. The remaining $`p-2`$ factors can
use the cost $`d+D/(p\lambda)`$ from the field calculation.
More precisely take a sum of lifts of these field readings
as base, which does not change the $`p`$th power modulo $`p^2`$.
All costs here are within the induction allowance, also with
the tester $`Y_i`$.

Pointwise $`f_i(\Psi R)`$ is divisible by $`p`$ and its quotient
modulo $`p`$ equals $`Q(R)`$ by the identity on $`S`$, using a preimage
of $`R`$ in $`O[S]`$. Hence in expectations modulo $`p`$

```math
q_0(f_i(\Psi T))
  \equiv q_0(P)+f_i(\Psi R)/p
  \equiv -Q(X)+Q(R)=-Q(T).
```

The latter vanishes by induction since modulo $`p`$ this is an
order at most $`2D/3`$ form vanishing on $`S`$. This finishes (2).
Thus $`f(T)`$ pairs to zero modulo $`p`$. As $`R\in E`$ this proves
the mixed interpolation assertion.

## Restoring the middle

Stack all the middle equations to write $`B u'=H`$.
Fix a linear inverse $`J`$ on the image of $`B`$, extended arbitrarily,
and put $`\Pi=1-JB`$. For any sum of tests $`F`$ on at most $`d`$
top and middle labels per summand, replace $`u'`$ by

```math
\Pi u'+JH .
```

This is valid in expectations modulo $`p`$. To verify, write $`F`$ as
a polynomial of degree at most $`p-1`$ in each original middle
digit with arbitrary primary coefficients. After the gauge change
the primary support per summand remains at most $`d`$. Replace one
factor at a time. Each replacement uses one extra whole row
by the raw equations $`B_C u'=H_C`$. All other factors are
conditioners at cost $`O(C(qd))`$ because at most $`d(p-1)`$
factors occur, each using a unary observation or a marker
polynomial of weight at most $`2p`$.

Suppose $`F`$ vanishes on $`T`$. After replacement regard $`\Pi u'`$
as a free variable in $`\ker B`$. For every fixed point of this
kernel the remaining expression vanishes on $`S`$ since $`H\in \operatorname{im}B`$ there. Take coordinates on the kernel and
reduce to exponents below $`p`$. Every coefficient thus vanishes
on $`S`$, and is a sum of functions on at most $`d`$ primary letters
times marker polynomials of weight at most $`2qd`$. Mixed
interpolation kills each coefficient, even with the accompanying
kernel monomial as conditioner. Each such monomial expands in
linear combinations of at most $`pd`$ unary observations in total
per summand, since $`u'_i`$ is unary in the actual labels. Thus
the expectation of $`F`$ is zero. Linear duality gives the desired
measure on $`T`$, including its mass by using the constant test.
