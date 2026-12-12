# Simultaneous mixed moments modulo the square of the prime

Use [lifted charts and conditional descent](lifted-charts.md)
in the setting of the [four-layer theorem](four-layers.md).
Denote by
$`S`$ either lifted subgroup $`\widetilde X`$ or
$`\widetilde{\mathcal X}`$ and take the compatible integral or
$`p`$-adic raw systems of arbitrary common mass there, with the
corresponding hypotheses for conditional descent. A raw system here
may include the middle labels, with their equations used for the
first choice of $`S`$. Put $`q=p^2`$, $`O=\mathbb Z_p`$. All coordinates
in the statement are from the original ambient product
$`\prod_i V_i`$ where $`V_i=C_q`$ or $`\mathbb F_p^{d_i}`$ with $`d_i\le2`$.
Write $`x_i=[u_i]+p[v_i]`$ in a cyclic factor, brackets denoting
Teichmüller lifts. Count each elementary coordinate also as a low
digit $`u`$. They have weight one and the $`v_i`$ weight $`p`$.

**Proposition.** Fix a constant $`c`$. Through width
$`O_c(r+p)`$ there is one signed $`O`$-measure on $`S`$ matching
the mass exactly and the following observations simultaneously.

* Modulo $`p^2`$, take monomials in Teichmüller digits of total weight
  at most $`q-1`$ with one distinguished unary factor (any monomial
  on one $`V_i`$) and additional factors of combined weight at most
  $`cp`$. Thus arbitrary ambient low factors and a bounded number of
  other ambient second digits are allowed under this budget.
* Modulo $`p`$, take monomials of total weight at most $`2q-p-1`$ with
  **two** distinguished unary factors, now on the lifted
  $`\widetilde V_i`$ with third digits of weight $`q`$, and
  additional factors of
  weight at most $`cp`$. The latter can also include type 2 and 3
  readings from the lifted charts, charged weight $`p`$ each.

Either distinguished factor may be absent. We assume $`p\ge5`$ in
the proof. Increasing the cap $`c`$ on the field part alone is
permitted by just taking a larger common constant. In the application
one uses a separate estimate for bounded primes.

We start with field interpolation and one distinguished
original letter. We then allow two such letters, add the simultaneous
precision-two condition, and finally include third digits in the
field observations. We first prove a bound of
$`O_c(r+p\log(p+1))`$ and then remove the logarithm by
[a sharper projection](#linear-width). The width estimates always allow further
arbitrary testers by adding their observation costs. For an additional
condition modulo $`p^3`$ see the
[divided-power lemma](divided-power.md#availability-of-the-extra-low-condition).

## Field interpolation below the second Frobenius degree

Take the setting of [conditional descent](lifted-charts.md), using its readings of types
1, 2 and 3 on lifted tops $`\widetilde V`$. Use $`X'`$ for either of
$`\widetilde{\mathcal X}`$ and $`\widetilde X`$. Take raw systems supported on true
projections of the lifted solution set on each context, as obtained by
[slicing](four-layers.md#true-quotient-projections). We use conditional
descent of low tests with arbitrary outer conditioning costing
the number of observed blocks.

Fix $`e\ge1`$ and a prime $`p`$. For $`D<p^2`$, allow sums of functions as
follows. Each summand has one arbitrary unary factor on a particular
original top $`C_{p^2}`$ or $`F_p^a`$, $`a\le2`$. The other factors are at
most $`t`$ extra low digits of type 1 and at most $`e`$ factors of types
2 and 3. Use Teichmüller digits, so multiplication of a group element
by a Teichmüller unit multiplies all its digits by its residue. Give
the low digits weight one and the next digits weight $`p`$. Impose
total weighted degree at most $`D`$ including the unary factor; that is,
expand the latter in reduced digit monomials. The visible cost of a
summand is at most $`1+t+er`$ blocks.

**Lemma.** The field-valued expectation of any such sum depends
only on its values on $`X'`$ at width

```math
O_e(r+t+p\log(p+1)).
```

Here all tables may initially have arbitrary common mass and integral
or $`p`$-adic coefficients. Products of digits used for conditioning
are lifted integrally on their own scopes.

For $`D\le p`$ this follows from low descent. It is enough to consider
odd $`p`$ by increasing the absolute constant in the low descent.
Separate by residue class of the total weights modulo $`p-1`$. Every
class in a vanishing relation vanishes on $`X'`$ because all scalings
by Teichmüller units preserve this subgroup. We treat each class with
$`D`$ replaced by its actual largest weight.

Give extra factors an auxiliary cost one for type 1 and $`r+p`$ for
types 2 and 3. Put $`m=t+e(r+p)`$ initially. A fixed linear combination
of low digits costs one in this convention. During induction require
only an upper bound $`m`$ on total auxiliary cost, retaining at most $`e`$
factors of types 2 and 3. In expressions at $`y+z`$, expand each extra
factor using additivity or the carry formula. In particular the second
Teichmüller digit at a sum gains a mixed polynomial of degree $`p`$ in
the two low digits, with no pure terms. This follows by expanding
$`((u+v)^p-u^p-v^p)/p`$ over the integers with the appropriate sign.
Thus all expansions preserve the bound on total weight, preserve
weight residue after reduction, and do not increase auxiliary cost.
The unary part remains a function of its own coordinate in each slot.

We prove the result by induction on $`D`$, with width $`m+W(D)`$.
Here $`W`$ is nondecreasing, $`W(p)=C_e(r+p)`$ from low descent. Use the
following recursion. Write $`d\in\{1,\ldots,p-1\}`$ for the residue
representative of $`D`$.

* For $`d\ge2`$ require $`W(D)\ge1+W(D-\lfloor d/2\rfloor)`$.
* For $`d=1`$ require $`W(D)\ge1+W(D-1)`$.

One takes the smallest nondecreasing values satisfying these.
On each block of $`p-1`$ consecutive degrees starting at residue one,
the added cost is at most $`1+\lceil\log_2(p-1)\rceil`$ by repeated
halving of residues above one. This gives the claimed order.

Suppose $`F`$ is a relation as above vanishing on $`X'`$ and $`d\ge2`$.
Let $`a=\lfloor d/2\rfloor`$, $`b=d-a`$. In $`F(y+z)`$ project to residues
$`a,b`$ separately in $`y,z`$, using Teichmüller scalings and character
orthogonality. The resulting sum of products vanishes on $`X'\times X'`$.
Each slot has degree at most $`D-a`$, since the other has degree at least
$`a`$. The total auxiliary cost is at most $`m`$.

Testing the products on the diagonal by the raw tables factors through
their tensor on $`X'\times X'`$. Indeed in either slot relations at
auxiliary cost $`m_1`$ are killed with the other slot an arbitrary tester
at cost $`m_2`$ for $`m_1+m_2\le m`$. Condition on each summand of the other
slot at cost at most $`1+m_2`$, then apply induction. To see that these
one-slot implications suffice for a sum with uneven costs, choose
bases of both spaces of functions on $`X'`$ adapted to the filtration by
auxiliary cost and representatives with the corresponding costs.
Replace both factors of each product by their chosen expansions, one
at a time. Testing pairs of basis elements now defines a linear
functional on the permitted tensor span. This proves the assertion.

The diagonal is $`\binom d a F(x)`$ up to a residual of degree at most
$`D-(p-1)`$ of the same class of expressions. In detail, the character
projection uses only nonzero Teichmüller units $`u,v`$. When $`u+v\ne0`$
in the field their sum in $`C_{p^2}`$ need not itself be Teichmüller.
Its action differs from that of the Teichmüller lift of $`u+v`$ by a
high-digit shift linear in the low digits. This changes high factors
only by terms of weight lower by $`p-1`$, retaining the same residue and
auxiliary bound, or lowering the auxiliary cost when a high extra digit
is changed. When $`u+v=0`$ their lifts sum to zero. The leading action
is therefore the character $`(u+v)^d`$, whose indicated coefficient is
$`\binom d a`$. The residual vanishes on $`X'`$ and has expectation zero
by induction. Since $`\binom d a\ne0`$ in the field, we are done.

Now let $`d=1`$, so $`p\nmid D`$ because $`p<D<p^2`$. Choose low digit
readings $`l_j`$ giving a basis of the low coordinates on $`X'`$ and
points $`z_j\in X'`$ with these low coordinates equal to the standard
basis vectors. For $`b\in F_p`$ put $`z=\widehat b\,z_j`$. Each factor
on this second argument scales by $`b`$. Let $`A_j(y)`$ be the coefficient
of $`b`$ in the reduced polynomial of $`F(y+\widehat b\,z_j)`$. It
vanishes on $`X'`$ and has degree at most $`D-1`$ with the old auxiliary
bound. The expectation of

```math
A(x)=\sum_j l_j(x)A_j(x)
```

is zero by induction, conditioning on one low digit.

In this expression the summands coming from terms of $`z`$-weight
strictly greater than one in $`F(y+z)`$ have degree at most $`D-(p-1)`$
and auxiliary cost at most $`m+1`$. Indeed only positive $`z`$-weights
congruent to one modulo $`p-1`$ can contribute. For the terms coming
from $`z`$-weight one, replace each low reading $`l`$ evaluated on $`z`$
and multiplied back via the basis sum by that same $`l(x)`$.
The replacement is valid on $`X'`$ and in expectations against the
remaining summands by conditional low descent: the identity is
$`l=\sum_j l(z_j)l_j`$ on $`X'`$, and testers cost at most $`1+m`$.

In a monomial of total weight $`D`$ each low factor now contributes
one copy of that monomial. The count of low factors is $`D`$ modulo
$`p`$. The only other contributions at $`z`$-weight one come from the
carry in a high digit. In the two low inputs its part linear in
the second has form $`c\,l(y)^{p-1}l(z)`$, which after replacement
reduces to $`c\,l(x)`$ and lowers weight by $`p-1`$. A low digit
here may itself be a linear combination, still costing one.
All monomials originally below $`D`$ were already at most $`D-(p-1)`$.
Thus the altered $`A(x)`$ equals $`D F(x)`$ plus a sum of degree at
most $`D-(p-1)`$ and auxiliary cost at most $`m+1`$, vanishing on $`X'`$.
This sum has expectation zero by induction and the inequality
$`W(D)\ge1+W(D-(p-1))`$. This proves the lemma.

The proof as stated requires $`D<p^2`$. At $`D=p^2`$ both the
positive-residue projection and the first variation can vanish on the
diagonal to leading order. We now supply the additional argument.

## The first exceptional degree $`q=p^2`$

We extend the proof through degrees $`D<2p^2-p`$, still excluding
the highest digits of lifted labels. Use the same recursion except
at $`D=q`$, since the next multiple of $`p`$ congruent to one modulo
$`p-1`$ is $`2p^2-p`$. Increase $`W`$ at this one step by $`O_e(r+p)`$,
including $`p`$ for extra low factors in lower-degree expressions.
Observations below have total cost at most $`m+O_e(r+p)`$ blocks.

Subtract a global distribution on $`X'`$ matching field expectations
through degree $`C_e p`$ in low digits and type 2 and 3 readings, for
a sufficiently large fixed constant $`C_e`$, using [conditional descent](lifted-charts.md).
Lift the field weights arbitrarily to $`p`$-adic ones. This subtraction
does not change the expectation of the relation. Denote residual
expectation by $`E`$. In particular $`E`$ kills every weight-$`p`$ slot
function modulo $`p`$. For bounded primes use low descent directly
by increasing the constant.

Here is a useful extra digit of precision. Let $`L`$ be a sum of
$`O`$-valued low readings, each of cost at most $`e+2`$, representing
modulo $`p`$ a polynomial of degree at most $`C_e p`$ in low digits
vanishing on $`X'`$. Then

```math
E L^p=0\bmod p^2.                  \tag{A}
```

Indeed the pairing with $`L`$ on the module of compatible table
systems of width $`B_0=O_e(r+p)`$ is divisible by $`p`$, by low
descent. This module is a direct summand of the ambient module of
tables since it is the kernel of homogeneous linear equations
over $`O=\mathbb Z_p`$. Divide the pairing by $`p`$ and extend to the
ambient module. Thus in expectations $`L`$ can be replaced by $`pL'`$
for a sum of observations on $`B_0`$ blocks, also against any tester
for which these blocks fit, by conditioning. Replace two factors
of $`L^p`$, leaving $`p-2`$ unaltered factors at cost $`e+2`$ each.
This proves (A).

Consequently $`E`$ kills modulo $`p^2`$ any low-digit polynomial in
Teichmüller representatives of degree at most $`C'_e p`$ whose
values on $`X'`$ are divisible by $`p`$, for $`C_e`$ sufficiently larger
than $`C'_e`$. Choose a linear basis of the low
digits including equations of their image on $`X'`$. Each such
equation has Teichmüller lift equal to the $`p`$-th power of an
integer linear form modulo $`p^2`$. Apply (A) with the remaining
factors retained. Upon changing low coordinates a lifted polynomial
increases degree by at most $`p-1`$, since each lifted linear form
differs from its linear expression by $`p`$ times a polynomial of
degree at most $`p`$ and at most one correction matters. Therefore
the pairing descends modulo $`p^2`$ to the low image.
On this image take reduced representatives using independent low
coordinates. All coefficients are multiples of $`p`$ by interpolation,
so the remaining pairing vanishes by the choice of $`E`$.

Consider $`F(x^1+\cdots+x^p)`$ and retain terms of weight $`p`$ in each
slot after expanding, before reducing digit powers. Only terms of
original weight $`q`$ matter. For each slot restrict its function to
$`X'`$ and project to its weight-$`p`$ part in the independent coordinates
of [conditional descent](lifted-charts.md). All lower parts are low linear forms. Indeed
every independent coordinate transforms by its residue under
Teichmüller scaling, and the coordinate changes there respect weights.
For the virtual coordinates this follows also from the expressions
$`(b-B_b)/p`$ and $`(L-L^p)/p`$ using Teichmüller representatives of the
individual low digits. Degree below $`p`$ and weight residue one force
degree one. Accordingly represent each projected slot by subtracting
an appropriate low linear form, of cost one. The resulting tensor is
zero on $`(X')^p`$. To see this, first restrict all slots in the full
sum to $`X'`$, where the function is zero, then take the weight-$`p`$
parts in all slots. Terms with some slot below $`p`$ disappear and
the total weight never exceeds $`q`$. Thus this is the same tensor.

Order the $`p`$ slots cyclically and write $`N=1+\sigma+\dots+ \sigma^{p-1}`$. On the slot space of functions on $`X'`$ of homogeneous
degree $`p`$ choose a basis adapted to observation costs. Evaluate
products against $`E`$ on the diagonal on all basis tensors of total
cost at most $`m+(e+5)p`$, and extend by zero on other basis tensors.
Here cost denotes number of observed blocks per summand in a chosen
representation. Within the stated budget this agrees on products
with the raw evaluation, by the one-slot replacement argument above
using low descent and a width allowance $`O_e(r+p)`$. The slot space
and cost filtration here use just the representatives constructed
in this proof, which are weight at most $`p`$ readings as polynomials.
This functional $`M`$ is symmetric and vanishes on pure basis tensors:
$`E u^p=E u=0`$ in the field. Hence $`M`$ vanishes on $`\ker N`$, since
on a nonconstant orbit the kernel consists of coefficient sums
zero. It suffices to exhibit a preimage of the zero tensor under $`N`$
and evaluate $`M`$ on that preimage.

Expand the tensor with each occurrence of a factor distinguished,
so that rotations act on the assignments of the factors. A factor
of weight one or an additive reading of weight $`p`$ selects one slot.
A second digit either selects one slot or uses a carry monomial of
weight $`p`$ in low digits on several slots. From every orbit of $`p`$
assignments retain one term including its coefficient. Only the
assignments fixed by rotation remain to be treated.

On the diagonal, the retained terms from assignments without a carry
give $`-F`$ up to terms of degree at most $`q-(p-1)`$. Indeed if $`b`$
factors have weight $`p`$, put $`n=q-pb`$. The number of retained
assignments is

```math
\frac{p!}{p(p-b)!}\frac{n!}{(p!)^{p-b}}
                     \equiv-1\bmod p.
```


Indeed the expression equals $`(p-1)!`$ times
$`\prod_{j=0}^{p-b-1}\prod_{i=1}^{p-1}(jp+i)/i`$. Every retained
carry term drops at least $`p-1`$ in weight on the diagonal, since the
carry of one factor becomes a scalar times $`l^p=l`$ for a low linear
form $`l`$. The same weight drop holds for every subtraction of a low
linear part under the slot projections. All these lower terms have
the original unary factor convention: after returning to the diagonal
the unary readings at every slot come from the same coordinate.
They have auxiliary cost at most $`m+p`$ and still at most $`e`$ extra
readings of types 2 and 3.

A rotation-fixed assignment must use exactly $`p`$ second digits, each
choosing the carry monomial with one low digit per slot. Thus the
remaining tensor is a sum $`\sum_i c_i P_i^{\otimes p}`$, where $`P_i`$
is a product of $`p`$ low linear forms minus a low linear form as
above. At least $`p-e`$ of the multiplied forms are the same single
low digit of the unary factor. Consequently each $`P_i`$ expands as a
sum of readings on at most $`e+1`$ individual coordinates. Since the
whole tensor vanishes and all other terms are cyclic norms,
$`\sum_i c_i P_i=0`$ on $`X'`$ by applying arbitrary identical dual
forms in all slots.

Use integral lifts $`\widetilde P_i`$ obtained by using Teichmüller
representatives of the individual low digits and ordinary lifted
coefficients of the low linear forms. With arbitrary coefficient
lifts $`\widetilde c_i`$, split the tensor

```math
\sum_i\widetilde c_i e_i^{\otimes p}
           -\big(\sum_i\widetilde c_i e_i\big)^{\otimes p}
```

on free basis symbols $`e_i`$ by the orbit rule over $`O`$: retain one
representative of every nonconstant orbit and divide pure coefficients
by $`p`$, possible by Frobenius. Reduce and send $`e_i`$ to $`P_i`$.
This gives the remaining preimage, and its $`M`$-value is

```math
\frac{\sum_i\widetilde c_i E\widetilde P_i^p
                   -E(\sum_i\widetilde c_i\widetilde P_i)^p}{p}
                 \pmod p .
```

This follows by the cyclic invariance of the diagonal evaluation on
actual lifts. The second term in the numerator vanishes modulo $`p^2`$
by (A). The first does too. In fact $`\widetilde P_i^p`$ modulo $`p^2`$
is the Teichmüller lift of a function of at most $`e+2`$ low linear
forms. It has a representative of degree $`O_e(p)`$: interpolate on
their lifted values of degree at most $`p-1`$ each, then substitute
the linear forms at cost at most an extra $`p-1`$ degrees. The field
combination vanishes on $`X'`$ by the pure identity, so the extra
precision argument applies.

The full preimage is killed by $`M`$, so $`E`$ vanishes modulo $`p`$ on
the diagonal of the retained nonconstant-orbit terms, written
$`-F+G`$ above. To conclude, $`G`$ on $`X'`$ agrees with a polynomial of
weight $`O_e(p)`$ in the low readings. Indeed the full preimage lies
in $`\ker N`$, so evaluating its diagonal at a point of $`X'`$ leaves
only a linear combination of pure basis powers $`u^p=u`$. Each has
weight at most $`p`$. The diagonal of the fixed-assignment preimage
on $`X'`$ is also low. Its displayed quotient at a point of $`X'`$ has
second term zero modulo $`p`$, since $`\sum c_iP_i=0`$ there. The
numerator of the first term is represented through degree $`O_e(p)`$
modulo $`p^2`$ and is divisible by $`p`$ on $`X'`$. Substitute a low
coordinate basis for the low image of $`X'`$ and interpolate as above:
after division it is a field polynomial of degree $`O_e(p)`$ on the
low coordinates. This proves the assertion since $`F`$ vanishes.

As $`G`$ has smaller weight, induction applies to its difference
with this low polynomial. If necessary the low polynomial is
expanded on individual low coordinates and carries auxiliary cost
$`O_e(p)`$, included in the width allowance. Its expectation against
the residual is zero. This gives $`E F=0`$ as required.

## Field observations with two distinguished factors

The field assertion alone holds by the same proof as for one
distinguished factor. Here are all changes. Within a binary
projection the distinguished factors still use at most two sites
per slot, so add two to the recursion for each conditioning instead
of one. At the balanced step of the exceptional-degree argument each slot has at most two
distinguished coordinates, still giving total observation cost
$`O_c(r+p)`$ across the slots. On returning to the diagonal the
distinguished coordinates are unchanged. Every rotation-fixed
assignment yields a product of $`p`$ low forms involving, apart from
the at most $`c`$ extra factors, only the two specified low cyclic
digits. Hence the adjusted $`P_i`$ are sums on at most $`c+3`$
coordinates per term. Their Teichmüller lifts modulo $`p^2`$ are
represented in degree $`O_c(p)`$ just as before. The conclusions of
the balanced step, including its low discrepancy after division,
therefore still hold. We will use this field assertion with any
fixed multiple of $`p`$ as additional weight budget.

## Hybrid relations

Write $`A(d,m)`$ for the integral span of first-kind monomials with
total weight at most $`d`$ and additional weight at most $`m`$. The
additional factors here are all individual ambient digits. Let
$`B(b)`$ denote the field span in the second assertion with
additional weight at most $`b`$. We use

```math
m(d)=(c+3)p-\left\lfloor\frac{d-1}{p-1}\right\rfloor,\qquad
 b(d)=(c+12)p-\left\lfloor\frac{d-1}{p-1}\right\rfloor
                    \quad (1\le d\lt q).
```

In particular these give the original allowances. We prove that
if $`m\le m(d)`$ and

```math
F+pG=0\pmod {p^2}\quad\text{on }S,\qquad
           F\in A(d,m),\quad G\in B(b(d)),                         \tag{1}
```

then the same equality holds in expectation. Here $`pG`$ is
well defined independently of the chosen lift.

Use induction on $`d`$ with width

```math
C_c(r+p\log(p+1))+m+W(d).
```

The constant $`C_c`$ covers all uses of field interpolation, including
the cost of a bounded number of independent extra field tests,
and the base case below. Set $`W(d)=0`$ for $`d\le p`$. For $`d>p`$
use the smallest nondecreasing function satisfying

```math
W(d)\ge1+W(d-\lfloor s/2\rfloor)\ \ (s\ge2),\qquad
 W(d)\ge1+W(d-1)\ \ (s=1),
```

where $`s\in\{1,\ldots,p-1\}`$ represents $`d`$ modulo $`p-1`$. Thus
$`W(d)=O(p\log(p+1))`$ as before. To separate residues use the
Teichmüller units and their characters over $`O`$. Their order $`p-1`$
is invertible, and each digit scales by that character in its
residue. For a component of (1) with $`F`$ of smaller degree we
use induction, or field interpolation if $`F=0`$. All other components
can thus be taken of residue $`s`$.

## The base $`d\le p`$

When $`F`$ contains low digits only and has degree at most $`p`$,
choose a linear retraction onto their image on $`S`$. Substituting it
does not alter expectations modulo $`p^2`$ by the argument following
(A) above. The resulting polynomial has degree at most
$`2p-1`$, since each Teichmüller lift costs at most $`p`$ degrees
and its correction from the linear expression is a multiple of
$`p`$. Its values are all multiples of $`p`$. Thus we may reduce and
divide coefficients by $`p`$, yielding a low field polynomial.
Now apply the field assertion to (1) after division.
We will also use this substitution on separate groups of low
digits. An equation coordinate can be dropped even against further
tests by the same activation argument.

The only other base case after separation of residues has

```math
F=\sum_i a_i[v_i]+P([u]),\qquad \deg P\le p,
```

of residue one. Put $`R=F/p\bmod p`$ on $`S`$, and use
$`\langle R\rangle=\langle F\rangle/p\bmod p`$ for its expectation.
This is defined since the field reduction of $`F`$ vanishes on $`S`$
and low descent applies. We show directly that

```math
R+G=0\text{ on }S\quad\Longrightarrow\quad
                             \langle R\rangle+\langle G\rangle=0. \tag{2}
```


A few details on the polynomial behavior of $`R`$ will be useful.
Use the independent coordinates on $`S`$ from [conditional descent](lifted-charts.md),
retaining their weights $`1,p`$. On their free field cube each
$`v_i`$ has a polynomial of weight at most $`p`$. Lift such a
polynomial by taking its $`p`$th power modulo $`p^2`$ to represent
$`[v_i]`$. This has weight at most $`q`$. The low part $`P`$ after
substitution has weight at most $`2p-1`$. Every value of the full
polynomial for $`F`$ is divisible by $`p`$, so reduced interpolation
and division give $`R`$ weight at most $`q`$. This description is used
only on the actual subgroup, never to assert that its arbitrary
monomials are accessible in the raw tables.

For two arguments in $`S`$, the function
$`R(y+z)-R(y)-R(z)`$ has instead an explicit representation.
Use

```math
[v_i(y+z)]\equiv
  \big([v_i(y)]+[v_i(z)]+C_i\big)^p\pmod {p^2},
```

where $`C_i`$ is an ordinary polynomial lift of the field carry
in the two low digits, of total degree $`p`$ and homogeneous of
that degree. Separate the two pure high powers and $`C_i`$ from
the remaining polynomial, whose values are divisible by $`p`$ and
whose reduced coefficients therefore can be divided by $`p`$.
This gives, after division, a unary expression on the two copies
of $`x_i`$ of total weight at most $`q`$. The remaining undivided
terms from $`\sum a_i C_i`$ and the low part $`P`$ have degree at
most $`2p-1`$ and are divisible by $`p`$ on the low image of $`S`$
in each input jointly. Retract the low variables there and divide
the reduced coefficients. This gives just a low expression of
degree at most $`3p-2`$. These formulas also hold with $`p`$ arguments
instead of two using the simultaneous carry

```math
C_i=\frac{\sum_j [u_i^j]^p-(\sum_j[u_i^j])^p}{p}.
```

All formulas respect the weight residues.

For the proof of (2) descend in the maximum weight $`D`$ of $`G`$
until $`D\le q`$. When $`D>q`$ it is of residue one and not a
multiple of $`p`$, since $`D<2q-p`$. Use exactly the first-variation
step of the field induction for $`G+R`$. For $`R`$ the varying argument is
$`\widehat b z_j`$ with $`z_j`$ fixed. Its contribution to the
coefficient of $`b`$ comes from the just computed defect and from
$`bR(z_j)`$. These terms are ordinary field expressions of weight at
most $`q-1`$ in the other argument, using just one unary coordinate
or low terms. Indeed nonconstant terms in the varying input have
positive weight, and the $`R(y)`$ term drops out. Thus field
interpolation applies to the resulting relations, with one low
tester. After multiplying back by the low digits as there, these
extra ordinary terms have weight at most $`q`$ and still use only
$`O(p)`$ additional low factors. The resulting expression $`A`$
vanishes on $`S`$ and in expectation and equals $`D G`$ plus lower terms
of weight at most $`D-(p-1)`$. Replace $`G`$ by $`G-A/D`$. The auxiliary
allowance increases by at most one at each such step, apart from
the separately bounded $`O(p)`$ terms. Fewer than $`p`$ steps are used.

Now take $`D\le q`$. Subtract a global measure matching all field
moments through $`C'_c p`$ in the low readings of [conditional descent](lifted-charts.md)
for a sufficiently large constant. This is legitimate in (2)
because $`R=F/p`$ on $`S`$. Denote the residual expectation by $`E`$.
Use the balanced projection of the exceptional-degree argument for
$`(R+G)(x^1+\cdots+x^p)`$, projecting to weight $`p`$ in each slot.
Its tensor is zero on $`S^p`$. We describe the sole changes needed
for $`R`$.

Let $`V_i=v_i-l_i`$ where $`l_i`$ is the low linear part on $`S`$ in
that projection, written as a linear combination of ambient low
digits. The contribution of $`R`$ is exactly

```math
-\sum_i\bar a_i V_i^{\otimes p},          \tag{3}
```

where bars indicate residues. Indeed use the $`p`$-argument formula
above. Terms of lower total weight disappear, as do the individual
$`R(x^j)`$. For coordinate $`i`$, to attain weight $`p`$ in each slot
requires either $`v_i`$ in that slot or $`p`$ copies of the one low
digit $`u_i`$. The latter reduce to weight one and disappear.
Only the product of all $`p`$ second digits remains, with coefficient
$`p!/p\equiv-1`$. This proves (3).

Split all nonfixed assignments of $`G`$ as in the exceptional-degree argument. Their
diagonal equals $`-G+G_0`$ for a field expression $`G_0`$ of weight
at most $`q-(p-1)`$ and additional weight $`O_c(p)`$. The remaining
pure tensors are $`\sum_j c_j P_j^{\otimes p}`$ of that argument
together with (3). Consequently

```math
\sum_j c_j P_j-\sum_i\bar a_i V_i=0
                                      \qquad\text{on }S.           \tag{4}
```

For lifts take $`\widetilde V_i=[v_i]-\widetilde l_i`$, using an
ordinary lifted linear combination of individual low digits, and
$`\widetilde P_j`$ as there. The pure preimage from the exceptional-degree argument has
diagonal expectation

```math
\frac{1}{p}E\left(\sum_j\widetilde c_j\widetilde P_j^p
                     -\sum_i a_i\widetilde V_i^p\right)\pmod p.    \tag{5}
```

Indeed the subtracted $`p`$th power of the lifted relation (4)
vanishes in expectation modulo $`p^2`$ by two activations as in
(A) above. The statement there applies also to (4),
since the new readings have weight at most $`p`$ and still bounded
observation cost per term. The same formula holds pointwise on
$`S`$. The symmetric diagonal functional kills the full preimage,
and the full diagonal on $`S`$ has weight at most $`p`$ as before.

The numerator expression in (5), denoted $`N_0`$, satisfies

```math
N_0+F=L([u])+pJ.
```

Here $`L`$ is a low polynomial of degree $`O_c(p)`$ whose reduction
vanishes on the low image of $`S`$, and $`J`$ is a field expression
of weight at most $`q-p+1`$ with one unary coordinate and $`O(p)`$
low markers. Indeed the pure $`[v_i]^p=[v_i]`$ terms cancel, and
the mixed terms use at most $`p-1`$ copies of $`v_i`$ and otherwise
individual low terms. Each $`\widetilde P_j^p`$ admits the low
representation shown in the exceptional-degree argument. The vanishing of $`L`$ follows
from (4) and the assumption on $`F`$. As for the low base case,
$`L/p`$ on $`S`$ has a low polynomial representative $`L'`$ of degree
$`O_c(p)`$ having expectation $`E L/p`$.

Thus on $`S`$ the full diagonal equals
$`-(G+R)+G_0+L'+J=G_0+L'+J`$. Since that diagonal has weight at most
$`p`$ in the low readings, the field assertion through degree $`q-1`$
and the subtracted matches give $`E(G_0+L'+J)=0`$. Meanwhile its
raw evaluation by the split is
$`-E G-E F/p+E(G_0+L'+J)=0`$. This gives (2) and finishes the base
case.

## A tensor rule for the induction

Assume the induction holds at $`d'<d`$. Suppose the sum of a tensor

```math
T=\sum_\nu f_\nu\otimes g_\nu,\qquad
             f_\nu\in A(d',m_{1\nu}),\quad
             g_\nu\in A(d',m_{2\nu}),\qquad
             m_{1\nu}+m_{2\nu}\le m
```

and $`p`$ times a tensor of two $`B(b(d'))`$ factors vanishes modulo
$`p^2`$ on $`S\times S`$. Then its diagonal has zero raw expectation
at width

```math
C_c(r+p\log(p+1))+m+1+W(d').                    \tag{6}
```

The proof records the precise torsion issue.

Choose a field basis $`h_j`$ of the restriction of $`A(d',m)`$
modulo $`p`$ adapted to additional weight, with integral
representatives $`\widehat h_j`$ at their corresponding costs $`m_j`$.
Write each factor of $`T`$ as a lifted combination of these plus
a remainder $`K`$ vanishing modulo $`p`$ on $`S`$, without increasing
that factor's allowance. All coefficients at
$`\widehat h_i\otimes\widehat h_j`$ are divisible by $`p`$ by
independence. Include them in the field tensor. A term
$`K_1\otimes K_2`$ vanishes both on $`S^2`$ and in raw diagonal
expectation modulo $`p^2`$. For the latter statement apply twice
the activation of (A) above, using field interpolation
for each factor instead of low descent. More explicitly, pairing
each $`K_i`$ on the free module of compatible table systems at field
width gives a form divisible by $`p`$. Divide the form by $`p`$ and
extend to all tables by the direct summand property. Use the
result one factor at a time after fixing the other readings.
Twice the field width fits the chosen constant.

Combine all other terms with second factor $`\widehat h_j`$ into
$`K_j\otimes\widehat h_j`$ with $`K_j\in A(d',m-m_j)`$ vanishing
modulo $`p`$ on $`S`$, and do the same in the opposite order. Restrict
the remaining identity to $`S^2`$ and divide by $`p`$ there.
Project the first slot to the quotient by the restrictions of
$`B(b(d'))`$. This kills the field tensor and all terms with first
slot $`h_i`$. By independence in the second slot it follows that
$`K_j/p`$ on $`S`$ belongs to the restriction of $`B(b(d'))`$.
Choose any representative $`w_j`$ there. The induction hypothesis on
$`K_j-pw_j`$ now gives permission to replace $`K_j`$ by $`pw_j`$ in
the diagonal expectation, retaining $`\widehat h_j`$ as an arbitrary
tester. Indeed this tester costs at most $`1+m_j`$ blocks, fitting
(6). Do the same in the opposite order. The remaining $`p`$ times
field tensor has diagonal expectation zero by field interpolation
applied in each slot, with a further tester costing $`O_c(r+p)`$
blocks. This proves the tensor rule.

## Expansion under addition

We use the same residue projections as in the field induction,
now over $`O`$. To check the error terms, a lifted low digit of a sum
has representative $`(U+U')^p`$ modulo $`p^2`$ on the two low lifts.
It differs from $`U+U'`$ by $`p`$ times a field polynomial of weight
at most $`p`$. Similarly a lifted second digit has representative
$`(V+V'+C)^p`$ where $`C`$ is the degree-$`p`$ integral carry polynomial
on low digits above. It differs from $`V+V'+C`$ by $`p`$ times a field
polynomial of weight at most $`q`$ by reduction and interpolation.
Call the linear and linear-plus-carry expressions the leading
substitutions. Only one discrepancy can contribute per product.
It increases weight by at most $`q-p`$ and can be treated as a second
distinguished factor on that digit's coordinate, leaving all other
additional factors within the original allowance. This explains
both the bound $`2q-p-1`$ and the second distinguished coordinate.

The leading substitutions preserve the total weight bound and
split the additional weight without increase. The field substitutions
on $`B`$ also preserve both bounds in total, including type 3 with
the low digit a linear combination of ambient lows. They use the
same one or two distinguished coordinates in either slot and upon
returning to the diagonal.

## The induction steps

If $`s\ge2`$, take $`a=\lfloor s/2\rfloor`$, and project (1) at
$`y+z`$ to residues $`a,s-a`$ in the respective arguments. In the
leading substitutions each projected slot has weight at most
$`d-a`$ since the other has weight at least $`a`$. Thus the tensor
rule with $`d'=d-a`$ applies, including all discrepancies in the
field tensor. It gives zero raw diagonal expectation. This diagonal
is $`\binom s a(F+pG)`$ plus a relation of smaller degree in its
integral part, with field part still in $`B(b(d-a))`$.
Indeed a sum of two Teichmüller multipliers acts as the
Teichmüller lift of their sum on the low digits, and on each high
digit adds to that leading action a multiple of its low digit
before lifting. The latter change lowers weight by $`p-1`$ in
the leading substitutions. Lifting this high sum produces just
the same one-discrepancy correction as above. If the two units
sum to zero in the field their lifts sum to zero. Hence the
stated coefficient follows modulo $`p`$ from character projection,
since $`s<p`$. Any multiple of $`p`$ in the difference between the
lifted coefficient and $`\binom{s}{a}`$ contributes only to the
field correction $`pB`$. The smaller relation is zero in expectation by
induction. The coefficient is a unit, proving the step.

If $`s=1`$ and $`p<d<q`$, then $`p\nmid d`$. Take the same low basis
$`l_j`$ and points $`z_j\in S`$ dual to those readings as in
the field induction. Use the residue-one projection in the second
argument $`z=\widehat b z_j`$ of the sum in (1). It is a relation
with integral part of weight at most $`d-1`$, since the contributing
$`z`$-weights are positive. The discrepancies are covered by
$`B(b(d-1))`$. Multiply by the single low tester $`[l_j(x)]`$ after
putting $`y=x`$, and sum over $`j`$. This has zero expectation by
induction and the recursion for $`W`$.

In the leading substitutions the $`z`$-weights above one are at
least $`p`$, leaving integral weight at most $`d-(p-1)`$ after
multiplication, with additional weight at most $`m+1`$.
At $`z`$-weight one replace each resulting lifted linear combination
$`\sum_j [l(z_j)][l_j(x)]`$ by $`[l(x)]`$ plus $`p`$ times a field
polynomial of degree at most $`p`$ in low digits. This holds
both on $`S`$ and in expectations against the retained factors.
Indeed if the combination is $`L`$, then $`L^p=[l(x)]`$ on $`S`$
modulo $`p^2`$, and this equality holds in expectation by conditional
low precision as in the first base case. Also $`L-L^p`$ has reduced
coefficients divisible by $`p`$. Thus the extra terms remain within
the field allowance, with at most $`p`$ further low factors. The
remaining calculation is now the same as for field first variation:
each low factor contributes the original monomial, and a
weight-one input from a high carry gives a low power $`[l]^p=[l]`$
lowering weight by $`p-1`$. The number of low factors of a monomial
of weight $`d`$ equals $`d`$ modulo $`p`$, so replacing that integer
coefficient by $`d`$ costs only an additional field term.

The summed expression is thus $`d(F+pG)`$ up to a smaller relation
with integral weight at most $`d-(p-1)`$, additional weight at
most $`m+1`$, and field part in $`B(b(d-(p-1)))`$. Indeed each
positive $`z`$-weight in a field term leaves at least one degree
for the low tester, and the possible extra auxiliary weight one
is covered by the increase in $`b`$. The analogous increase in
$`m(d)`$ covers the integral part. Induction on this smaller
relation proves the step, since $`d`$ is a unit.

Finally the hybrid relation assertion says precisely that raw
expectation defines a functional modulo $`p^2`$ on the restriction
module to $`S`$ of all the stated tests, with field tests multiplied
by $`p`$. Such a functional extends to all functions on $`S`$ by
Smith diagonalization. In coordinates the only nontrivial issue
is a generator $`p`$ times a basis vector, whose prescribed value
must be divisible by $`p`$ and hence admits a division. Represent
the extension by a measure and lift its entries to $`O`$, adjusting
one entry by a multiple of $`p^2`$ to match the mass exactly.
This proves the proposition.

## Adding third digits

In the field part we now permit the lifted cyclic labels
$`\tilde x_i=[u_i]+p[v_i]+p^2[t_i]\pmod{p^3}`$ in either distinguished
factor, with $`t_i`$ of weight $`q=p^2`$. The integral part is unchanged.
All width constants can still depend just on the fixed marker cap.
The following are the modifications.

### Ordinary projections and first variation

Addition still respects total weight by the binomial description
in [the digit calculation](lifted-charts.md). The Teichmüller third digit differs
from the ordinary one by a function of the first two digits and
hence of weight at most $`q-1`$. In field expansions take reduced
digit powers. Teichmüller scaling again makes weight residues
characters. The lifted addition formulas needed for the integral
part in the simultaneous argument are unchanged.

For the diagonal calculation in the field proof, write a sum of
two Teichmüller multipliers as $`[c]+p[d]+p^2[e]`$. Multiplication
by this sum changes the leading action $`t_i\mapsto c t_i`$ only by
a polynomial of weight at most $`q-p+1`$. Indeed besides
$`d v_i+e u_i`$ there is only the carry from adding $`c v_i`$ and
$`d u_i`$ at the middle digit, of total degree $`p`$ in those two
arguments with no pure terms. For the first variation at residue
one, a term of weight one in $`z`$ from $`t_i(y+z)`$ can only use
$`u_i(z)`$. The only possibility at maximal $`y`$-weight $`q-1`$ has
factor $`u_i(y)^{p-1}v_i(y)^{p-1}`$. Replacing $`u_i(z)`$ by
$`u_i(y)`$ as in the field induction therefore reduces weight by $`p-1`$.
Thus all the ordinary induction steps apply unchanged.

### The balanced step

Treat both the independent field theorem through $`D<2q-p`$ and
the base $`d=p`$ of the hybrid induction. In the former use $`F=R=0`$
in the latter's notation. After descending to $`D\le q`$, write the
relation on $`S`$ as

```math
R+G+T=0,\qquad T=\sum_i b_i t_i .
```

Here $`G`$ is the field expression without third digits. Use
$`\widehat b_i`$ for any integral lifts. The balanced tensor
contribution of $`T`$ is $`\sum_i b_i V_i^{\otimes p}`$. Indeed in
a single coordinate each slot must have weight at least $`p`$ to
contribute, so $`v_i`$ is the only surviving possibility in each.
Any term with an individual $`t_i`$ leaves other slots constant.
Thus the slot projection in the simultaneous argument may be extended arbitrarily
to functions outside the chosen coordinate cube. Setting all low
digits to zero leaves the carry from adding the $`v_i`$ digits.
Its coefficient on their product is $`-p!/p=1`$ over the field.
This proves the assertion, with $`V_i`$ as in the simultaneous argument.

Consequently in (4) the coefficient of $`V_i`$ is now
$`b_i-\bar a_i`$ in place of $`-\bar a_i`$. The same change to
$`\widehat b_i-a_i`$ applies in the numerator $`N_0`$ of (5).
The activation argument for the sum of pure tensors is unchanged.

We claim that both on $`S`$ and in expectation this new numerator
satisfies

```math
pN_0+pF+p^2T=L([u])+p^2J\pmod {p^3},             \tag{7}
```

where $`L`$ is a low polynomial of degree $`O_c(p)`$ divisible in
value by $`p^2`$ on the low image and $`J`$ is a field expression of
the kind matched below weight $`q`$. Without the new terms this is
exactly the computation in the simultaneous argument multiplied by $`p`$.

For the new terms,
$`p\widehat b_i\widetilde V_i^p+p^2 b_i t_i`$ gives just the same
kind of low and field errors plus
$`\widehat b_i(\tilde x_i-[u_i])`$. To handle the sum of these
characters use pure shifts of the third digits. All
independent pure third shifts belong to $`S`$. On them $`R`$ is
unchanged, all ordinary unary and low factors are constant and
each type 2 or 3 reading is linear. Thus $`b`$ is in the span of
the restrictions of these linear forms, by testing on their
common kernel. Lift them to $`p^2 a`$ for type 2 and $`p b'`$ for
a type 3 character $`b'`$ into $`C_q`$. Extend each to its ambient
row as a character into $`C_{p^3}`$, by character extension and
the exponent bound. Subtract their indicated combination from
$`\sum_i\widehat b_i\tilde x_i`$. The result vanishes on all pure
third shifts and hence is a sum of multiples of $`p`$ times
individual cyclic labels and multiples of $`p^2`$ times elementary
labels. All substitutions also hold in expectations, using
one row for each extension and then unary compatibility.
The character terms now have the required form since
$`p b'=p[b'_0]+p^2 b'_1`$ with $`b'_0`$ low linear.
This proves (7), including divisibility by $`p^2`$ on $`S`$ from
the pure relation and $`F=0\bmod p`$ there.

To replace $`L/p^2`$ use the same low retraction as in the simultaneous argument
at precision three. For clarity a linear relation $`D`$ among
individual lifted low digits that vanishes modulo $`p`$ on $`S`$
can be replaced in expectations by $`p`$ times an observation
sum of cost $`O(r+p)`$ via activation and [conditional descent](lifted-charts.md).
Thus $`D^j`$ vanishes modulo $`p^3`$ for $`3\le j\le 2p`$ with further
testers of cost $`O_c(p)`$, using three replacements. The polynomial
$`(1-p)D^p+pD^{2p-1}`$ represents the Teichmüller lift of the
residue modulo $`p^3`$ by binomial expansion. Therefore the
retraction is valid modulo $`p^3`$ in expectation. Its substitution
adds $`O(p)`$ degrees since at most two corrections divisible by $`p`$
are needed in any product. Reduced coefficients after retraction
are all divisible by $`p^2`$, so division gives the required low
representative in the field.

After division by $`p^2`$, (7) now gives the final argument of
the simultaneous argument with $`-R`$ replaced by $`-R-T`$. This proves the simultaneous extension including $`t_i`$
at the preliminary width.

## Linear width

The following change applies to both the field maximum $`D<2q-p`$
and the integral maximum $`D<q`$ of the hybrid induction. A degree in
the integral induction refers only to the leading integral part.
Write

```math
D=h(p-1)+s,\qquad 1\le s\le p-1.
```

For $`s=1`$ retain the preceding first-variation argument at cost one plus
the recursion at $`D-1`$, subject to the same exceptional cases.
For $`p\mid h`$ also retain the preceding argument for $`s>1`$, costing at
most a constant plus recursion at $`D-1`$. Thus at most three blocks
of $`p-1`$ consecutive degrees use this potentially linear increase
within a block.

### A sharper binary projection

Take $`s\ge2`$ and $`p\nmid h`$. Project the relation evaluated at $`x+y`$
to Teichmüller residues $`1,s-1`$ on the respective slots. With
$`l_j,z_j`$ as in the first-variation argument, apply in the $`x`$ slot
the additional operator

```math
A(x)\longmapsto A(x)-\sum_j [l_j(x)] A(z_j).
```

Use ordinary field values in the field proof. The tensor is still
zero on $`S^2`$, for $`S`$ the subgroup of the given interpolation result.
Expand as in the preceding binary projection. Every $`x`$ slot of leading
weight one can now be dropped, up to the field correction below in
the hybrid case. Indeed a weight-one expression is a linear form in
ambient low digits and equals its basis representation on $`S`$. This
replacement is valid also for the raw diagonal against all retained
testers, by low descent.

All remaining $`x`$ slots in the leading terms before the additional
operator have weight at least $`p`$ by residue one. The $`y`$ slots have
weight at least $`s-1`$. Thus both slots, even including the new
low terms, have maximum degree at most

```math
D'=D-(s-1)=h(p-1)+1.
```

The previous total auxiliary allowance for the two slots remains
valid. In terms from the subtraction the $`x`$ slot uses just one
ambient low digit, which can count as its distinguished unary
factor. The field tensor rule or hybrid tensor rule (6) therefore
applies with $`D'`$ for both slots, giving zero diagonal expectation.

The preceding projection before the subtraction gives on the diagonal
$`s`$ times the original relation plus terms of lower degree.
The subtracted term is precisely the preceding first variation from the
$`x`$ argument. In fact on the projected residue-$`s`$ relation, all terms
of $`x`$ residue one have $`y`$ residue $`s-1`$, so the $`y`$ projection has no
further effect there. The first-variation computation itself needs
no assumption $`s=1`$. Every contribution of $`x`$ weight above one loses
at least $`p-1`$ on replacement by the single low tester. At $`x`$ weight
one each low factor contributes one copy of the original monomial,
whose number of low factors is $`D`$ modulo $`p`$ at top weight. Terms
from a carry at $`x`$ weight one drop by at least $`p-1`$ as before.
This includes the third-digit carry from the third-digit extension in the field
argument.

Consequently the resulting diagonal equals $`(s-D)`$ times the
relation up to one of degree at most $`D-(p-1)`$ with at most one
additional low tester. The coefficient is a unit since
$`s-D=h`$ in the field. The lower-degree relation has zero expectation
by induction and this proves the step.

### Two precisions

For the hybrid induction perform the operations on the entire
relation $`F+pG`$. The $`x`$ factors of weight one in the leading part
can be replaced in the tensor using the calculation in the preceding
first-variation argument. For a lifted linear combination $`L`$ of
ambient lows equal to a low digit $`u`$ modulo $`p`$ on $`S`$, the replacement
of $`[u]`$ by $`L^p`$ is valid modulo $`p^2`$ on $`S`$ and in the raw diagonal
against each remaining tester by conditional low precision.
The difference $`L^p-L`$ is $`p`$ times a field polynomial in low digits
of degree at most $`p`$ by reduced interpolation. Thus this operation
costs a fresh field correction on top of the leading allowance
$`m(D)`$ using at most $`p`$ additional low markers. Its weight across
the slots is at most $`D+p-1<2q-p`$. It fits $`b(D)`$ above.

The other field terms, including all previous discrepancies, incur
no change of budget in the two slots. One may separate the new
low digit of the subtraction as a distinguished unary $`x`$ slot.
On taking the diagonal it uses at most one extra low marker.
Total field degree remains below $`2q-p`$ since every replaced
$`x`$ slot had positive weight by the projection. The lower relation
therefore has field allowance $`b(D)+1\le b(D-(p-1))`$, and the
same bound with $`m`$ for its leading allowance. The coefficient $`s-D`$
can be used integrally since any discrepancy divisible by $`p`$ is a field
term in the allowed range. This proves the hybrid step as well.

### Width

Use the same nondecreasing width majorant $`W`$ after subtracting
the explicit auxiliary allowance of each induction. In every block
with $`p\nmid h`$ spend a constant at residue one, then at most one
further constant to cover all higher residues together. Indeed the
tensor call at $`D'`$ uses residue one of this block, and the lower
relation at $`D-(p-1)`$ uses the preceding block plus one low tester.
Charge the exceptional balanced projection at $`q`$ its original
$`O(r+p)`$ cost once. In the remaining bounded number of blocks
spend a constant per degree. Since there are $`O(p)`$ blocks the
result is $`O(r+p)`$, with constants depending only on the fixed
marker allowance. All uses of lower interpolation results in the
hybrid tensor and base arguments have this same bound.
