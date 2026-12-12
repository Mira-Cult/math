# Reduction to the singular grade

Use $`q=p^2`$ and $`p`$ sufficiently large. Work on one lifted row group
$`Y=\widetilde R`$ of [the lifted chart](lifted-charts.md). Its direct coordinates $`X_j`$
have first weights $`w_j=1`$ (ordinary) or $`p`$ (hidden). Choose the
order-$`p^3`$ generators by projecting to a maximal independent set of
cyclic low coordinates, using those same cyclic coordinates as pivots
through all three digits. The projection onto these cyclic factors
is surjective since it is onto modulo $`p`$, and lifting basis elements
gives a splitting. Complete on the kernel as in the lifted chart.
Thus all nonpivot coordinates have order at most $`p^2`$. The first
digit of every ordinary coordinate is a linear combination of
ambient low digits and its second digit, when present, is at worst
a reading of type 3. The first digit of any hidden coordinate is
a reading of type 2.

Let $`z`$ be a mass-zero $`O=\mathbb Z_p`$ measure on $`Y`$. Suppose
multiplication by any Teichmüller unit $`[a]`$ on $`Y`$ pushes $`z`$ to
$`[a]z`$, and $`z`$ kills all tests of [mixed interpolation](mixed-interpolation.md)
with additional weight cap $`2000p`$. Precisely, the modulo-$`p^2`$
matches have total weight $`<q`$ and at most one distinguished original
letter, the modulo-$`p`$ matches total weight $`<2q-p`$ and at most two
distinguished lifted letters. Only the latter allow type 2 and 3
readings among the additional factors.

Write $`\Psi`$ for multiplication by $`p`$ on $`Y`$, extended to its group ring.
For the field remainder $`G`$ of the
[vertical formula](four-layers.md#the-final-obstruction) we prove
the first-difference estimate (H′) below and deduce

```math
\left\langle G,D(z)\right\rangle
     =\left\langle G_{p^3}, Q(Z_q)\right\rangle \pmod p,
 \qquad D(z)=\frac{z^p-\Psi z}p.
```

Here powers in the group ring use convolution and subscripts denote
homogeneous parts. We define the formal series $`Z`$ and operation $`Q`$ below.
The conclusion is rowwise. In particular $`G`$ need not factor through
the original row group $`R`$. The last expression is evaluated in
[the singular grade](singular-grade.md).

## Teichmüller parameters and normal forms

<a id="teichmuller-parameters-and-normal-forms"></a>

Use formal parameters $`t_j`$ in the group ring, given by

```math
t=\frac1{p-1}\sum_{a\ne0}[a]^{-1}((1+T)^{[a]}-1),
                  \qquad T=[g]-1 .
```

Here $`[a]`$ is the actual $`p`$-adic Teichmüller unit and $`[g]`$ a group
element. This power series has linear coefficient one and gives an
invertible formal change of variables over $`O`$. It scales exactly by
$`[a]`$ under multiplication of $`g`$ by $`[a]`$. Its monomials with powers
below the orders are an integral basis by triangularity modulo $`p`$.
Use $`Z(t)`$ for the formal lift of $`z`$ obtained by expanding
$`\sum_x z_x\prod_j (1+T_j(t_j))^{x_j}`$ in nonnegative integer
coordinates, without truncating formal powers. All substitutions in
group rings converge because the augmentation ideal is nilpotent
modulo $`p`$. Modulo $`p`$ at the end each $`t_j`$ is truncated at the order.

Give a monomial $`t^a`$ weight $`|a|=\sum_j w_j a_j`$. Homogeneous
projection of its dual is compatible with weighted degree bounds
in chart digits, by ordinary binomial coordinates and the triangular
parameter change. For each lifted cyclic letter consider the
normalized character

```math
x'_i=\sum_{w_j=1}[c_{ij}]X_j
                     +p\sum_{w_j=p}[c_{ij}]X_j ,
```

where $`X_j`$ are chart coordinates and $`c_{ij}`$ the leading residues
of the projection coefficients after dividing by 1 or $`p`$ respectively.
In particular a nonzero term needs the appropriate order of $`X_j`$.
Modulo $`p`$ in the group algebra this character sends $`t_j`$ exactly to
$`c_{ij}t^{w_j}`$. Thus its dual monomial of degree $`n`$ is exactly
homogeneous of grade $`n`$. The actual projected letter differs by
$`p L_i`$, where $`L_i`$ is an additive map into $`C_q`$ with first digit
a low linear combination and second digit a polynomial of weight at
most $`p`$. In particular this discrepancy is cheap for observing tests
of weight below $`2q`$: use addition in the binomial basis and
$`\binom{pL}{j}=0`$ in the field unless $`p`$ divides $`j`$, then replace by
$`\binom{L}{j/p}`$. All additional markers cost at most $`2p`$,
including a bounded number of type 2 or 3 readings. The reverse
substitution has the same property.

We call an expression $`f(x'_i)H`$ marked, where the field unary
degree is $`u`$ and the chart degree of $`H`$ is $`l`$. Here and below $`H`$ uses
digits of chart weight 1 or $`p`$ only (no third or higher-weight
digits), at total weight $`l`$. Translation preserves the bounds.
A term with just chart markers is allowed by taking the unary
constant. Elementary letters are absorbed into the markers
using their low linear forms, with degree at most $`2p-2`$.
We need two facts about this class.

* The dual of the Hasse derivative $`\partial^{[a]}`$ of $`Z`$ pairs a
  test by multiplying translates of the test by chart monomials
  $`\prod_j\binom{X_j}{b_j}`$ for $`b\le a`$, with scalar coefficients.
  Indeed take the coefficient of $`s^a`$ in $`Z(t+s)`$, using
  $`(1+T_j(t_j+s_j))/(1+T_j(t_j))=1+O(s_j)`$ in the binomial theorem.
  The series coefficients in t simply translate the test linearly.
  This works integrally, using the chosen integer representatives
  for the binomial factors. In the field it adds marker weight
  at most $`|a|`$. We only convert these multipliers to actual readings
  in slots where the added weight is $`O(p)`$, less than $`q`$, so no
  chart digits above weight $`p`$ occur there.
* Projecting a marked expression to any homogeneous chart grade $`n`$
  yields a sum of marked expressions with respective costs
  $`(n-|a|,|a|)`$, where the first cost is at most $`u`$ and the second
  at most $`l`$. To see this, take $`H`$ first dual to one monomial
  $`t^b`$. In the group ring for the map
  $`x\mapsto (x'_i,x)`$, the image of $`t_j`$ is
  $`c_{ij}t^{w_j}+O(s_j)`$, using $`s`$ for the chart parameters in
  the second output. Take the coefficient of $`s^b`$. Taylor
  expansion gives a sum of fixed t series times
  $`\partial^{[a]}Z(c_{ij}t^{w_j})`$ for $`a\le b`$.
  On grade $`n`$ the last factor is homogeneous of degree $`n-|a|`$.
  Take that unary coefficient and apply the preceding dual fact.
  All derivatives here respect truncation modulo $`p`$ since
  $`a_j`$ is less than the order of the corresponding generator.
  Moreover the Hasse multipliers still use only the specified
  chart digit levels. This proves the assertion.

## A middle section of controlled degree

There is a section $`w=w^0`$ with each scalar component of the form

```math
w_i^0=a_i t_i+\sum_\nu U_{i\nu}(x_i) H_{i\nu},
 \qquad a_i\in F.                                           \tag{S}
```

Here $`t_i`$ is the third digit of the actual lifted coordinate,
$`x_i`$ the actual original coordinate, and $`H_{i\nu}`$ a chart
polynomial in its digits of weights 1 and $`p`$ only, of weight at most
$`2p`$. Each $`a_i`$ is independent of the row. Elementary coordinates
omit the third digit. All terms other than $`a_i t_i`$ are jointly of
weight at most $`q`$ in the displayed unary and marker costs.

Indeed by [normalization and the residual bound](lifted-charts.md),
$`Bw=s(x)`$ has a section $`Q(\tilde x)+H`$ with $`Q_i`$ of unary weight
at most $`q+p-1`$ and $`H`$ of the indicated marker kind. First note that
$`s`$ has chart weight at most $`q`$ on $`Y`$. Each first difference of $`s`$ is
a sum of tests on the original individual labels and a constant,
thus has weight at most $`q-1`$. Any monomial in the group algebra of
weight above $`q`$ with a factor of weight one therefore pairs to
zero, by splitting off that factor. A monomial consisting only of
factors of weight $`p`$ has weight a multiple of $`p`$, so if above $`q`$ we
can again split off one factor, leaving at least weight $`q`$.

Use the normalized characters $`x'_i`$ above. Expand $`Q_i`$ in
terms dual to its Teichmüller parameter powers. In all terms of grades
$`q+j`$ for $`1\le j<p`$ replace $`\tilde x_i`$ by $`x'_i`$, recording the
difference as an error for the moment. In the binomial basis, the
error from the shift $`pL_i=\tilde x_i-x'_i`$ has terms

```math
\binom{\tilde x_i}{b-pk}\binom{-L_i}{k}
       \qquad(1\le k,\ pk\le b\le q+p-1).
```

Here the first index is at most $`q-1`$ and so the test depends
only on $`x_i`$ with degree at most $`b-pk`$. The second factor has
marker weight at most $`k\le p`$, by the low and second digit
description of $`L_i`$. Thus the errors have total weight at most $`q`$.
The normalized high parts are each homogeneous in the chart of the
specified grade by the homogeneous projection lemma above.
Since $`B Q=s-BH`$ has degree at most $`q`$, the vector of normalized
high terms is in $`\ker B`$ independently at each grade. Subtract
it from the section, without changing the middle equation.
The unary terms of degree through $`q`$ left over have the form
$`a_i t_i`$ plus a function of the original label, proving (S).

## Choice of integral low part

Use the vertical formula

```math
p h(x,w)=\sum_i\tilde\lambda_i(p H_i^{\rm prim}(x_i,w_i)
                         +\widetilde c_i(x_i)[w_i])
                  +P(x)+p L(x)w\pmod{p^2},
```

where $`H_i^{\rm prim}`$ denotes the polynomial called $`H_i`$ in the
[vertical formula](four-layers.md#the-final-obstruction). In
this section a tilde denotes any specified integral lift, and
$`[\,]`$ the Teichmüller representative. Choose lifts of $`\lambda_i`$
and $`c_i`$ consistently across rows as before, with exact cancellation
of the $`\tilde\lambda_i`$. The entries of $`L`$ have chart degree at most
$`2q`$, using digits of weights 1 and $`p`$ only, as follows.
Before division by $`p`$, the linear coefficient $`pL`$ is a sum
of constants and lifts of $`c_i`$ through degree $`q-1`$ in
ambient digits. The lift of each original second digit in the
chart adds at most $`q-p`$ beyond field degree by taking the
$`p`$th power, and only one correction contributes modulo $`p^2`$.
For a low digit the increase is at most $`p-1`$. Reduce the
polynomial using $`[a]^p=[a]`$ and divide all coefficients by $`p`$,
which is legal by interpolation on the full chart cube.

In (S) use any fixed lifts for $`a_i`$, use $`[t_i]`$, and in every other
term use ordinary polynomial lifts of the original unary factors and
chart markers on their Teichmüller digits. Write $`W_i`$ for this lift
of $`w_i^0`$. Put

```math
P_0=-\sum_i\tilde\lambda_i\widetilde c_i(x_i) W_i ,
               \qquad G=(P-P_0)/p\bmod p .
```

The division is legal by the vertical formula. The third-digit terms
in $`P_0`$ cancel globally since they are unary and the $`a_i`$ are
independent of the row. All other terms use only chart digits through
weight $`p`$ and have degree at most $`3q`$ even after lifting modulo $`p^2`$, since
$`(q-1)+q+(q-p)<3q`$.
The lift chosen for $`c_i`$ can be taken polynomial on the original unary
digits.

## First variation

For any fixed $`y`$ in $`Y`$ choose a fixed legal middle lift $`v`$, and write
$`d_i(x_i)=v_i+f_i(x_i,0,y_i)`$. Then $`w^0(x)+d(x)`$ is legal at $`x+y`$.
Use **this** lift in evaluating $`P`$ at $`x+y`$ and $`w^0(x)`$ in $`P`$ at $`x`$.
The $`h`$ terms in $`\Delta_y G`$ thus reduce to constants and sums of
$`g_i`$ at $`x_i,w_i^0(x)`$ with fixed other inputs. The same unary
description applies to the $`H_i^{\rm prim}`$ terms. Expand in $`w_i^0`$ through
degree $`p-1`$. If no marker factor of (S) is used, we have a unary
test of arbitrary degree less than $`p^3`$. If $`k`$ summands other than
the third term are used, the cost of the unary is at most
$`(p-k)q-1`$ by counting powers of the third digit, and the marker
cost is at most $`2pk`$. The $`L`$ terms have unary cost at most $`q`$ and
marker cost at most $`2q+2p`$.

In the remaining terms treat

```math
\frac{[w_i^0+d_i]-W_i(x)-\widetilde d_i(x_i)}p
```

and the analogous term with $`d_i=0`$ first, where the tilde on
$`d_i`$ uses an arbitrary unary polynomial lift through weight $`q-1`$.
The first numerator term is congruent modulo $`p^2`$ to the $`p`$th power
of $`W_i+\widetilde d_i`$. The pure terms $`(U^p-U)/p`$ for the separate
summands $`U`$ of this lift are of two types. For the lifted third digit
with its coefficient the result is unary. For every other one it
is a polynomial of degree at most $`3q`$ in chart digits of weights one and
$`p`$ only. Indeed the two factors of a product $`U=\widetilde U_i\widetilde H`$
are treated separately using

```math
\frac{U^p-U}p=\frac{\widetilde U_i^p-\widetilde U_i}p
                   \widetilde H^p+\widetilde U_i
                       \frac{\widetilde H^p-\widetilde H}p .
```

The first quotient is unary on the original letter and the second
has degree at most $`2q`$ by interpolation. Multiplication by the
accompanying $`c_i`$ or its translate keeps degree at most $`4q-1`$ since its degree is at most $`q-1`$.

For a mixed term with $`k`$ summands other than the third digit we have
$`1\le k\le p`$. Even after multiplication by $`c_i`$ or its translate
its unary cost is at most $`(p-k+1)q-1`$ since the only occurrences
of the third digit are its $`p-k`$ copies. The marker cost is at most
$`2pk`$.

It remains to account for

```math
\frac1p\sum_i\tilde\lambda_i\widetilde c_i(x_i+y_i)
              (W_i(x)+\widetilde d_i(x_i)-W_i(x+y)).
```

The parenthesized vector reduces to a member of $`\ker B`$ and
$`\lambda c(x+y)`$ annihilates this kernel by vertical integration.
Thus the numerator vanishes modulo $`p`$. In it the only occurrences
of third digits are through $`[t_i(x)]-[t_i(x+y)]`$.

The unlifted difference is unary on the original letter, since
translation adds a fixed third-digit shift plus a carry determined
by the first two digits. Replace by an arbitrary polynomial lift
of that unary. After division this costs only one arbitrary unary
on the lifted letter per summand. The remaining numerator now has
degree at most $`3q`$ modulo $`p^2`$ on chart digits of weights 1 and $`p`$ only,
by the digit substitution estimate with at most one $`p`$ correction.
It is pointwise divisible by $`p`$, hence coefficientwise divisible
after reduction by interpolation. The resulting quotient is another
marker polynomial of weight at most $`3q`$.

Consequently $`\Delta_y G`$ is a sum of marked terms with either

```math
u+(p/4)l\le p^3-1,
```

or $`u\le p^3-1`$, $`l\le2p`$ in the actual letters. The exceptional terms
can only arise with one non-third factor in a $`p`$-fold mixed term.
Upon changing to normalized letters an added marker of weight $`b`$ costs
at least $`pb`$ unary weight, using the binomial formula for the shift.
The resulting normalized bound is either

```math
u+(p/8)l\le p^3-1
```

or $`l\le3p`$, $`u+l\le p^3+2p-1`$.
Indeed a shift of cost $`b\ge p`$ brings even the exceptional case
under the first bound, while a smaller shift gives the second.

## Consequences for homogeneous components

Our bound on $`G`$ is that every first difference in any fixed
direction is a sum of marked terms satisfying

```math
u+\tfrac p8 l\le p^3-1
  \quad\text{or}\quad
  l\le3p,\quad u+l\le p^3+2p-1 .                         \tag{H′}
```

In particular $`l\le8q`$ throughout. This implies
$`\deg G\le p^3+2p`$. A monomial of higher weight containing an
ordinary generator pairs to zero by splitting off that generator.
When all generators are hidden, the weight is a multiple of $`p`$ so
again at least $`p^3+2p`$ remains after splitting one off.

Project $`G`$ to a single homogeneous grade $`n\le p^3+2p`$, calling the
result $`g`$. Then $`t_j g`$ in the sense of dual translation differences
is exactly the grade $`n-w_j`$ projection of $`t_j G`$, so it has (H′).
Any monomial $`t^a`$ with $`|a|>0`$ acting on $`g`$ gives a marked sum with
(H′) and also

```math
u+l\le n-|a|.                   \tag{T}
```

Indeed choose the first factor as above, take the other differences,
and retain its homogeneous component of the required grade using the
second fact. The same conclusion holds for projection of $`G`$ to a
collection of grades, with $`n`$ their maximum.

## Euler operations

The measure $`D(z)`$ also transforms by $`[a]`$, because $`[a]^p=[a]`$.
Every monomial of grade $`n`$ transforms by $`[a]^n`$, since $`w_j`$ equals
one modulo $`p-1`$. Thus we can discard every grade outside the residue
class one. Throughout, $`g`$ denotes a projection onto any of the remaining
grades or collections of them.

Write

```math
Q(Z)=\frac{Z(t)^p-Z(t^p)}p,
 \qquad \Theta_j=\frac{\Psi t_j-t_j^p}{p}.
```

Both are integral, and the latter is in the augmentation ideal.
Binomial expansion gives

```math
D(z)=Q(Z)-\sum_j \Theta_j\Psi(\partial_j Z)\pmod p.          \tag{1}
```

When $`|a|\le 10p`$, every product
$`\Psi(\partial^{[a]} Z)`$ with a fixed augmentation factor
annihilates $`g`$ modulo $`p`$. Indeed translate-difference $`g`$ and apply
(H′),($`T`$), then substitute a $`p`$-fold multiple for the input.
Each marker becomes a low polynomial of weight at most $`l/p`$
and each unary becomes a function of the normalized original
coordinate of weight at most $`u/p`$. The latter coordinate differs
from the actual one by $`p`$ times a linear low form, adding at most
$`p`$ low markers. Thus the field degree bound in mixed interpolation and marker bound
hold even after adding $`10p`$ marker weight by the Hasse derivative.
This already treats the sum in (1).

Put $`J_a=t^a\partial^{[a]}`$ in the formal power series ring.
On grade $`n`$ the weighted Euler operation $`E_k`$ multiplying by
$`\binom n k`$ is represented modulo $`p`$ by $`\sum_{|a|=k}J_a`$.
Indeed take the coefficient of $`s^k`$ after the substitution
$`t_j\mapsto t_j(1+s)^{w_j}`$ and use Frobenius. First take $`g`$ to
consist of the grades strictly below $`p^3`$ of residue one. Apply

```math
1-\prod_{n}\Big(1-\binom{n}{k(n)}^{-1}E_{k(n)}\Big),
             \qquad k(n)=p^{v_p(n)},
```

over all positive grades below $`p^3`$ of the chosen residue. This acts
as the identity on those grades, by Lucas. The sum of its derivative
orders is bounded by $`6q`$ since among these grades at most
$`p^3/(p-1)+1`$ occur and at most $`p^{3-j}/(p-1)+1`$ are multiples
of $`p^j`$ for $`j=1,2`$. Products of the $`J_a`$ are linear combinations of
the $`J_a`$ with derivative order bounded by the sum, by the binomial
product identity. Thus on $`Q(Z)`$, which has constant coefficient
zero since $`z`$ has mass zero, it suffices to test $`J_a Q(Z)`$
for $`0<|a|\le 6q`$.

For each grade $`n`$ above $`p^3`$ of residue one and at most
$`p^3+2p`$ use $`E_1/n`$ separately. This is defined since
$`p\nmid n`$. Thus we again test $`J_aQ(Z)`$, now only for $`|a|=1`$.

Apply the product rule. After grouping nonconstant cyclic orbits of
the $`p`$ derivatives there are three types of terms.

1. A product $`t^a\prod_{i=1}^p\partial^{[a_i]} Z`$, with
   $`\sum a_i=a`$, from each nonconstant orbit.
2. If $`a=p b`$ componentwise, the additional term $`Q(J_b Z)`$.
3. A scalar multiple of $`\Psi(J_d Z)`$ with $`0<|d|\le7p`$,
   when just one exponent of $`a`$ is not a multiple of $`p`$.

For the last two assertions compare
$`\binom{p n}{a}`$ with the coefficient from the constant orbit
in one monomial of $`Z(t^p)`$, using coordinatewise binomial coefficients.
For multiples of $`p`$, $`\binom{p n}{p b}=\binom n b\bmod p^2`$ by
expanding $`(1+X)^{p n}`$ as $`((1+X^p)+p C(X))^n`$, since $`C`$ has
degrees 1 through $`p-1`$. For a single exceptional exponent
$`a_j=p b_j+r`$, $`0<r<p`$, this same expansion yields after division
by $`p`$ the scalar $`[X^r]C(X)`$ times
$`(b_j+1)\binom n{b+e_j}`$ modulo $`p`$. Two exceptional exponents
already give divisibility by $`p^2`$. This proves the list.

Type 3 vanishes by the first observation in this section.
For type 1 pair the product with $`g`$ using the indicated difference
$`t^a`$. A marked summand in (H′) has total weight at most
$`p^3+2p`$ and marker cost at most $`8q`$. Under addition of the $`p`$ slots its field
expansion uses the same normalized unary coordinate in each slot
and total marker weight still at most $`8q`$. This follows from the
binomial expansion in additive coordinates, for the unary and
markers separately. Applying the Hasse derivatives on the $`p`$ slots
adds at most $`6q`$ marker weight in total. At least one slot then has
both total weight less than $`2q-p`$ and marker cost at most $`100p`$
for sufficiently large $`p`$. Indeed at most $`(p^3+2p+6q)/(2q-p)`$
slots can exceed the first budget and at most $`14q/(100p)`$
the second. Its field match kills the term. Here and below the
normalized unary reversion and the conversion of chart digits
to readings are made only in slots chosen for the matches.

It remains to treat type 2. Since $`0<|b|\le6p`$, write
$`U=\partial^{[b]}Z`$. Applying (1) in reverse and using the product
rule on $`\partial_j(t^b U)`$ leaves only $`D(t^b U)`$ to treat. Indeed
every error term again has the fixed augmentation factor
$`\Theta_j`$ and Hasse derivatives of weight at most $`7p`$. Now

```math
D(t^b U)=D(t^b) U^p+\Psi(t^b)D(U).
```

The first term vanishes in our pairing by $`U^p=\Psi U\bmod p`$
and the same observation. For the second take
$`\phi=\Psi(t^b)g`$, using dual translation. Since $`\Psi(t^b)=t^{pb}`$
modulo $`p`$ this vanishes if any $`p b_j`$ reaches the order of its
coordinate. In particular $`b_j<p`$ for each nonpivot in the remaining
case, and positive $`b_j`$ requires order at least $`p^2`$. Type 2 occurs
only below $`p^3`$. Thus (H′),($`T`$) hold for $`\phi`$ with

```math
u+l\le p^3-1-p|b|.                        \tag{2}
```


### Divided product against a marked test

To show $`D(U)`$ pairs to zero with $`\phi`$, lift each marked summand
integrally by its monomials in Teichmüller digits of the normalized
letter and the chart markers. We check both $`\Psi U`$ and $`U^p`$
modulo $`p^2`$.

For $`\Psi U`$ all substitutions are at $`p`$ times the input. The only
nonzero digits of the normalized letter are now ordinary low or
second digits of the original cyclic letter, with the latter
adjusted by a low linear form. Each surviving chart marker becomes
a low field linear combination. In particular before the dual
Hasse multipliers the total weight is at most
$`\lfloor(u+l)/p\rfloor`$. The dual multipliers have modulo-$`p`$ degree
at most $`|b|`$. As shown below they use only ambient original digits
at this precision. Hence the integral part of the mixed interpolation bound
applies by (2), with at most $`O(p)`$ additional weight after the
low linear adjustment. Indeed the chart markers use at most $`8p`$,
the linear adjustment at most $`p`$ and multipliers at most $`6p`$.
Translations of the original inputs in this calculation have
the same property, since translation of a second digit adds a
constant and a polynomial of degree at most $`p-1`$ in the same low digit.

Here are details on errors modulo $`p^2`$. Substituting a low form
into a lifted digit increases degree by at most $`p-1`$ on its error
term after extracting $`p`$. Substituting an adjusted or translated
second digit costs at most $`q-p`$ extra by lifting by a $`p`$th power.
This adjusted form has only a single ambient second digit and low
terms (unary and linear), so the error uses one distinguished
letter with $`O(p)`$ additional markers. For a multiplier
$`\binom Xj`$ on a pivot coordinate with $`j\le6p`$, the reduction
modulo $`p`$ is Lucas's formula, and the lifted expansion modulo
$`p^2`$ has weight at most $`j+q-p`$. For example use
$`(1+T)^X`$ with X written in three ordinary digits. A factor
$`(1+T)^p`$ contributes its ordinary $`1+T^p`$ plus an error $`p`$ times
a polynomial of degrees 1 to $`p-1`$. A factor $`(1+T)^{p^2}`$ similarly
has only the errors at multiples of $`p`$. Thus a single error term
uses at most $`q-p`$ more digit weight than its $`T`$-degree. The
ordinary-to-Teichmüller digit changes give the same bound on the
modulo-$`p`$ part, which uses only the first two digits.

For nonpivot coordinates each relevant $`\binom{X_j}{d}`$ has
$`d\le b_j<p`$, hence is a polynomial over $`O`$ of degree $`d`$. For
an ordinary nonpivot use $`X_j=[u]+p v`$ modulo $`p^2`$ with $`u`$ low
linear and $`v`$ of type 3. The leading part is an ordinary low linear
form and the $`p`$ correction has weight at most $`p`$. For a hidden
coordinate of order $`p^2`$ extend the character $`pX_j`$ to the ambient
group with values in $`C_{p^3}`$, by abelian character extension and
the exponent bound. Thus

```math
pX_j=\sum_i a_i\tilde x_i+p^2\sum_l b'_l[u_l]
                                              \pmod{p^3},
```

where the first sum uses actual lifted cyclic labels and the
second elementary coordinates. Put $`L=\sum_i a_i[u_i]`$ for the
combination of the cyclic low digits. This is divisible by $`p`$ on
$`Y`$. Consequently $`L^p=0\bmod p^3`$ there.
For $`\tilde x_i=[u_i]+p[v_i]+p^2[t_i]`$ in digit notation we get

```math
X_j=\frac{L-L^p}p+\sum_i a_i[v_i]
       +p\left(\sum_i a_i[t_i]+\sum_l b'_l[u_l]\right)
                                                    \pmod{p^2}.
```

The leading quotient has integral reduced coefficients by Frobenius
on the full low cube. Thus the principal part has weight at most $`p`$,
and the $`p`$ correction weight at most $`q`$ with at most one further
distinguished lifted letter. For all the nonpivot multipliers the
extra weight in a single correction is therefore at most $`q-p`$.

All errors fit the two-letter field assertion at total weight
at most $`q-1+q-p`$, since only one correction contributes per product.
Outside the distinguished letters this costs at most $`20p`$ in
additional weight. This proves the assertion for $`\Psi U`$.

For $`U^p`$ lift the addition formulas to precision two. A digit
of weight $`w`$ in a normalized unary or chart coordinate has sum
formula of degree at most $`w`$, involving only that coordinate in each
slot. Its lift differs from that formula by $`p`$ times a polynomial
of degree at most $`pw`$, by taking the $`p`$th power and reducing.
Thus there is an ordinary part preserving the total weights, and
errors with one extra factor $`p`$. In the ordinary part or an error
on a chart marker, the total weight before Hasse multipliers is
at most $`p^3+q`$ and the marker weight at most $`9q`$. At least two
slots then have both weight below $`2q-p`$ and marker weight at
most $`100p`$, even allowing $`|b|\le6p`$ extra weight in every slot,
by the counting argument for type 1. Each integrates to a multiple
of $`p`$ under $`U`$, since only field matches are needed for these factors.

For an error on a unary digit, one factor $`p`$ is already gained.
The lifting may increase unary weight by $`p^3-q`$. With $`p`$ copies
of the Hasse multipliers of extra weight at most $`|b|`$ each, (2)
gives total weight at most

```math
2p^3-q-1=p(2q-p)-1.
```

Hence at least one slot is below the cutoff $`2q-p`$. If $`l\le1000p`$
it has acceptable marker cost as well. Otherwise the first alternative
of (H′) applies and the total
weight is at most

```math
2p^3-q-1-(p/8-1)l+6q\le p(2q-p)-p l/16
```

for sufficiently large $`p`$. Thus at least $`l/(32p)`$ slots have
weight below the cutoff. At most $`l/(1000p)`$ slots can have
marker weight exceeding $`1000p`$ before the Hasse operation,
so a good slot exists. Even with $`6p`$ extra marker weight from
Hasse operations and $`2p`$ to undo normalization, the stated cap of
$`2000p`$ suffices. This completes the argument for $`U^p`$.

## The remaining grade

At grade $`p^3`$ the sum in (1) has already been disposed of. Write
$`Z=\sum_m Z_m`$ by formal weight, without reduction modulo $`p`$.
The grade-$`p^3`$ part of $`Q(Z)`$ is $`Q(Z_q)`$ plus products
$`Z_{m_1}\cdots Z_{m_p}`$, one per nonconstant cyclic orbit of
degree lists with sum $`p^3`$. Each list can be assumed positive
since $`Z_0=0`$.

In a mixed product expand the first factor monomial by monomial.
For one such monomial take its dual difference on $`G_{p^3}`$. This
has (H′),($`T`$). Expand each marked term over the remaining $`p-1`$
additive inputs as for type 1. At most $`p^3/(2q-p)`$ of these slots
reach the total weight cutoff, and at most $`8q/(100p)`$ exceed marker
weight $`100p`$. Choose a good slot. Pairing its test against $`Z_m`$
modulo $`p`$ is the same as pairing the grade-m projection of its test
against $`z`$, using truncation at the orders. The homogeneous projection
rule preserves both costs, so the field match gives zero. This kills
all mixed products and proves the stated reduction.
