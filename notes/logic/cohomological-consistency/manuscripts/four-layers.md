# Four factors with an abelian top of order at most $`p^2`$

For a sufficiently large prime $`p`$ use $`F=\mathbb F_p`$ and $`q=p^2`$.
Variables have domains

```math
V_i\times F\times A_i,
```

where $`V_i`$ is an abelian group of order dividing $`p^2`$
and $`A_i`$ a finite-dimensional vector space over $`F`$. Let

```math
m_i((x,w,a),(y,v,b),(z,u,c))=
 (x-y+z,w-v+u+f_i(x,y,z),a-b+c+g_i((x,w),(y,v),(z,u)))
```

be Mal'tsev operations preserving every row. Variables are partitioned
into blocks. Each row meets at most $`r\ge1`$ blocks, without a bound
on the number of variables in those blocks.

**Theorem.** There are absolute constants $`C,p_0`$ such that
for $`p>p_0`$ an [integer stable family](fixed-point.md#stable-families)
through width $`\lceil C(r+p)\rceil`$ suffices for a solution.
A surviving tuple on one block can be prescribed. The bound is
uniform in the dimensions of the $`A_i`$. Its
[application to Taylor templates](sylow-layers.md#four-factors)
uses this freedom when a central factor has dimension above one.

## True quotient projections

Slice at the given tuple at cost one, adding its singleton rows.
Denote by $`T`$ the system projecting away the final $`A`$ layer, retaining
projected pins too. The [abelian-top theorem](central-affine.md)
applies to $`T`$ at integer width $`r+p-1`$, since its bottom has exponent
$`p`$. This counts blocks by combining their top and bottom groups
separately and treating a row as a cylinder. Thus $`T`$ has a solution.
Moreover if the current width is $`W+r+p-1`$, every surviving tuple
through $`W`$ projects to a genuine $`T`$ solution on its context, by
another slice at this tuple. Equivalently, its projection belongs to
the corresponding projection of the solution set of $`T`$.

Choose a solution of $`T`$ as origin, translating each $`x`$ and $`w`$
coordinate. Lift each cyclic top of order $`q`$ to $`C_{p^3}`$ by the
natural reduction, allowing all choices of the third digits.
Retain all elementary groups as they are. Write $`\widetilde T`$
for the resulting system. Extend the quotient Mal'tsev law by
using the group heap on the lifted tops and evaluating $`f`$ on
their reductions. The solution set is closed under this law.
Use the binary sum $`m(t,0,t')`$ on the lifted quotient and associate
longer sums to the left.

In the rest of the proof use $`O=\mathbb Z_p`$. Compatible tables will
be taken on true projections of the solutions of $`\widetilde T`$.
The given witness at the empty pin gives these through width $`W`$
by projection, choosing any individual lift of each cyclic label.
It has mass one. At each context $`C`$ let $`T_C`$ denote the projected
quotient solution set before lifting the cyclic letters, $`R_C`$ its
top projection, and $`Y_C`$ the full lift of $`R_C`$.
The set $`R_C`$ is a subgroup by the heap law. For a row the middle
conditions on $`T_C`$ have form

```math
B_C w=s_C(x),\quad x\in R_C,
```

with $`B_C`$ a linear map, since all middle fibers are translates
of a fixed subspace $`K_C`$ by the
[row structure argument](vector-growth.md#row-structure). The defect
of $`s_C`$ under addition is $`B_C`$ applied to the tuple of
$`f_i(x_i,0,y_i)`$ on the row. For later use put $`B_*`$ equal to the
vertical stack of the $`B_C`$ on the original rows, extending by zero
elsewhere. The kernel $`K`$ of $`B_*`$ is the common middle direction
for solutions of the whole system over any fixed admissible top.

## The final obstruction

Assume for contradiction there is no solution. Each final row fiber
is a coset of a common subspace in the $`A_i`$. Over global solutions
$`t`$ of $`T`$ take the tuple of row coset labels, in the product of the
row quotients modulo the image of all global bottom choices. Its image
is affine, because all $`g_i`$ cancel in this quotient under the Mal'tsev
operation. Since it omits zero, some linear functional is constantly
one there. Thus we have row functions $`h_C:T_C\to F`$ and character
equations $`\sum_{i\in C}\lambda_{Ci}a_i=h_C(t_C)`$ for legal bottom lifts of these tuples,
with $`\sum_{C\ni i}\lambda_{Ci}=0`$ at every variable, and

```math
\sum_C h_C(t_C)=1
                 \quad\text{on every global solution of }T.
```

Choose integral lifts of all coefficients in bases of the bottom spaces,
retaining the cancellations exactly. Quotient defects of $`h_C`$ are
sums of the corresponding $`\lambda_{Ci}g_i`$ by compatibility.

For each row we claim a decomposition modulo $`p^2`$

```math
p h_C(x,w)=\sum_{i\in C}\widetilde\lambda_{Ci} q_i(x_i,w_i)
                  +G_C(x)+pL_C(x)w,                              \tag{1}
```

where $`q_i`$ depends only on $`i`$. Moreover each entry of $`pL_C(x)`$
is a sum of constants and unary functions modulo $`p^2`$.

To see this write $`w=w_C^0(x)+R u`$, with columns of $`R`$ a basis of
$`K_C`$. Use the defect of $`h_C`$ on the triple $`((0,Rk),0,(x,w))`$,
then differentiate in $`k_j`$ at zero. In reduced polynomial coordinates
on $`k`$ and $`u`$ this gives

```math
\partial_{u_j}h_C(x,w_C^0(x)+R u)=b_j+
      \sum_i\lambda_{Ci} R_{ij} d_i(x_i,w_i),
```

where $`b_j`$ is constant and $`d_i`$ is the derivative of
$`g_i((0,l),0,(x_i,w_i))`$ with respect to $`l`$ at zero. No reduction in
$`k`$ is needed after substituting the single linear form $`R_i k`$.
Write $`d_i=H_i'(x_i,w_i)+c_i(x_i)w_i^{p-1}`$, differentiating in $`w_i`$,
with $`H_i(x_i,0)=0`$ and degree below $`p`$ in $`w_i`$. Comparing the
coefficient of $`u_j^{p-1}`$ gives
$`\sum_i\lambda_{Ci}R_{ij} c_i(x_i)=0`$ throughout $`R_C`$.

Use Teichmüller representatives modulo $`p^2`$ for field variables,
so $`\widehat a^p=\widehat a`$. Use any fixed coefficient lifts to
evaluate $`\widetilde c_i(x_i)`$ by its reduced polynomial on these
representatives. Take $`q_i=p H_i+\widetilde c_i\widehat w_i^{\,p}`$.
To integrate, expand

```math
\frac{(\widetilde w^0_i+\sum_j\widetilde R_{ij}\widehat u_j)^p
       -(\widetilde w^0_i)^p-\sum_j\widetilde R_{ij}^p\widehat u_j^p}{p}
```

over the integers, using any lifts of $`w_i^0,R_{ij}`$. On reduction
this polynomial has derivative
$`R_{ij}w_i^{p-1}-R_{ij}^p u_j^{p-1}`$. The extra terms cancel by the
preceding coefficient identity. The resulting primitives in $`u`$ are
reduced, hence leave just a constant in $`u`$. On multiplying by $`p`$
and using the independence of $`p`$-th powers from choices of lifts
modulo $`p^2`$, the residual coefficients of $`\widehat u_j`$ are

```math
p b_j-\sum_i\widetilde\lambda_{Ci}\widetilde R_{ij}^{\,p}
                            \widetilde c_i(x_i).
```

These are divisible by $`p`$. Substitute a fixed linear left inverse
$`u=J_C(w-w_C^0(x))`$ to get $`L_C`$ and absorb the remaining terms
into $`G_C`$. This proves the decomposition, with the stated form
for the coefficients. Here $`w_C^0`$ can be any section on the
original row top. Once $`L_C`$ and $`G_C`$ are fixed the formula holds
for every middle lift on the row.

The [vertical decomposition](graded-derivatives.md) gives
the required estimates and writes

```math
G_C=P_{0,C}+p F_C\bmod p^2
```

on the lifted row $`Y_C`$, where the notation there is $`P=G_C`$ and
$`G=F_C`$. The $`P_{0,C}`$ are sums of integral chart polynomials in
digits of weights one and $`p`$ of degree at most $`20q`$, together with
unary terms cancelling over the rows by compatibility. Each field
remainder $`F_C`$ has the first-difference bound (H′) there.

For a compatible system $`\beta`$ of mass zero on $`\widetilde T`$
put

```math
\mathcal H(\beta)=\sum_C\langle h_C,\beta_C\rangle\in F,
```

forgetting the third digits in this evaluation. If $`\beta`$ is a
global measure this vanishes by the constant obstruction.

## Subtracting a global measure

For a row top $`Y_C`$ use the digits and readings of
[lifted charts](lifted-charts.md). Low digits have weight one.
Second ambient digits and readings of types 2 and 3 have weight
$`p`$, and third ambient digits weight $`q`$. We say that a top measure
is matched at this context if its mass is zero and it annihilates
the following tests.

* Modulo $`p`$, allow two distinguished lifted letters and markers
  of total weight at most $`2000p`$, with total weight below $`2q-p`$.
* Modulo $`p^2`$, allow one distinguished original letter and
  additional ambient digits of total weight at most $`2000p`$, with
  total weight below $`q`$. Use Teichmüller representatives.
* Modulo $`p^3`$, take all polynomials of degree at most $`100p`$
  in lifted ambient low digits.

The chart readings in this list are those defined on the one row
under consideration. Let $`R`$ be a sufficiently large absolute
constant times $`r+p`$. We take $`W`$ a sufficiently large absolute
constant times $`R+p`$. We may add to $`T`$ as rows the true
projections on every context of at most $`R`$ blocks. This leaves
the solution set unchanged. Use [mixed interpolation](mixed-interpolation.md)
and the [extra low condition](divided-power.md#availability-of-the-extra-low-condition)
with this enlarged row list. The width $`W`$ suffices to give one
global measure of mass one on lifted solution tops matching the
given top projections for all the listed observations. Here the
input tables on true projections extend to the lifted instance
with all the added legal rows. Take any middle completion for
each top in that measure. Subtract the resulting global tables
from our given tables to get $`\beta`$ of mass zero, with matched
top projection $`z`$ at every context through $`R`$.
Then $`\mathcal H(\beta)=-1`$, since the given bottom equations
and unary compatibility give zero for the original system and
the global measure has mass one.

For any mass-zero system we can make its top projection transform
by the Teichmüller character. For $`a\in F^\times`$ choose a positive
integer $`k\equiv[a]\bmod p^3`$. Push the system forward by taking
the left-associated sum of $`k`$ copies of each label. Weight that
image by $`[a]^{-1}/(p-1)`$ and sum over $`a`$. Each operation preserves
solutions on the quotient. It multiplies the top by $`[a]`$ and
multiplies the obstruction evaluation before weighting by $`a`$.
Indeed the additive defect of each $`h_C`$ is a constant plus a sum
of unary functions with coefficients $`\lambda_{Ci}`$. At each step
these functions cancel across rows by compatibility and the constant
by mass zero. The averaging therefore preserves $`\mathcal H`$ and
gives a top measure sent to $`[a]`$ times itself by multiplication
of the labels by $`[a]`$. All matches persist since each digit
transforms by its unit character. Apply this averaging to $`\beta`$
and continue to write $`z`$ for its top projection.

## Cyclic splitting with a common table system

We will use the following construction twice. Let $`H`$ be an absolute
constant times $`r+p`$ chosen sufficiently large below. For a desired
output width $`B\ge 2r`$, suppose a compatible mass-zero system
$`\beta`$ on true projections of $`\widetilde T`$ is given through
width $`H+5B`$. For each context $`C`$ of at most $`2r`$ blocks the result
will include a separate local table $`\theta_C`$ and also a common
compatible system $`\theta`$ through width $`B`$. Write $`\theta|_C`$
for the projection of this common system.

Let $`U`$ be the $`O`$-module of compatible systems of arbitrary
mass through $`B`$ on true projections of $`\widetilde T`$. It is a
direct summand of the sum of the free modules on the context
alphabets, since it is the kernel of linear equations with free
target. Thus its dual consists of sums of observations each on
at most $`B`$ blocks. A form has cost $`h`$ if it has such a representation
using at most $`h`$ blocks per observation. Choose a basis of $`U^*`$
adapted modulo $`p`$ to these costs, by successively adding reduced
basis elements of each cost, lifting each with that cost. Thus
a form of cost $`h`$ equals a combination of basis forms of cost
at most $`h`$ plus $`p`$ times a form of cost $`B`$.

Let $`m`$ denote $`\beta`$ truncated to $`B`$. On tuples of $`p`$ basis
forms of total cost at most $`H+4B`$, specify a symmetric tensor
in $`U^{\otimes p}`$ by

```math
Z=m^{\otimes p}-M_p,
```

where $`M_p`$ is the joint expectation of their product under $`\beta`$.
This means expanding the chosen representative sums and using the
tables on unions of scopes. Set the unspecified coordinates to zero.
Replacing a representative by another of the same cost leaves the
joint evaluation unchanged. Indeed after fixing the other observations,
retaining their labels on each union before marginalizing gives a
compatible system through $`B`$, of width expenditure at most $`H+5B`$.
The same argument permits any replacement of a form by a sum of forms
equal on $`U`$, whenever the other costs total at most $`H+4B`$.
All pure coefficients of $`Z`$ are multiples of $`p`$, since the mixed
terms in each $`p`$th power of a sum have coefficients divisible by
$`p`$ and Frobenius fixes field values.

Use $`N=1+\sigma+\cdots+\sigma^{p-1}`$ with $`\sigma`$ the cycle of slots.
Split $`Z=N\Xi`$ over $`O`$, assigning the common coefficient of a nonconstant
orbit to one member and dividing pure coefficients by $`p`$. Project $`\Xi`$
in all slots to $`C`$, giving $`\Xi'_C`$. We require a local split

```math
N\Xi_C=Z_C=\beta_C^{\otimes p}-\operatorname{diag}_*\beta_C .
```

For any tuple of local observations with total cost at most $`H`$
apart from $`l\le3`$ arbitrary slots, the discrepancy
$`Z_C-N\Xi'_C`$ evaluates to zero modulo $`p^{4-l}`$. Pull them back
to $`U^*`$ and expand by the basis rule. Each extra arbitrary slot
brings a factor $`p`$, so every term not yet divisible by $`p^{4-l}`$
has at most three arbitrary slots altogether. The remaining costs
sum to at most $`H`$. The joint values on the original observations
are those of the diagonal table. The replacement rule preserves
these equalities as the factors are expanded, since the other
costs never exceed $`H+4B`$, even for the first omitted terms with
four arbitrary slots.

Choose a separate basis on the local table dual, again adapted
modulo $`p`$ to observation cost. Split the discrepancy there by
the same orbit rule. Its pure evaluations are multiples of $`p`$
by Frobenius and the definition of $`N`$. The split evaluates to zero
modulo $`p^3`$ on all products of observations with total cost at most
$`H`$. Indeed in the local basis the preceding estimate loses at most
one power of $`p`$ in splitting. For general observations each extra
arbitrary basis factor contributes the compensating factor $`p`$.
Adding the split to $`\Xi'_C`$ gives the required $`\Xi_C`$.
All local and common split tensors have mass zero. For the common
tensor this follows by testing the identity $`N\Xi=Z`$ on constants,
including the constant in the chosen basis. For the local tensors
use $`N\Xi_C=Z_C`$.

Define

```math
\theta_C=(+)_*\Xi_C-\sum_{j=1}^p(\mathrm{pr}_j)_*\Xi_C-\beta_C .
```

Perform the same construction using $`\Xi,m`$ on all contexts
through $`B`$, yielding $`\theta`$ since addition preserves solutions.
Both have mass zero. Their evaluations on a test $`L`$ on a context
$`C`$ agree modulo $`p^3`$ whenever

```math
L(t^1+\cdots+t^p)-\sum_j L(t^j)
```

is a sum of products of observations of total cost at most $`H`$
per product. For tests modulo a lower precision we need this
representation only at that precision.

In particular the common score satisfies

```math
\mathcal H(\theta)=-\mathcal H(\beta),
```

and the sum over the original rows of the local pairings with
$`h_C`$ equals this same value. For the common system use the
additive defect of $`h_C`$ as above. For the local tables the
defects in the sum of $`p`$ inputs use at most one block in each
slot per summand, so the same conclusion follows. For the top
marginal of each local $`\theta_C`$ we have the exact formula

```math
D(z_C)=\frac{z_C^{*p}-\Psi z_C}{p},
```

where powers use convolution and $`\Psi`$ multiplies top labels by
$`p`$. Indeed the top sum minus the separate projections is cyclically
invariant as an operator. Apply it to $`N\Xi_C=Z_C`$, using the zero
mass of $`\beta_C`$, and divide by $`p`$.

### Matches carried through the first split

If $`z_C`$ is matched, so is the top of $`\theta|_C`$ for all
$`C`$ through $`2r`$ blocks. We verify this in two steps.

First the [divided-power lemma](divided-power.md) gives the field
matches for $`D(z_C)`$. Each test has weighted chart degree below
$`2q-p`$ by the character formulas. In particular an additive reading
has degree at most $`p`$. For a type 3 reading its first digit has
weight one, so a hidden generator enters the underlying character
with coefficient divisible by $`p`$, and its second digit has weight
at most $`p`$. Actual lifted unary letters use order at most $`p^3`$
and a hidden generator also enters those with coefficient divisible
by $`p`$, so they too preserve weight. Vanishing of coefficients in
the Teichmüller parameter basis through a grade gives the same
vanishing for binomial moments by triangularity. The precision-two
matches follow from part 3 of that lemma.
For the precision-three matches use a polynomial of degree below
$`4p`$ congruent to $`[a]`$ modulo $`(X-a)^4`$ for every standard digit
$`a`$. It exists by the Chinese remainder theorem and gives the lift
of a residue modulo $`p^4`$. On a sum of low inputs it equals the
linear sum of their Teichmüller lifts plus $`p`$ times a reduced
polynomial of degree at most $`4p`$ by interpolation. Substitution
in our low test on the sum therefore costs at most $`112p`$ degrees
modulo $`p^4`$, since at most three corrections contribute. At least
four slots in every monomial integrate to zero modulo $`p`$ by the
field match for large $`p`$. The $`\Psi`$ term integrates to zero
exactly since the low input vanishes and $`z_C`$ has mass zero.
The formula for $`D`$ proves the desired match.

Second all these tests transfer from $`\theta_C`$ to $`\theta|_C`$
by the cost rule. Each distinguished unary at a sum costs at most
$`p`$ observations. Low factors cost one apiece after expanding
linearly, with at most $`12p`$ extra cost in total for lifting
corrections if needed. Each ambient second digit on a sum can
always use all $`p`$ slots, with one block each. The number of
such additional digits is bounded by $`2000`$. The same bound
applies to occurrences of type 2 and 3 readings, which need
only field precision. An additive reading costs one whole context
in a single slot per summand. A type 3 reading uses also a carry
of total degree at most $`p`$ in low linear forms across the slots.
This proves the transfer with $`H=O(r+p)`$.

Finally for a row $`C`$ let $`B_C^\circ`$ be the
[singular-grade test](singular-grade.md) of its field remainder
$`F_C`$. Its additive difference on $`p`$ inputs has cost $`O(r+p)`$
modulo $`p^2`$, so its evaluation on the top of $`\theta|_C`$ equals
that on $`D(z_C)`$ modulo $`p^2`$. By parts 1 and 2 of the
divided-power lemma and property 1 of that test, this evaluation
is zero modulo $`p^2`$.

## The second split

Choose $`H\ge2r`$ to cover all the preceding estimates and the cost
$`2p`$ below. Its implied constant is absolute. We need the matches
only on contexts through $`2r`$ blocks in both splits, so choose
$`R\ge 2r`$. Use output width $`B_1=H+5(2r)`$ in the first split and
$`2r`$ in the second. Taking $`W\ge H+5B_1`$ also covers the first
split. All these requirements fit the stated asymptotic bound.

The first common system $`\theta`$ has score one. Average it by the
Teichmüller units again. This retains the matches on every context
through $`2r`$ and does not change the score. It also retains the
zero pairings with $`B_C^\circ`$ modulo $`p^2`$. Indeed this test is
a pairing with the actual integral parameter coefficients of grade
$`q`$ modulo $`p^2`$ by the overflow calculation in the singular-grade
proof. Under a unit $`[a]`$ all those coefficients scale by
$`[a]^q=[a]`$, since each $`w_j`$ is one modulo $`p-1`$.

Let $`\xi`$ be the top projection of the averaged system. Apply the
second split to that system, writing $`\eta`$ for the new common
system and $`\eta_C`$ for its local tables. We have

```math
\sum_C\langle h_C,\eta_C\rangle=-1\quad\text{over }F,
 \qquad \text{top}(\eta_C)=D(\xi_C).
```

But on each original row the [Hasse calculation](graded-derivatives.md)
reduces the pairing of $`F_C`$ against $`D(\xi_C)`$ to the singular
term. By property 2 of the singular-grade test this equals

```math
-\langle B_C^\circ,\xi_C\rangle/p=0
                            \quad\bmod p.
```

For $`P_{0,C}`$ use the divided-power lemma on its polynomials
and cancel the unary terms across rows by compatibility of
$`D(\xi_C)`$. This proves

```math
\sum_C\langle G_C,\eta_C\rangle=0\pmod {p^2}.
```


### The middle term

Sum the vertical formula against $`\eta_C`$. Its unary terms cancel
by agreement modulo $`p^2`$ on unary functions with the common
system $`\eta`$. For the middle contribution put $`L=\sum_C L_C`$,
extending each by zero on the other positions. The formula for
the vertical coefficients shows that every entry of $`pL_C`$ is
a sum of constants and unaries modulo $`p^2`$. Thus $`pL_Cw`$
can be tested on the common system as well. Expand each scalar
product using fixed integral lifts of the middle values, which
is legitimate because $`pL_C`$ is divisible by $`p`$. Each summand
is a product of at most two unaries, costing at most $`2p`$ at the
split.

For any $`k\in K`$ the sum $`Lk`$ evaluates to zero against the
common system even after multiplication by any one middle value.
To see this, compare the vertical formula for $`w+k`$ with that for
$`w`$. On a row the difference of $`h_C`$ is $`h_C(0,k_C)-h_C(0,0)`$
plus a sum of unary defects with coefficients $`\lambda_{Ci}`$,
by adding the fixed quotient tuple $`(0,k_C)`$. Therefore
$`pL_C k_C`$ equals a constant $`p(h_C(0,k_C)-h_C(0,0))`$ plus
unary terms with the lifted coefficients $`\widetilde\lambda_{Ci}`$,
including the differences of the $`q_i`$. These terms cancel across
rows even with the further middle test, by compatibility. The
constants sum to zero since $`(0,k)`$ and $`(0,0)`$ are both global
quotient solutions. All these pairings fit in $`2r`$ blocks.
Dividing the result by $`p`$ gives the assertion.

Choose a linear generalized inverse $`J`$ with $`B_* J B_*=B_*`$.
The columns of $`1-JB_*`$ belong to $`K`$. Consequently in expectation
we may replace $`pLw`$ by $`pLJB_* w`$. Use the middle equations
$`B_Dw=s_D(x)`$ in each summand. More precisely, test each term
in $`p L_C J B_D w`$ first on the common table for $`C\cup D`$,
with the corresponding columns of $`J`$ understood.
Switch to the local $`\eta_{C\cup D}`$ by the same two-unary cost
rule and then replace $`B_D w`$ there. It remains to test the
polynomials $`p L_C J s_D(x)`$ on $`D(\xi_{C\cup D})`$. On the chart
of this union, entries of $`s_D`$ have degree at most $`q`$ by the
same defect argument used in the vertical decomposition, and
entries of $`L_C`$ have degree at most $`2q`$ by the same lifted-digit
argument. They use only digits of weights one and $`p`$. Indeed
both are functions of the original top labels, whose charts
require just those digit levels, and the defining linear forms
and scalar vertical formulas can be evaluated in the union
chart. The grade bound on $`s_D`$ also follows directly from
first differences on this chart. Part 3 of the divided-power
lemma gives zero.

All terms in the vertical formula have thus cancelled modulo
$`p^2`$ except the left side, which pairs to $`-p`$. This contradiction
proves the theorem. $`\square`$
