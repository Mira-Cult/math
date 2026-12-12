# A scalar middle layer over arbitrary abelian tops

Fix an integer $`a\ge2`$ and take $`p`$ sufficiently large in terms of $`a`$.
As in [the four-factor theorem](four-layers.md), put
$`F=\mathbb F_p`$, $`O=\mathbb Z_p`$, $`q=p^a`$ and $`b=q/p`$.
The domains are $`V_i\times F\times A_i`$, with $`A_i`$ finite-dimensional
$`F`$-spaces and $`V_i`$ abelian groups. Use exactly the Mal'tsev operations,
preservation and block model of that theorem, with no bound on the
dimensions of the $`A_i`$.

**Theorem.** If each $`|V_i|`$ divides $`q`$, an integer stable family
through width $`O_a(r+b)`$ suffices for a solution. An arbitrary surviving
tuple on one block can be prescribed. This addresses the case of
an abelian top and a single scalar middle layer. The general
[central series bound](relative-taylor.md) allows further nonabelian
layers.

In fact the result holds whenever each site is either cyclic of
order $`q`$ or a product
of smaller cyclic groups with

```math
\sum_j(p^{s_j}-1)\le 2b-2,\qquad b=q/p,
```

where $`p^{s_j}`$ are its cyclic factor orders and $`s_j<a`$.
The order hypothesis implies the latter bound for every noncyclic
site by concentrating the sum of the exponents subject to the cap
$`a-1`$, using convexity. The same holds for smaller cyclic sites.

## Uniform lifting and normalization

At each site write the group as a product of cyclic groups. Lift
**every cyclic summand** to $`C_{pq}`$, taking full preimages and
allowing all digits above the original exponent freely. The quotient
operation uses the group heap on these lifted summands and the
original middle correction on their reductions. Its solution
projections are therefore the full lifts. The mean argument and
chart construction below apply unchanged, including the visibility
of all digits below weight $`b`$. For the initial mean one may lift
a completion of the original mean or apply [the abelian-top theorem](central-affine.md)
on this larger quotient.

Suppose towards contradiction that no solution exists through the given
surviving tuple. Use [the quotient reduction and obstruction](four-layers.md#true-quotient-projections)
through the vertical formula (1), including the row notation there.
First impose the prescribed pin and obtain true quotient projections
by slicing. Choose an origin at a quotient solution. Write $`T`$ for
the quotient instance before lifting, so the top projection $`R`$ of
a row of true $`T`$ solutions is a subgroup. For such a subgroup $`R`$ and its full lift $`Y`$, choose direct cyclic
coordinates $`X_j`$ with first weights $`w_j=\min(p^{h_j},b)`$ and orders $`N_j=pq/p^{h_j}`$
such that projection to each actual lifted label has coefficients
divisible by $`w_j`$ in these coordinates. Indeed choose first a basis
of the image on ambient low digits by pivoting on some of the actual
cyclic coordinates. The projection onto these cyclic coordinates is
surjective by reduction modulo $`p`$ and splits. On its kernel all
remaining coordinates are multiples of $`p`$. Divide them by $`p`$, recurse,
and increase their weights by a factor $`p`$ up to the cap $`b`$. The ordinary coordinates
of weight one are actual ambient cyclic pivots.

As before use field parameters $`t_j`$ and $`t`$ on the cyclic group
algebras, defined by projection to the Teichmüller character from
the ordinary augmentation generators. The parameter image under
a lifted cyclic projection is of the form

```math
v_{ij}=c_{ij}t^{w_j}
                +\sum_{h\ge1} c_{ijh}t^{w_j(1+(p-1)h)}.
```

Indeed split off the multiplication by $`w_j`$ and use Frobenius and
the Teichmüller action. For a monomial $`t^d`$ use weighted grade
$`|d|=\sum w_j d_j`$. Equivalently use graded digit weights
$`w_j,pw_j,p^2w_j,\ldots`$.

Call a site small if its original group is not cyclic of order $`q`$.
Every function of a small label has weighted chart degree at most
$`2b-2`$. Expand on products of individual cyclic binomials and use
the projection coefficient divisibilities above. Only chart digits
through weight $`b`$ occur.

## A weighted normalization lemma

Suppose $`s:R\to F`$ has additive defect a sum of arbitrary functions
$`f_i(x_i,y_i)`$ on the individual original letters, with the functions
zero on the axes. On each cyclic site of order $`q`$ pair $`f_i`$ as a bilinear form $`D_i`$ on the
augmentation ideals of $`F[C_q]`$. On a lifted label set

```math
Q_i(t^n)=D_i(t^b,t^{n-b})\qquad (b\lt n\lt q+b),
```

and set the other coefficients to zero. On small sites take $`Q_i=0`$. Then

```math
s=\sum_i Q_i+H,\quad \deg H\le 3b-1
```

on $`Y`$. Here degree is in the weighted chart just specified.

Take a monomial of total weight $`D\ge3b`$, distinguishing individual
parameter occurrences, all of weight at most $`b`$.
Select a pool of occurrences of total weight $`2b-e`$, each divisible
by $`e`$, for some power $`e\le b`$ of $`p`$. Indeed choose $`e`$ so that the
total of weights above $`e`$ is less than $`2b`$ and of weights at least
$`e`$ is at least $`2b`$. Take all higher weights and enough occurrences
of weight $`e`$. For any subpool $`A`$ of weight $`b`$ split the monomial
into its $`A`$ and complementary parts and evaluate $`s`$ by its defect.
There are $`\binom{2b-e}b=1\bmod p`$ such choices by Frobenius and
Lucas. The small-site contributions vanish since the second input has
weight at least $`2b`$. In a fixed cyclic letter expansion on a cyclic site
of order $`q`$ choose per occurrence
a term of exponent $`w_j(1+(p-1)u_j)`$ and put $`M=\sum w_j u_j`$
with repetitions. The contribution uses exponents
$`b+(p-1)m_A`$ and $`D-b+(p-1)(M-m_A)`$ in the two arguments of $`D_i`$,
where $`m_A=\sum_{j\in A} w_j u_j`$.

Now in $`F[z]`$ one has

```math
\sum_A z^{m_A}=1+\sum_A\prod_{j\in A}(z^{w_j u_j}-1).
```

On expanding each $`z^{w_j u_j}`$ as one plus its difference, a
selection of total weight $`0<l<b`$ from the pool has multiplicity

```math
\binom{2b-e-l}{b-l}=\binom{2b/e-1-l/e}{b/e-l/e}=0
                                          \pmod p .
```

The first equality modulo $`p`$ is by Frobenius since all remaining
weights are powers of $`p`$, and the second binomial vanishes by Lucas.
Every nonzero extra product in the identity is divisible by
$`(z-1)^b=z^b-1`$, since $`(z^{w_j u_j}-1)`$ is divisible by
$`(z-1)^{w_j}`$. Its degree is at most $`M`$. Thus every monomial in
that product has exponent $`m\ge b`$ or $`m\le M-b`$. Either the first
input exponent is at least $`bp=q`$ or the second is at least
$`D-b+(p-1)b\ge q`$. These terms vanish. The constant one in the
identity gives exactly the contribution to $`Q_i`$ on the lifted
monomial, including when it is zero by degree. This proves the lemma.

## Projecting to the top weight

All first differences of $`s`$ have degree $`\le q-1`$ in these charts
because each old unary digit of weight $`p^j`$ has weight at most
$`p^j`$ there. Indeed, in binomial coordinates in the field
a generator contributing to an actual label with coefficient
divisible by $`w_j`$ sends $`t_j`$ to powers of degree at least $`w_j`$.
Hence $`s`$ itself has degree $`\le q`$. On a monomial of weight above
$`q`$, split off a factor of least weight. Its weight divides the total
and $`q`$, so the remaining weight is at least $`q`$.

For vector-valued $`s`$ giving middle equations $`B w=s(x)`$ with
defect $`B f`$, the normalization lemma yields a section $`Q+H`$
using a fixed right inverse on the residual in the image of $`B`$. In this notation the unary $`Q_i`$
is made from the individual scalar correction $`f_i`$ before applying
$`B`$, so it depends just on the site.
Project each $`Q_i`$ to chart weights $`\le q`$. The vector removed
is in $`\ker B`$, since $`B Q=s-BH`$ has degree at most $`q`$.
For its form at a cyclic site of order $`q`$ write the actual projection as

```math
\tilde x_i=x'_i+pL_i,\qquad
            x'_i=\sum_j w_j[c_{ij}]X_j .
```

The normalized character is well defined because a chart generator
of order less than $`pq/w_j`$ has $`c_{ij}=0`$. The character
$`L_i:Y\to C_q`$ also preserves degree, as each projection coefficient
of $`\tilde x_i-x'_i`$ is divisible by $`p w_j`$.
Modulo $`p`$ the normalized projection sends each parameter exactly
to $`c_{ij}t^{w_j}`$.

Expand $`Q_i`$ in field binomials of index $`d<q+b`$. The shift formula

```math
\binom{x'_i+pL_i}d=
       \sum_{k\le d/p}\binom{x'_i}{d-pk}\binom{L_i}k
```

uses marker weight $`k\le b+b/p`$ in chart digits of weights at most
$`b`$. As in [the homogeneous projection](graded-derivatives.md#teichmuller-parameters-and-normal-forms), projecting a normalized unary times a
marker to grade $`n`$ gives a sum of products with joint weight at most $`n`$
and neither individual weight increased. Indeed expand the marker
in dual parameters $`t^a`$. On a homogeneous input $`t^m`$ of grade $`n`$,
take the coefficient of $`s^a`$ in the projected product for the map
$`x\mapsto(x'_i,x)`$. This gives only functionals

```math
\binom m\delta c_i^{m-\delta}
                \quad (\delta\le a)
```

of joint weight $`n`$, since the residual unary parameter has degree
$`n-|\delta|`$. These are dual Hasse differentiations of a normalized
unary of that degree. In the binomial representation their markers
are products of $`\binom{X_j}{d_j}`$ with $`d_j\le\delta_j`$, by the
same formal expansion as there. The chart digits used
remain of weights at most $`b`$ because each input marker has this
property.

The only pure unary of weight $`q`$ which need be retained comes from
the original $`Q_i(t^q)`$. In fact for $`k>0`$ the marker
$`\binom{L_i}k`$ vanishes at zero. Thus every dual parameter used
for it has $`a\ne0`$, and at least one $`\delta_j>0`$ is needed to
produce $`s^a`$ in the expansion. Undoing normalization by $`-pL_i`$
increases marker weight by at most $`b`$, without increasing total
weight. A unary of weight $`q`$ has only a constant multiple of the
last digit plus original-label terms. Altogether the middle section
has the form

```math
w_i^0=a_i t_i+\sum_\nu U_{i\nu}(x_i)H_{i\nu} .              \tag{S}
```

Here $`a_i=0`$ at a small site. Elsewhere $`t_i`$ now denotes the highest digit of $`\tilde x_i`$,
$`a_i`$ is independent of the row, $`U_{i\nu}`$ uses just the original
label $`x_i`$, and each $`H_{i\nu}`$ has weight at most $`3b`$ using
chart digits of weights through $`b`$. Each product has weight at most
$`q`$. This conclusion is the analogue of (S) in [the graded calculation](graded-derivatives.md#a-middle-section-of-controlled-degree).
At a small site the section uses only chart markers, of weight
at most $`3b-1`$.

## Clearing chart coefficients

For every context on at most $`2r`$ blocks let $`Y`$ be the lifted top
projection of the true solutions. Use the chart coordinates $`X_j`$,
orders $`N_j`$ and first weights $`w_j\le b`$ above. The
following visibility condition suffices. For $`w_j<b`$, the digit of
index $`d`$ in $`X_j`$, starting at zero, is a field polynomial in the
individual ambient digits of ordinary degree at most $`w_j p^d`$.
Extend the character $`p^{h_j}X_j`$
to the ambient lifted cyclic product with values in $`C_{pq}`$.
This extension exists by abelian character extension and the
exponent bound. The requested digit is the $`(h_j+d)`$th digit of
the ambient character. Its degree bound follows by binomial
expansion in base $`p`$. At weight $`b`$ and above any whole-context observation is allowed.

## The error ideal

Write $`T_j=[e_j]-1`$ in $`O[Y]`$, $`I`$ for the augmentation ideal
and $`I_w^L`$ for the span of all products $`T^\alpha`$ with
$`\sum_j w_j\alpha_j\ge L`$, before any reduction of powers.
This is an ideal. Set

```math
J=\sum_{j,k\ge1}p^k T_j^{\lceil N_j/p^k\rceil}O[Y],
                  \qquad E_L=J+I_w^L.
```

In the sum $`j`$ runs over all chart coordinates and $`k\ge1`$.
In particular $`p^{a+1}I\subset J`$. Also $`T_j^{N_j}\in J`$ by
expanding $`(1+T_j)^{N_j}=1`$, since
$`v_p \binom{N_j}m\ge \log_p N_j-v_p m`$ for $`0<m<N_j`$.
The ideals can equivalently be defined using the Teichmüller
parameters $`t_j`$ in place of the $`T_j`$, because they differ by units.
All series substitutions converge in the group ring, whose
augmentation ideal is nilpotent modulo $`p`$.

For the divided power $`D(z)=(z^p-\Psi z)/p`$, where $`\Psi`$ acts
by multiplication by $`p`$ on $`Y`$, one has

```math
D(J)\subset J,\qquad D(E_L)\subset E_L .
```

To see the first inclusion it is enough to check generators since
the mixed terms in $`D`$ of a sum are integral products, and
$`D(uv)=D(u)v^p+\Psi(u)D(v)`$. For a generator $`u=p^k T_j^m`$ use
$`\Psi T_j=T_j^p+p\Theta_j`$, where $`T_j`$ divides $`\Theta_j`$.
The pure coefficient at $`T_j^{pm}`$ is a multiple of $`p^{k-1}`$,
hence gives an element of $`J`$, also for $`k=1`$ by $`T_j^{N_j}\in J`$.
Every other term is divisible by $`p^k T_j^m`$. For $`I_w^L`$ both
the mixed terms and the expansions on each monomial preserve at
least weight $`L`$. This proves the inclusions. They also imply
that $`D(z+e)\equiv D(z)\bmod E_L`$ for $`e\in E_L`$.

For $`L=Cb`$ with $`C>3`$ fixed the stronger estimate

```math
D(E_L)\subset J+I_w^{(C-2)q}+p^2 I                 \tag{1}
```

holds. Indeed the mixed terms between monomials in $`I_w^L`$ have
weight at least $`pL`$. On a monomial, using $`h`$ of the correction
terms $`p\Theta_j`$ in expanding $`\Psi`$ leaves a factor $`p^{h-1}`$
and weight at least $`p(L-hb)`$. Thus $`h\ge3`$ or the weight is
large enough. The pure terms and coefficients cause no further
loss. Mixed terms with $`J`$ are in $`J`$.

## Width and transfer

Use the cyclic split of [the four-factor theorem](four-layers.md#cyclic-splitting-with-a-common-table-system) to make a common mass-zero
system $`\theta`$ out of a common mass-zero system $`\beta`$, both
on true quotient projections. Use precision $`K_0=a+1`$ in place
of three in the transfer rule. This costs input width
$`H+(K_0+2)B`$ for common output width $`B\ge2r`$. Specify the
common moment tensor up to total cost $`H+(K_0+1)B`$, so that
the discrepancy for tests of cost $`H`$ with $`l\le K_0`$ arbitrary
slots is zero modulo $`p^{K_0+1-l}`$. Splitting loses at most one
power, as in that proof. Here the score is $`\mathcal H`$ of [the obstruction](four-layers.md#the-final-obstruction),
and changes sign. On every
$`2r`$-block context the local split has top projection exactly
$`D(z)`$ for the input top measure $`z`$.

With $`L=Cb`$ one may choose $`H=O_{C,a}(r+b)`$ so that the top
measure $`z'`$ of the common output satisfies

```math
z'-D(z)\in E_L.                          \tag{2}
```

For this, use the integral basis of powers $`T^\alpha`$ below
the individual orders. Transfer the coefficient of every such
monomial with $`\sum w_j\alpha_j<L`$ modulo $`p^K`$ whenever

```math
p^{K-1}\alpha_j\lt N_j\quad\text{for all }j.
```

The constant term agrees exactly by mass. Each other $`K`$ required
is at most $`K_0`$. These coefficient conditions suffice for (2)
by the definition of $`J`$.

The coefficient test on a label is
$`\prod_j\binom{X_j}{\alpha_j}`$. Modulo $`p^K`$ it is independent
of the representatives since the positive coefficients of
$`(1+T)^{N_j}`$ through degree $`\alpha_j`$ are all divisible by
$`p^K`$. Thus on a sum of $`p`$ labels expand the product by the
binomial formula, distributing indices across the slots. Modulo $`p`$
each resulting factor is a product in digits of the indicated
coordinate by Lucas. In slots of total weight less than $`b`$ these
have the given visibility with ordinary degree at most that weight.
Use lifted polynomial representatives term by term. In all other
slots use arbitrary whole-context observations, paying at most
$`C`$ such costs. The corrections in the small slots each carry a
factor $`p`$, so at most $`K-1`$ contribute and they too can use a
whole context. This gives total cost at most
$`Cb+2(C+K)r`$ as needed. Individual projections also fit.

## Entering the ideal

The initial mass-zero residual can be taken to have top mean zero.
Indeed apply the proof of [the abelian-top theorem](central-affine.md)
on the quotient instance $`T`$ to the given mass-one tables. That proof
lifts their actual system of unary top means to a solution of the
quotient. Lift freely to the means of the lifted cyclic labels,
then subtract this global point mass. Centering at any quotient
solution does not affect a mass-zero mean. On each $`Y`$ the resulting
$`z`$ belongs to $`I^2`$ since the classes of the $`T_j`$ generate $`I/I^2`$
and are killed by $`N_j`$ there. This uses only the zero mean in
the ambient product, since $`Y`$ embeds there.

For $`M>0`$ use the unweighted filtration

```math
W_M=\sum_{d\ge2,\ v\ge0,\ (d-1)p^{v/2}\ge M} p^v I^d .
```

Then $`D(W_M)\subset W_{\sqrt p M}`$. For a product of $`d`$
augmentation factors with coefficient $`p^v`$ times a unit, the
terms with $`h\ge1`$ corrections in expanding $`\Psi`$ belong to
$`p^{v+h-1}I^{p(d-h)+h}`$. At $`h=1`$ this gains a factor $`p`$
in the defining bound, and at $`h\ge2`$ it gains at least
$`\sqrt p`$. The pure term at $`h=0`$ lies in $`I^{pd}`$ when $`v=0`$
and in $`p^{v-1}I^{pd}`$ otherwise, again sufficient. For mixed
products of $`p`$ terms with indices $`(d_i,v_i)`$ use

```math
(\sum_i d_i-1)p^{\sum_i v_i/2}
            \ge\sum_i(d_i-1)p^{v_i/2}\ge pM.
```


Apply $`3a+4`$ common splits successively using (2).
Modulo $`E_L`$ the output on every chosen context is congruent
to the same number of exact $`D`$ iterations. The latter belong to
$`W_{p^{(3a+4)/2}}\subset E_L`$ for $`p`$ sufficiently large. Indeed terms
with $`v\ge a+1`$ lie in $`J`$, and every remaining $`d`$ is at least $`L`$.
Thus the top measure lies in $`E_L`$ on all these contexts. Any
fixed further splits preserve this assertion, and Teichmüller
averaging preserves it as the ideals are invariant under units.
The total width is $`O_{a,C}(r+b)`$ for any fixed number of further
splits using this bound on $`H`$.

## Coarse derivative estimate

In [the graded calculation](graded-derivatives.md#choice-of-integral-low-part) use the section (S)
above, with $`a_i`$ the constant coefficient of the
last digit and markers of weight $`\le3b`$ in chart digits through
weight $`b`$. Use the same definitions $`P_0`$ and $`G=(P-P_0)/p`$.
The mod-$`p`$ reduction of $`P_0`$ factors through the original top
projection, by the vertical formula. Its polynomial terms have
degree at most $`4q`$ in digits of weight at most $`b`$, apart from
unaries which cancel across rows. Indeed a lifted digit of weight
at most $`b`$ under a degree-preserving field substitution incurs a
single correction of additional weight at most $`(p-1)b<q`$,
by taking the $`p`$th power and reducing. Similarly $`L`$ has weight
at most $`2q`$ in those digits.

Each first difference of $`G`$ is now a sum of marked products of
one lifted unary observation with a polynomial of weight at most
$`10q`$ in the same chart digits through weight $`b`$. To check this,
follow [the first variation](graded-derivatives.md#first-variation). Each term with
a field power of a fixed section entry through degree $`p`$ uses at most
$`p`$ marker factors and all its unary factors belong to that one letter.
The pure quotient for a lifted marker $`H`$ costs at most $`p\deg H\le3q`$,
that for a lifted original unary remains unary and linear $`L`$ terms
use just one further section entry. In the final division involving
$`W_i(x)-W_i(x+y)`$, the only last digit with a nonconstant argument
is multiplied by its constant $`a_i`$. Its unlifted difference factors
through the original unary, leaving a unary correction as before.
The remaining divisible numerator has degree at most $`4q`$ by
the preceding lift estimate. Thus the claimed coarse bound holds.
Converting to normalized letters adds at most $`q`$ marker weight and
uses no higher chart digits since
$`\binom{pL_i}k=0`$ in the field unless $`p\mid k`$, when the binomial
index for $`L_i`$ is $`k/p<q`$. This uses the projection coefficients
of $`L_i`$ being divisible by $`w_j`$.

Use $`K=12q`$ as the total marker allowance below. The [Hasse
projection lemma](graded-derivatives.md#consequences-for-homogeneous-components) remains valid because normalized parameters
map to $`c_{ij}t^{w_j}`$ exactly modulo $`p`$ and all allowed marker
digits factor through powers of $`p`$ with index at most $`b`$. Thus, on a grade $`n`$ every positive parameter derivative
of $`G`$ is a marked sum with total marker allowance $`K`$. By splitting
off any one parameter, $`\deg G\le pq+K+b<2pq`$.

Every original unary function from a
small site now counts as a chart marker of weight at most $`2b-2`$.
Products of powers on the **same** small label are still one such
function. For example a term involving $`p`$ copies of section markers
and an arbitrary unary uses at most $`3pb+2b\le4q`$ marker weight,
strictly within the stated $`10q`$ bound. The integrally lifted
correction for the $`c_i`$ and the chart estimate of $`L`$ again use that
a lift of a substituted digit incurs additional degree at most
$`(p-1)b`$. Thus all coarse derivative bounds are unchanged, with
a dummy identically zero normalized character for marker-only terms.

## Preparatory splits and tests

Take $`C=100`$ in the [preceding iteration](#entering-the-ideal) and prepare a mass-zero system
with score $`\pm1`$ and top measures $`z\in E_{Cb}`$ on all contexts
of at most $`2r`$ blocks. The initial subtraction can use the true
quotient projections by slicing at cost $`r+p-1`$ after the prescribed
pin, as in [the four-factor argument](four-layers.md#true-quotient-projections). Perform one further split with sufficiently
large $`H=O_a(r+b)`$, keeping both $`E_{Cb}`$ and the transfers below.
Write $`\xi`$ for the common top measure after this split.

First, $`\xi`$ kills every marked field test of total weight at most
$`10q`$ and marker weight at most $`200b`$. The local measure $`D(z)`$
kills them by (1) above, since $`J`$ is divisible by $`p`$.
Such a field test transfers to the common table because the unary
can be evaluated using at most $`p`$ blocks across the $`p`$ slots for an
actual letter. Reverting a normalized letter of weight at most $`10q`$
to an actual letter adds at most $`10b`$ marker weight by the binomial
shift formula. Each chart digit under addition expands without
weight increase, so the remaining cost is $`O(r+b)`$, including
the subtraction of the individual projections.

Second, apply the B construction of [the singular grade](singular-grade.md)
for all $`1\le d<2q`$, using $`\Phi=G_{pd}`$. No Teichmüller averaging
of the residual is needed because we allow all these grades.
The resulting integral coefficient test $`B^{(d)}`$ has coefficients
at $`t^\alpha`$ divisible by $`p`$ whenever some $`\alpha_j\ge N_j/p`$.
At precision two this test pairs with the actual parameter basis
by the overflow calculation, valid at every exponent. Hence it
kills $`J`$. It also kills $`I_w^{98q}`$ at that precision. Without
overflow all coefficients in the required grade vanish and any
overflow belongs to $`J`$. Thus it pairs to zero modulo $`p^2`$ against
$`D(z)`$ by (1) above. We show below that each test
transfers modulo $`p^2`$ to the common measure $`\xi`$.

## Modifications in the B construction

All arguments on the algebra remain valid with the following
parameters. Keep $`\delta_j<N_j`$ with $`w_j\delta_j<q`$ for the
individual orders in $`\chi_{i,\delta}`$. This encodes precisely
the restriction to chart digits of weight through $`b`$. For mixed
products of degrees summing to $`n<2pq`$, first expand any one
positive slot as in the remaining-grade argument of
[the graded calculation](graded-derivatives.md#the-remaining-grade). In the remaining $`p-1`$ slots at most
$`2pq/(10q)`$ reach weight $`10q`$ and at most $`12q/(200b)`$ reach
marker weight $`200b`$. The field test applies after homogeneous
projection. For the sum with one $`\Theta_j`$ in the formula for
$`D(\xi)`$, substituting $`p`$ times the argument reduces marker weight
to at most $`12b`$ and unary weight to at most $`q`$, while the single
derivative multiplier adds at most $`b`$. Thus it also pairs to zero.

For the pure products use the chart algebra $`A`$ and homogeneous
parts $`A_e`$ from [the singular grade](singular-grade.md), here
with the new $`N_j,w_j`$. The slot degree is $`d<2q<pq`$. A truncated monomial
in every individual slot used by the $`\chi`$ functionals has a coordinate
with $`w_jN_j<pq`$, hence $`c_{ij}=0`$ and $`\delta_j<N_j`$, so it
still vanishes integrally. On high product grades $`n-w_j`$
possibly reaching $`pq`$, the expansions of a first derivative
use only $`\chi_{i,\delta}`$ with $`n-w_j-|\delta|<pq`$, by the
unary degree bound in the homogeneous projection. These vanish
modulo $`p`$ on truncated monomials. Indeed if $`m_k\ge N_k`$ with
$`w_k N_k=pq`$, either $`m_k-\delta_k\ge N_k`$ contradicts the
unary bound or $`\binom{m_k}{\delta_k}=0`$ in the field by Lucas.
This also applies to the expansions on splitting off further
parameters by the product rule. The symmetric lift for (6) of
[the singular grade](singular-grade.md) need only reduce correctly modulo $`p`$ on these
products, since the integral lift there uses formal untruncated
products throughout.

### Filtering the tensor factors

Include a dummy cyclic letter of identically zero character.
It allows arbitrary tests in the chart readings of weights through $`b`$ without a unary factor. For each homogeneous algebra component
$`A_e`$ let $`V_e(l)`$ be the span of these functionals with
$`|\delta|\le l`$. Also put $`V_e(\infty)=A_e^*`$.

For $`n=pd`$ put $`\Phi=G_n`$. The preceding estimates give
$`\Phi(t_j\,\cdot\,)\in V_{n-w_j}(K)`$ whenever $`n\ge w_j`$.
For slot degree $`e`$, let $`\mathcal F_e(s,K)`$ be the span of products
of $`p`$ forms in these spaces, with at most $`s`$ infinite allowances
and the sum of the finite allowances at most $`K`$. A basis adapted
to the $`V_e(l)`$ gives a tensor basis adapted to
$`\mathcal F_e(s,K)`$ by using the individual least allowances.
Choose the finite basis elements among the $`\chi_{i,\delta}`$ and lift as
in [the singular grade](singular-grade.md), completing by arbitrary integral lifts.

Consider again

```math
M(v_1,\ldots,v_p)=\Phi(v_1\cdots v_p),
                             \quad v_s\in A_d .
```

Expanding a first-slot monomial and splitting off one parameter
shows that $`M\in\mathcal F_d(1,K)`$, by the Hasse product rule.
Its symmetry allows a symmetric lift $`\widehat M`$ in these tensor
basis coordinates without changing the bounds. Among the finite factors in each term at least two have allowance
at most $`100b`$. They pair to zero modulo $`p`$ against the corresponding
grade of $`\xi`$, since Hasse substitution gives marked tests of total
weight at most $`2q`$ and marker weight at most $`100b`$ in normalized
letters. The cost of undoing normalization is covered by $`200b`$.

Consequently $`\widehat M(Z_d,\ldots,Z_d)`$ is zero modulo $`p^2`$,
where $`Z_d`$ is the grade-$`d`$ part of the series for $`\xi`$.
Use exactly the definition of $`B=B^{(d)}`$ in
[the symmetric lift](singular-grade.md#symmetric-lift).
Its first two properties follow verbatim.

For the principal restrictions consider only $`j`$ with $`w_j\le d`$.
Equation (6) of [the principal restrictions](singular-grade.md#restrictions-to-a-principal-ideal) holds with $`A_{d-w_j}`$ in the slots
and $`|\delta|\le K`$. Its indicated lift is a sum of products in
which the reductions satisfy the finite budgets of
$`\mathcal F_{d-w_j}(0,K)`$. The restriction of the original lift
is a sum of products whose reductions satisfy the budgets of
$`\mathcal F_{d-w_j}(1,K)`$, since the parameter multiplication
preserves each finite allowance by the Hasse product rule.
Their difference $`pN`$ therefore satisfies

```math
N\bmod p\in\mathcal F_{d-w_j}(2,K).
```

Indeed expand in the adapted integral basis on the smaller slots.
For each finite-allowance factor any component outside its allowance
is divisible by $`p`$, so at most one further unrestricted slot can
occur in a term surviving the division and reduction.

As $`N`$ is symmetric, its diagonal modulo $`p`$ uses only pure
basis powers. Such a power in the last space must have individual finite
allowance at most $`K/(p-2)\le15b`$.
The binomial computation gives in (5) of [the singular grade](singular-grade.md) integral
orders $`|\gamma|\le12b`$ and terms multiplied by $`p`$ of order at most
$`15b`$, since one exceptional exponent costs at most $`b`$. The criterion
$`w_j\delta_j<q`$ still holds for all these latter terms.
Therefore properties 1 and 2 of the B construction hold, and the
field cost calculation for property 3 uses total marker weight
at most $`15b`$ plus at most $`2b`$ for normalized letters across
the slots. As before pay a whole context for the first occupied
slot in the additive difference and use the principal restriction
on the rest.

For the integral cost, each of the factors (7) of [the singular grade](singular-grade.md)
reduces to precisely the field Hasse substitution just estimated.
Lift the expanded low-cost field observations individually to
integral observations of the same cost. The difference from each
true factor is $`p`$ times an arbitrary observation on its whole
context. Only one such correction can occur across all slots
modulo $`p^2`$, costing at most $`2r`$ extra. This proves
property 3 with total cost $`O(r+b)`$ per product uniformly in $`d`$.
Consequently $`\langle B^{(d)},\xi\rangle=0\bmod p^2`$ on every
row. The mixed and pure arguments just given show
$`\langle G,D(\xi)\rangle=0\bmod p`$.

## Remaining terms

Perform the final cyclic split with this input. Since
$`\xi\in E_{Cb}`$, write

```math
D(\xi)\in J+I_w^{98q}+p^2 I .
```

In evaluating $`P_0`$ discard its last-digit unaries globally by
compatibility. The remaining polynomial on each row has weight
at most $`4q`$ in chart digits of weights through $`b`$. It kills
$`I_w^{98q}`$ modulo $`p^2`$. On a sum of an arbitrary number of
inputs the lifted polynomial has weight at most $`5q`$ by the
same single-correction estimate. A product $`\prod T_j^{m_j}`$
of higher weight acts by the alternating sum of subset evaluations
on a list of the corresponding generators. Any contributing
monomial must involve each slot, costing at least the sum of
the generator weights.

Because all cyclic summands were freely lifted to order $`pq`$,
the contribution of $`J`$ to this estimate
disappears directly. More precisely, in (1) above
write $`\xi=e+u`$ with $`e\in J`$ and $`u\in I_w^{Cb}`$. Mixed terms
in $`D(e+u)`$ lie in $`I_w^{(p-1)Cb}+p^2I`$ since $`e`$ is divisible
by $`p`$. The preceding estimate handles them. For $`D(e)`$ project
to the chart coordinates truncated at digit weight $`b`$. In
coordinates with $`h_j<a`$ this reduces the original order $`N_j`$
to $`N_j/p`$. Coordinates with $`h_j=a`$ stay of order $`p`$. Thus
$`D(e)`$ projects to zero modulo $`p^2`$. Indeed it equals
$`-\Psi(e/p)`$ modulo $`p^2`$. For a generator of $`J`$ of coefficient
$`p^k`$, all $`k\ge3`$ are automatic and $`h_j=a`$ is killed by
$`\Psi`$ itself. At $`k=2`$, $`h_j<a`$, Frobenius modulo $`p`$ sends the
power at least $`N_j/p^2`$ to a power at least $`N_j/p`$, zero in
the truncated group modulo $`p`$. At $`k=1`$, $`h_j<a`$, the projection
of $`\Psi(T_j)`$ is a generator on a subgroup of order $`N_j/p^2`$.
Its $`N_j/p^2`$th power is divisible by $`p`$, so its $`N_j/p`$th power
is zero modulo $`p^2`$. This proves the assertion.

Finally apply [the middle cancellation](four-layers.md#the-middle-term),
using $`J`$ now for the generalized inverse there.
The products $`pL_C J s_D`$ on a union of two rows need just the
field vanishing on chart polynomials of degree at most $`3q`$ under
$`D(\xi)`$. This holds by (1) above. For the degree
of $`s_D`$ split off a parameter of minimum weight on the union chart
as in [the normalization](#projecting-to-the-top-weight). The left side of the vertical formula now
sums to $`\pm p`$ modulo $`p^2`$ and all other terms cancel. This
proves the result. $`\square`$
