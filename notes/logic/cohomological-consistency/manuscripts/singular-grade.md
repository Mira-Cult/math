# The singular grade in the Hasse argument

Use the charts and Teichmüller parameters and the first-variation estimate H′ from
[the graded calculation](graded-derivatives.md). Work on one lifted
row group $`Y`$ on at most $`r`$ blocks. Put $`F=\mathbb F_p`$,
$`O=\mathbb Z_p`$, $`q=p^2`$, with $`p`$ sufficiently large. Write
$`N_j`$ for the orders of chart generators, and $`w_j\in\{1,p\}`$
for their weights. Put $`|a|=\sum_j w_j a_j`$ and

```math
A=F[t_j]/(t_j^{N_j}),\qquad A_d=\operatorname{span}_F\{t^a:|a|=d\}
```

for its homogeneous parts. Let $`\Phi`$ be the linear functional on
$`A_{p^3}`$ given by the grade-$`p^3`$ part of the field obstruction
$`G`$ of that calculation. Thus $`\Phi`$ is defined to be zero on all
truncated monomials.

For a row label $`x\in Y`$ with chart coordinates $`X_j`$ represented
by standard nonnegative integers, put

```math
Z_x(t)=\prod_j(1+T(t_j))^{X_j},
```

where $`T`$ inverts the Teichmüller parameter. Write $`Z_{x,d}`$
for its formal weight-$`d`$ part. A signed integral table $`z`$
defines $`Z=\sum_x z_x Z_x`$ by linearity. The remaining singular
contribution in the Hasse argument is

```math
\Phi(Q(Z_q)),\qquad
          Q(U)=\frac{U(t)^p-U(t^p)}p\bmod p ,
```

where $`Z_q`$ denotes the formal weight-$`q`$ part. The displayed
quotient is integral. All its terms arising from monomials already
truncated in $`Z_q`$ are themselves truncated.

We construct an $`O`$-valued test $`B`$ modulo $`p^2`$ with the following
properties.

1. It is linear in the coefficients of $`Z_{x,q}`$, on the
   untruncated monomials only. Its test coefficient at $`t^a`$
   is divisible by $`p`$ if $`a_j\ge N_j/p`$ for any $`j`$.
2. Whenever $`z`$ has the field matches to zero of
   [mixed interpolation](mixed-interpolation.md), with sufficiently large fixed marker budget,
   one has

```math
\Phi(Q(Z_q))=-\langle B,z\rangle/p\bmod p .
```

3. The difference

```math
B(x^1+\cdots+x^p)-\sum_{s=1}^p B(x^s)
```

   modulo $`p^2`$ is a sum of products of slot observations of
   **total** cost $`O(r+p)`$ per product.

By property 3 the [first cyclic split](four-layers.md#cyclic-splitting-with-a-common-table-system) gives equal evaluations of
$`B`$ modulo $`p^2`$ on the common table $`\theta`$ projected to this
row and the row table $`\theta_C`$ whose top projection is the
first $`D(z_C)`$. Indeed the definition of those tables uses the
same first residual subtracted on both sides, and the difference
displayed in 3 is tested against the corresponding split tensors.
By property 1 the [grade-$`q`$ matches](divided-power.md) of $`D(z_C)`$ modulo
$`p`$ on every coefficient, and modulo $`p^2`$ on coefficients with
all $`a_j<N_j/p`$, then give $`\langle B,\theta\rangle=0`$ modulo
$`p^2`$. Using property 2 in the Hasse argument on this new
residual kills the singular contribution. A modification by
$`p^2`$ times a table has no effect. In particular no extra
vanishing of the trace $`\Phi(u^p)`$ is needed.

## Marked homogeneous functionals

Write $`c_i=(c_{ij})_j`$ for the leading coefficients of a cyclic
letter as in that calculation. Thus

```math
x'_i=\sum_{w_j=1}[c_{ij}]X_j
                      +p\sum_{w_j=p}[c_{ij}]X_j
                           \quad\bmod p^3
```

is its normalized character. Whenever $`w_jN_j<p^3`$, the
coefficient $`c_{ij}`$ is zero. For $`0\le \delta_j<N_j`$ define
the field functionals on monomials

```math
\chi_{i,\delta}(t^a)=
               \binom{a}{\delta} c_i^{a-\delta},
```

taken as zero unless $`a\ge\delta`$ componentwise. Write
$`\widehat\chi_{i,\delta}`$ for the same formula over $`O`$ with
ordinary binomials and Teichmüller coefficients. These are Hasse
derivatives evaluated at the indicated coefficient vectors, so
they obey the product rule with no factorials. On each grade below
$`p^3`$ these functionals vanish identically on truncated monomials,
even integrally. Indeed any truncated exponent there has
$`w_jN_j<p^3`$, $`c_{ij}=0`$ and $`\delta_j<N_j`$. Use $`V_d`$ for the
field span on $`A_d`$ of these functionals with $`|\delta|\le3p`$.

We need two consequences of the Hasse projection calculations.

* For each $`j`$, the form $`v\mapsto\Phi(t_jv)`$ is in
  $`V_{p^3-w_j}`$. In fact $`t_j`$ acts as a linear combination of
  first differences. Project to degree $`p^3-w_j`$. For terms with
  $`u+(p/8)l\le p^3-1`$ the surviving projection requires
  $`u+l\ge p^3-w_j`$, hence $`l\le3p`$. All exceptional terms have
  this same marker bound by H′. Terms using only chart markers
  and elementary labels of total degree $`O(q)`$ cannot reach
  the indicated grade.

  For the remaining marked expressions, expand each chart marker
  in dual parameter coefficients at $`t^b`$, $`|b|\le3p`$,
  $`b_k<N_k`$. In the group algebra for
  $`x\mapsto(x'_i,x)`$, parameter $`t_k`$ maps to
  $`c_{ik}\tau^{w_k}+O(s_k)`$, where $`\tau,s`$ are the respective
  output parameters. The coefficient of $`s^b`$ on a grade-$`d`$
  input monomial $`t^a`$ therefore uses the factors

```math
\binom{a}{\delta}c_i^{a-\delta}\tau^{d-|\delta|}
           \qquad (\delta\le b)
```

  times fixed series independent of $`a`$. This gives the asserted
  span.
* If $`z`$ has the field matches in property 2, every element of
  $`V_q`$ vanishes on $`Z_q`$ modulo $`p`$. This follows from the
  field cost calculation in the last section below. Each
  individual term is a mixed field test of total weight at most
  $`q`$ with marker weight $`O(p)`$, involving just one distinguished
  letter and chart readings of weight at most $`p`$.

## Symmetric lift

Put

```math
M(v_1,\ldots,v_p)=\Phi(v_1\cdots v_p),
                       \qquad v_s\in A_q .
```

Holding the first slot fixed at a monomial and splitting off
any one of its parameters, the first consequence above and the
Hasse product rule show that the remaining tensor is in
$`V_q^{\otimes(p-1)}`$. By symmetry $`M`$ is in $`V_q^{\otimes p}`$.
For example, extend a basis of $`V_q`$ to see the intersection
assertion. Choose a basis of $`V_q`$ from the $`\chi`$'s, and lift
$`M`$ symmetrically over $`O`$ in this basis using the indicated
$`\widehat\chi`$'s. Call the resulting tensor $`\widehat M`$, on
the free monomial module.

For each monomial $`u`$ of grade $`q`$ set

```math
B_u=\widehat M(u,\ldots,u)
```

on untruncated monomials and zero on the others. Define
$`B(x)=\sum_u B_u[u]Z_x`$, with $`[u]`$ here denoting monomial
coefficient extraction. Its coefficient reduces modulo $`p`$ to
$`\Phi(u^p)`$, proving property 1. If $`Z_q=\sum_u z_u u`$ then

```math
\Phi(Q(Z_q))=
          \frac{\widehat M(Z_q,\ldots,Z_q)-\sum_u z_u B_u}{p}
                      \bmod p.                                 \tag{4}
```

Indeed on a nonconstant cyclic orbit of $`p`$ input monomials
the coefficient after division uses just their product paired
with $`\Phi`$, and on a constant orbit it uses
$`(z_u^p-z_u)B_u/p`$. By the second consequence above every factor
of the lifted tensor evaluates to a multiple of $`p`$ on $`Z_q`$.
Thus (4) gives property 2.

## Restrictions to a principal ideal

For a parameter $`t_j`$ consider $`B_{t_jv}`$ on monomials of
weight $`q-w_j`$. We claim there are integral coefficients giving

```math
B_{t_jv}=
    \sum_{i,\,|\gamma|\le3} h_{i\gamma}\widehat\chi_{i,\gamma}(v)
           +p\sum_{i,\,|\delta|\le3p} k_{i\delta}
                             \widehat\chi_{i,\delta}(v)
                   \pmod {p^2}.                                \tag{5}
```

For this, restrict each slot of $`\widehat M`$ under multiplication
by $`t_j`$ with truncation. Its factors reduce to elements of
$`V_{q-w_j}`$ by the Hasse product rule. On the other hand the
field restriction is

```math
\Phi(t_j^p v_1\cdots v_p)
         =\sum_{i,\delta}d_{i\delta}
                           \chi_{i,\delta}(v_1\cdots v_p),
                         \qquad |\delta|\le3p,                    \tag{6}
```

by the first consequence above, applying it after retaining
$`t_j^{p-1}`$ as a factor. This holds even if some intermediate
multiplication truncates.

Lift the right side of (6) by lifting the $`d`$'s and using
$`\widehat\chi`$ on formal products. By the product rule this is
a symmetric tensor each of whose summands reduces to an element
of $`V_{q-w_j}`$ in every slot. Its difference from the former lift
is $`pN`$, where $`N`$ is symmetric. Reducing $`N`$ modulo $`p`$ gives
a sum of tensors with at most one slot outside $`V_{q-w_j}`$.
Indeed extend a lifted basis of this subspace to an integral
basis. In either lift any component with two or more complementary
factors is divisible by $`p^2`$. The diagonal of $`N`$ modulo $`p`$
therefore belongs to $`V_{q-w_j}`$ as a function on field vectors.
Nonconstant cyclic orbits cancel by symmetry and the remaining
pure terms reduce by Frobenius.

For a monomial $`v=t^a`$ the diagonal terms in the lift of (6) use

```math
\binom{p a}{\delta} [c_i]^{p a-\delta}.
```

For $`\delta=p\gamma`$ this equals
$`\widehat\chi_{i,\gamma}(v)`$ modulo $`p^2`$. If exactly one index
$`h`$ has $`\delta_h=p\gamma_h+s`$, $`0<s<p`$, while the others are
multiples of $`p`$, it is $`p`$ times a scalar times
$`\chi_{i,\gamma+e_h}(v)`$ modulo $`p^2`$. Indeed the binomial
expansion of $`(1+X)^{pa_h}=((1+X^p)+pC(X))^{a_h}`$ gives the
factor $`(\gamma_h+1)[X^s]C(X)`$ after division by $`p`$,
along with the indicated binomial and $`c_{ih}^{p-s}`$.
With two exceptions the term is zero modulo $`p^2`$. These facts,
together with $`|\gamma|\le3`$, prove (5). The formula extends
by zero to truncated monomials $`v`$ by the vanishing noted above.

## The cost of an additive difference

When computing $`B(x^1+\cdots+x^p)`$ modulo $`p^2`$, we may replace
$`Z_{x^1+\cdots+x^p}`$ by the formal product $`\prod_s Z_{x^s}`$.
Indeed an overflow of chart coordinate $`j`$ changes this product
by a factor $`(1+T(t_j))^{-mN_j}`$ for some integer $`m`$.
Apart from the constant term its coefficients below $`N_j`$ are
divisible by $`p`$, and below $`N_j/p`$ by $`p^2`$, by the binomial
theorem and the parameter change. Property 1 therefore kills
the resulting discrepancies. Similarly for a single label the
test agrees with the pairing against degree $`q`$ in the actual
integral parameter basis modulo $`p^2`$. Reducing a power at
least $`N_j`$ introduces $`p`$ times powers at least $`N_j/p`$ modulo
$`p^2`$, by the same binomial argument and substitution.

Subtracting the individual projections now leaves products with
at least two slots of positive grade. Fix all their grades summing
to $`q`$. In the first occupied slot expand a single monomial,
paying at most a whole row $`r`$, and remove any parameter $`t_j`$
from it. On the rest apply (5) and the product rule, still
retaining the first slot's whole cost. Each other slot of degree
$`d`$ then uses the observation

```math
\widehat\chi_{i,\delta}(Z_{x,d})
                       \qquad (0<d<q).                           \tag{7}
```

For the terms multiplied by $`p`$, the marker orders $`|\delta|`$
sum to at most $`3p`$. For the terms of full precision two they
sum to at most three.

For the field cost, also allowing $`d=q`$, (7) is the coefficient
of $`\tau^{d-|\delta|}`$ in

```math
\big(\partial^{[\delta]}Z_x\big)
                          (c_{ij}\tau^{w_j})_j .
```

Every derivative on a chart parameter brings a binomial
multiplier $`\binom{X_j}{b_j}`$, $`b_j\le\delta_j`$, and a fixed
power series. This follows by factoring $`(1+T(t_j))^{X_j}`$
out of $`(1+T(t_j+s_j))^{X_j}`$ and expanding the ratio.
The undifferentiated factor becomes the normalized character
series in $`x'_i`$ through the required degree. Thus the field cost
consists of those chart multipliers and a unary binomial
coefficient through degree $`d-|\delta|`$. The latter can be
returned to the actual letter by the shift
$`x'_i=\tilde x_i-pL_i`$ of that calculation. In degree $`b\le q`$ the
shift alone costs at most $`\lfloor b/p\rfloor`$ marker weight
since $`(1+X)^{-pL_i}=(1+X^p)^{-L_i}`$ modulo $`p`$.
The chart multipliers have weight at most $`|\delta|`$, and
their digit levels have weight at most $`p`$ when
$`|\delta|\le 4p`$ and $`p`$ is sufficiently large.
This proves the second consequence used above at $`d=q`$.
Across all slots the marker weight is $`O(p)`$, hence at most a
bounded number of whole rows are involved, along with $`O(p)`$
further individual observations, counting the unary costs as well.

For precision two take $`|\delta|\le3`$ and $`d<q`$. The integral
substitution $`t_j=[c_{ij}]\tau^{w_j}`$ agrees exactly with the
normalized character substitution on the ordinary generators
by Teichmüller equivariance of the parameter. On a hidden one,
the latter uses $`[c_{ij}]\Psi\tau`$ instead of
$`[c_{ij}]\tau^p`$. Their difference is divisible by $`p`$ and has
zero constant term. Expanding at the character substitution,
only one change contributes modulo $`p^2`$. The error uses one
further Hasse derivative of weight $`p`$ modulo $`p`$ and therefore
has the same field cost bound. More explicitly it uses a fixed
series times the Hasse derivative of total weight at most $`3+p`$
evaluated at $`c_{ij}\tau^{w_j}`$ modulo $`p`$. The coefficient needed
has degree at most $`d`$, so the undifferentiated unary series
still needs only degree below $`q`$.

At the exact character substitution the binomial multiplier
argument still applies, now over $`O`$. Its coefficients through
degree $`q-1`$ are independent modulo $`p^2`$ of changes to the
normalized cyclic value by multiples of $`p^3`$, by the binomial
theorem. To return to the actual letter, expand
$`(1+X)^{-pL_i}=((1+X^p)+pC(X))^{-L_i}`$. In any degree $`b<q`$
this uses a leading coefficient $`\binom{-L_i}{b/p}`$ if $`p\mid b`$,
and otherwise a multiple of $`p`$ times a field binomial of order
at most $`\lfloor b/p\rfloor+1\le p`$. In a leading coefficient
of order $`k<p`$, replace the argument by the corresponding
integral combination of lifted ambient low digits, at low degree
$`k`$. The error after extraction of $`p`$ uses the second digit
of $`L_i`$ and a low carry polynomial of degree at most $`p`$, with
at most $`k-1`$ further low factors from differentiating the
binomial polynomial. This is because $`L_i`$ has first digit
linear in ambient lows and second digit a type 3 reading.

The binomial multipliers of the derivatives themselves use only
ordinary chart generators since the total order is at most three.
Their full observations cost at most three further rows across
all slots. There can be only one error with a factor of $`p`$ in
the entire product. Thus the aggregate cost of the substitutions
is still $`O(r+p)`$, proving property 3.
