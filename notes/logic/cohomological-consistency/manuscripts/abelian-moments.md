# Mixed moments for abelian groups of prime-power exponent

Let $`p`$ be prime, $`a,n,r,d,e`$ positive integers, $`N=p^a`$ and
$`L=p^{a-1}`$. Consider a finite satisfiable instance in which each
variable group is abelian of exponent dividing $`N`$ and generated
by at most $`n`$ elements. Each constraint is a coset of a subgroup on at most $`r`$
variables. Use compatible tables of arbitrary common mass on locally
legal assignments over any abelian group killed by $`p^e`$.

**Theorem.** A single measure on the solutions realizes all marginals
through $`d`$ variables at width

```math
O\left(e\left[r+dL\left(a+\frac{p}{\log p}\right)
                                          \log(np)\right]\right),
```

with an absolute implied constant and natural logarithms. In fact
we match all the quotient readings specified below. No lifting
assumption is made on the input tables.

By cyclic decomposition embed each variable group into
$`(\mathbb Z/N)^n`$, add the corresponding unary membership rows,
and extend tables by zero. Translate by a solution, so the
solution set is a subgroup $`S`$. Work with $`O=\mathbb Z_p`$.
We use the notation $`A,A_w,J_w`$ of
[local identities](vector-power.md#local-identities), where
$`A`$ is the module of functions on the unrestricted assignments,
$`A_w`$ is spanned by functions on at most $`w`$ variables, and $`J_w`$
is spanned by such functions vanishing on legal assignments on
their indicated scopes. Write $`F\equiv_w G\bmod p^h`$ for
$`F-G\in J_w+p^h A`$. For $`F,G\in A_w`$ this suffices for equality
of pairings against compatible legal tables modulo $`p^h`$ at this width.
Multiplication by a tester on $`b`$ variables adds at most $`b`$ to
the width. Also, two functions of costs at most $`w_1,w_2`$
each congruent to zero at that width at respective precisions
$`h_1,h_2`$ have product congruent to zero at width $`w_1+w_2`$ and
precision $`h_1+h_2`$. Indeed one can take each remainder after
the legal vanishing terms in $`p^{h_i} A_{w_i}`$ by the tensor
basis of constants and nondefault point indicators.

## Blocks and orders

Fix an integer budget $`B\ge L`$, eventually $`B=dL`$. A reading
$`(i,j)`$ is the label at variable $`i`$ reduced modulo $`p^j`$,
with $`1\le j\le a`$. Its charge is $`p^{j-1}`$. Use all blocks
$`\mathcal U`$ of readings with total charge at most $`B`$.
Several levels at the same variable are permitted. The empty
block is included. Let $`G_{\mathcal U}`$ be the product of
the indicated level groups. Use the componentwise group algebra
and its image

```math
\Lambda=\prod_{\mathcal U}O[G_{\mathcal U}],\qquad
     E=\operatorname{im}(O[S]\longrightarrow\Lambda).
```

The map uses the indicated quotient readings, so $`E`$ is a unital
subalgebra. Write $`X=([x_{\mathcal U}])_{\mathcal U}`$, using
point masses. Thus every linear form on $`X`$ has cost at most $`B`$.

In each component use the monomial basis $`Z^\alpha`$ in
$`Z_l=[e_l]-1`$ for the cyclic coordinates $`l`$, with
$`\alpha_l<p^{j_l}`$ at a coordinate of level $`j_l`$. This is a
basis by triangularity. Give such a monomial the order

```math
|\alpha|_*=\sum_l w_{j_l}\alpha_l,
                        \qquad w_j=(a+j)/(2a).
```

If $`f`$ is an $`O`$-linear form on $`\Lambda`$, say it has order
at most $`D`$ when every coefficient $`f_\alpha`$ in every component
satisfies

```math
|\alpha|_*\le D\rho(v_p(f_\alpha)),\qquad
                     \rho(v)=1+v/3,                            \tag{1}
```

with the zero coefficient unrestricted. Every integral form has order at most
$`D_{\max}=Bnp`$ because a single reading contributes at most
$`n(p^j-1)\le np\,p^{j-1}`$.

For an element of $`\Lambda`$ use the lower order given by the
minimum of $`|\alpha|_*+(D/3)v_p(c_\alpha)`$ over its coefficients,
where $`D\ge3N`$ is the budget used in (1).
Products have lower order at least the sum. Indeed reducing
$`Z_l^{p^{j_l}}`$ introduces $`p`$ and loses at most $`N`$ units of
order, by the binomial theorem, and $`D/3\ge N`$. Consequently $`z\mapsto f(yz)`$
still satisfies (1) for arbitrary $`y\in\Lambda`$. A form of
order at most $`D`$ sends an element of lower order strictly
above $`D\rho(k)`$ into $`p^{k+1}O`$ for each integer $`k\ge0`$.

## Direct low-order estimate

If $`f`$ has order at most $`D`$ and $`f(E)\subseteq p^hO`$, then

```math
f(X)\equiv_{r+2hD+6hN}0\bmod p^h.              \tag{2}
```

Use the ordinary base-$`p`$ digits with standard representatives,
of weights $`1,p,\ldots,L`$ at each ambient coordinate. At
precision $`h`$ there is a unique representative polynomial reduced
to individual digit exponents below $`p`$ by the unit Vandermonde
determinant. Reduction never increases weighted degree.

The coefficient of a component of $`X`$ at $`Z^\alpha`$ is
$`\prod_l\binom{x_l}{\alpha_l}`$ using the standard representatives
at the respective levels. At precision $`h`$ this function has
weighted degree at most $`2|\alpha|_*+hN`$. Indeed use

```math
\prod_{l,t}(1+Z_l)^{p^t x_{lt}}
```

in formal variables with $`x_{lt}`$ the input digits through the
level at $`l`$. Expand the factor for a digit $`u`$ at position $`t`$
by binomial polynomials $`\binom uk`$, $`0\le k<p`$, in powers of
$`(1+Z_l)^{p^t}-1`$. Its $`k`$ factors each cost digit weight $`p^t`$,
paid by the leading $`Z_l^{p^t}`$ or by a multiple of $`p`$, which
can occur fewer than $`h`$ times in total. This proves the bound.
By (1) only coefficients with $`|\alpha|_*\le D\rho(h-1)\le hD`$
matter, so $`f(X)`$ has degree at most $`2hD+hN`$.

A linear change over $`\mathbb Z/N`$ adds at most $`2(h-1)N`$ to
weighted degree. At precision one this follows by extracting
the digit of weight $`p^t`$ of a linear form as coefficient of
$`Z^{p^t}`$ in $`(1+Z)`$ raised to that form. Each digit $`u`$ of
weight $`p^j`$ at the input contributes a factor
$`(1+Z^{p^j})^{c u}`$, so a coefficient of index $`b`$ has weight
at most $`b`$ by binomial expansion in $`u`$. For precision $`k\ge1`$
each output digit has degree at most $`kN`$. To see this use
translation $`T`$ by one on $`\mathbb Z/N`$ and expand the action
of all input digits by

```math
(1+(T^{c p^j}-1))^u .
```

Each difference $`T^{c p^j}-1`$ belongs to the ideal generated by
$`(T-1)^{p^j}`$ and $`p`$, and $`(T-1)^N`$ is divisible by $`p`$.
A product of differences of total weight at least $`kN`$
therefore vanishes modulo $`p^k`$. Evaluation on the digit
function at zero proves the bound by binomial interpolation.
In a polynomial substitution each precision correction of
valuation $`l\ge1`$ to an output digit may thus be represented
through degree $`(l+1)N\le2lN`$. The sum of the selected $`l`$'s
is at most $`h-1`$ in surviving terms. This proves the assertion.

Write the constraints as linear equations over $`\mathbb Z/N`$
by decomposing each row quotient into cyclic groups. Diagonalize
by invertible operations, taking pivots of least valuation.
In the new variables every reduced monomial of $`f(X)`$ includes
a forbidden digit since the others vary freely and $`f(X)`$
vanishes on $`S`$ at the specified precision. Keep one forbidden
digit and substitute back in the other factors. These two
substitutions cost at most $`4(h-1)N`$ additional degrees.
The forbidden digit is a digit of a combination of primitive
equations, possibly shifted since $`p^k y_i=0`$ forbids the
low digits of $`y_i`$. Telescope this digit by adding the
row multiples successively. Each difference vanishes on
its row and has degree at most $`hN`$ by the preceding digit
bound. Upon expansion in digits outside the row, each
coefficient vanishes on the row by uniqueness. Thus a row
and at most $`hN`$ further variables suffice for this factor.
This proves (2).

## A lower-order replacement

Suppose $`D>D_0=6pB`$. Put $`\theta=\max(3/4,1-1/(2a))`$.
Let $`f`$ have order at most $`D`$ and $`f(E)\subseteq p^hO`$.
Exclude $`(p,h)=(2,2)`$ for this step. Let $`\Psi`$ multiply
group labels by $`p`$. The operation $`\delta(y)=(y^p-\Psi y)/p`$
is integral by Frobenius and maps $`E`$ to itself, by first
applying it on a preimage in $`O[S]`$.

There exists a form $`g`$ of order at most $`\theta D`$ satisfying

```math
f(\Psi y)\equiv p g(y)\pmod{p^{h+1}}
                              \qquad(y\in E).                   \tag{3}
```

If $`h\ge2`$, we can also arrange that all its coefficients are
divisible by $`p`$.

To prove this, consider all forms of order at most $`\theta D`$,
imposing the added divisibility for $`h\ge2`$. Their restrictions
modulo $`p^h`$ form a submodule of the dual of $`E/p^hE`$.
By Smith diagonalization it suffices to check that
$`f(\Psi y)/p\bmod p^h`$ vanishes on its annihilator. This is a
linear form there since $`\Psi E\subseteq E`$ and $`f(E)\subseteq p^hO`$.
Also $`f(\Psi y)\equiv f(y^p)\bmod p^{h+1}`$ on $`E`$ by $`\delta`$.

Take $`y`$ in this annihilator. In the monomial expansion of
$`y`$ any term $`c_\alpha Z^\alpha`$ with $`b=v_p(c_\alpha)<h-1`$
must have

```math
|\alpha|_*>\theta D\rho(h-b-1).
```

Indeed otherwise the form supported at that coefficient with
value $`p^{h-b-1}`$ contradicts annihilation. For $`h=1`$ this
estimate also holds at $`b=0`$ since no extra divisibility is
imposed. For $`h=1`$ we can therefore discard all terms of
positive valuation in $`y`$ before taking the $`p`$th power modulo
$`p^2`$, and the remaining power has lower order above
$`p\theta D>D\rho(1)`$.

For $`h\ge2`$, first take a product of $`p`$ terms of valuations
$`b_i<h-1`$, writing $`s=\sum_i b_i\le h`$. Its lower order exceeds

```math
\theta D\sum_i\rho(h-b_i-1)+(D/3)s
                  \ \ge\ D\rho(h).
```

For $`s<h`$ this follows from
$`p\theta\rho(h-s-1)\ge\rho(h-s)`$, since $`p\theta\ge3/2`$.
At $`s=h`$ the bound follows already from $`p\theta>1`$.
Products of valuation above $`h`$ need no consideration.
If a term has valuation at least $`h-1`$, the pure power
vanishes modulo $`p^{h+1}`$ since $`p(h-1)\ge h+1`$ under the
exclusion. Every mixed product carries an additional factor
$`p`$, so a surviving product of this kind has one such term
of valuation exactly $`h-1`$ and all others of valuation zero.
One of these other monomials has order strictly above
$`\theta D\rho(h-1)\ge D`$. Thus the product including its
multinomial coefficient has lower order above $`D\rho(h)`$.
Consequently $`f(y^p)=0\bmod p^{h+1}`$ as needed, proving (3).

For $`q(t)=(t^p-t)/p`$ on $`O`$, define a new linear form by the
representation

```math
f^\star(X)=q(f(\Psi X))+g(X).              \tag{4}
```

We verify this representation exists at order at most
$`\theta D`$ on the **same** blocks. At points of $`S`$ it is
zero modulo $`p^h`$ by (3) and $`p h\ge h+1`$. Thus
$`f^\star(E)\subseteq p^hO`$.

For the representation first expand $`f(\Psi X)`$. A component
of $`X`$ uses readings $`x_l`$ at levels $`j_l`$. After $`\Psi`$
its labels are $`p y_l`$ with $`y_l=x_l\bmod p^{j_l-1}`$ in
standard representatives. Its monomial coefficients are
products of $`\binom{p y_l}{\alpha_l}`$. In the generating
functions for these products expand

```math
(1+Z)^{p y}=(1+ Z^p+pC(Z))^y
```

where the integral polynomial $`C`$ has degrees 1 through $`p-1`$.
The result for $`f(\Psi X)`$ is a sum of terms $`cM`$ with $`M`$ a
product of binomial functions in the lowered readings, of charge
at most $`B/p`$. Level one disappears. If $`s`$ factors $`p C(Z)`$
are used and $`f_\alpha`$ has valuation $`v`$, then
$`v_p(c)\ge v+s`$ and the new order is at most

```math
\frac{\theta}{p}D\rho(v)+s
                         \le \frac{\theta}{p}D\rho(v_p(c)).
```

Indeed lowering any level reduces its weight by the factor
$`w_{j-1}/w_j\le1-1/(2a)`$, and the excess binomial index costs
at most one per use of $`C`$. The final inequality uses $`D>6pB`$.

In $`q(\sum cM)`$ the mixed terms have integral coefficients after
division and involve at most $`p`$ such factors. The union of their
readings fits the budget $`B`$. Products of binomial functions
on any shared reading are integral combinations of binomial
functions through the sum of indices, by counting subsets
according to their union. Thus mixed terms satisfy (1) with
budget $`\theta D`$ since
$`\sum_{i=1}^p\rho(v_i)/p\le\rho(\sum_i v_i)`$.
For the pure terms use

```math
q(cM)=c^p q(M)+q(c)M .
```

The binomial expansion of $`M^p-M`$ has coefficients divisible
by $`p`$, by interpolation on the full product of the block
alphabets using the unit triangular binomial basis. It has
order through $`p`$ times that of $`M`$ in monomial indices.
Thus the first term fits (1) at $`\theta D`$. The second does
also since $`v_p(q(c))\ge\max(0,v_p(c)-1)`$ and
$`\rho(v)/p\le\rho(\max(0,v-1))`$. This proves the claim.

## Induction and width budgets

Let

```math
C=10\left(a+\frac{p}{\log p}\right),\quad
 V(D)=CB\log\max\{1,D/D_0\},\quad V_*=V(D_{\max}),\quad
 U=r+25pB+V_* .
```

At precision $`h`$ set

```math
W_h=(2h-1)U,\qquad w_h(D)=W_h-V_*+V(D).
```

We will prove

```math
f(X)\equiv_{w_h(D)}0\bmod p^h            \tag{5}
```

for forms of order at most $`D\le D_{\max}`$ with
$`f(E)\subseteq p^hO`$. Widths may be real, meaning the number
of variables is at most that real number. Induct on $`h`$ and
then descend to smaller order budgets within the same precision.
Each such recursive call uses a fixed factor of decrease at
most $`\theta<1`$ before the base case $`D\le D_0`$. The latter
follows from (2) since $`N\le pB`$.

When $`p=h=2`$, use the preceding precision at this and at double
budget. For $`F=f(X)`$ the square $`F^2`$ vanishes in the sense
of (5) by two precision-one certificates, costing $`2U`$.
The function $`q(F)=(F^2-F)/2`$ is a sum of block tests of budget
$`2B`$, by pure and mixed expansion, and vanishes modulo two
on $`S`$. The precision-one theorem at double budget costs at most
$`2U`$ since $`D_{\max}/D_0`$ is unchanged. Thus $`F=F^2-2q(F)`$
has the claimed certificate at width $`2U\le w_2(D)`$.

The following budgets will be used at $`D>D_0`$.

* A call at $`\theta D`$ can be accompanied by one further
  block tester. Above the cutoff this follows from
  $`C\log(1/\theta)\ge1`$, and below the cutoff we use
  (2) for the smaller call, leaving at least $`B`$ to spare.
* At $`h=1`$ a call at $`4D/(3m)`$ for $`2\le m\le p`$ may
  be accompanied by $`m+1`$ block testers. Use (2) when the
  argument is below the cutoff, and otherwise use
  $`C\log(3m/4)\ge m+1`$. Indeed $`\log(3m/4)\ge(\log m)/2`$
  for $`m\ge2`$, and $`m/\log m`$ is maximized over $`[2,p]`$
  at an endpoint.

## Approximation by the image

At each assignment write $`X=R+T`$ where $`R`$ is in $`E`$ and
each component of $`T`$ has mass zero. We specify this choice
next. Also use $`X^{1-p}=Y+T'`$ where $`Y`$ is a linear reading
of $`X^{1-p}`$ valued in $`E`$ reducing modulo $`p`$ to a filtered
projection onto the reduced image of $`E`$. Here the filtration
consists of vectors supported above each monomial order.
It is multiplicative in the field since $`Z_l^{p^{j_l}}=0`$.
Choose the projection by extending adapted bases and lift each
basis image to $`E`$. Write $`Y=\sum_i Y_i e_i`$ with $`e_i\in E`$
fixed and $`Y_i`$ sums of block tests. This is possible since
a power of a point mass is a point mass. Each coefficient of
$`T'`$ vanishes modulo $`p`$ on $`S`$. In the field a coefficient of
$`T'`$ at order $`b`$ is a linear test through $`b`$ since multiplying
labels by $`1-p`$ sends $`Z_l`$ to $`(1+Z_l)^{1-p}-1`$, preserving
the filtration. Such a test vanishing on $`S`$ has an integral
lift of order at most $`b`$ vanishing modulo $`p`$ on $`S`$, by just
lifting the nonzero coefficients.

At $`h=1`$ use the same filtered projection for $`X`$ to define
$`R`$. Ensure each component of $`R`$ has mass one by adjusting
the lift by a multiple of $`p`$ times the common unit in $`E`$.
The coefficients of $`T`$ modulo $`p`$ then have the same
order and vanishing properties just proved for $`T'`$.
The constant coefficients of $`T'`$ vanish modulo $`p`$ as well,
since the field projection fixes the unit.

For $`h\ge2`$ use the
[simultaneous Smith approximation](vector-power.md#simultaneous-approximation)
at precision $`h`$ with widths $`W_j`$ for $`j<h`$. It uses only
the component augmentations, smaller precision instances of
(5) and linear duality, so applies to these blocks unchanged.
Each coefficient of $`T`$ has cost at most $`W_{h-1}`$ and is
congruent to zero at that width and precision $`h-1`$.
Every product of $`2`$ through $`p`$ coefficients of $`T`$
is congruent to zero at precision $`h`$ and width $`w_h(D)`$
even with two more block testers. To check the widths in
that proof, each coordinate of $`X-1`$ has cost at most $`B`$.
For two retained factors or a positive total of selected
correction indices, the two widths add to

```math
W_j+W_{h-j}=(2h-2)U\le w_h(D)-25pB .
```

This covers all remaining testers. In the case of a single
exact legal vanishing factor without a positive correction
index we pay just $`W_{h-1}`$ plus at most $`p+1`$ testers.
Likewise the product of one coefficient of $`T'`$ with one
of $`T`$ has the claimed congruence even with one more block
tester, using precisions $`1,h-1`$.

## The main identity

Use $`R=X-T`$, $`\delta(X)=0`$, and expand over $`O`$ to get

```math
\begin{aligned}
 Y\delta(R)
     ={}&-Y X^{p-1}T+
          Y\sum_{m=2}^{p-1}\frac{(-1)^m\binom pm}{p}X^{p-m}T^m\\
        &+Y\frac{\Psi T-T^p}{p}
            +\mathbf 1_{\{p=2\}}Y T^2 .
 \end{aligned}                                                \tag{6}
```

The left side is in $`E`$ pointwise. Substitute
$`Y=X^{1-p}-T'`$ into the first term to get $`-T+T'X^{p-1}T`$.
Apply $`f`$. Except for $`-f(T)`$ and the divided term all terms
on the right vanish in the sense of (5). At higher precision
this follows from the product estimates. At $`h=1`$, each
output through order $`D`$ uses products of $`m`$ positive-order
coefficients of $`T,T'`$ of total order at most $`D`$, including
$`m=2`$ for the first and last products. A smallest one has
order at most $`D/m`$ and vanishes on $`S`$. The other factors
use at most $`m+1`$ arbitrary block testers per term, since
powers of $`X`$ are point masses. Thus the second recursion
budget applies.

For the remaining term write $`f_i(z)=f(e_i z)`$, so $`f_i`$ has
order at most $`D`$ and takes $`E`$ into $`p^hO`$. Use

```math
f_i\left(\frac{\Psi T-T^p}{p}\right)=
    \frac{f_i(\Psi T)^p-f_i(T^p)}p-q(f_i(\Psi T)).              \tag{7}
```

The fraction on the right is an integral homogeneous polynomial
of degree $`p`$ in coefficients of $`T`$. This follows by Frobenius
in the polynomial ring modulo $`p`$, since $`v^p=\Psi v\bmod p`$
on basis elements. The higher-precision product estimate thus
applies, including the tester $`Y_i`$.

At $`h=1`$ the coefficients of this polynomial modulo $`p`$ can
involve only products of $`p`$ coefficients of $`T`$ of total
monomial order at most $`4D/3`$. Indeed in $`f_i(T^p)`$ a product
of monomials of higher total order has image in $`p^2O`$ by the
lower order observation with $`k=1`$. In $`f_i(\Psi T)^p`$ we
may discard any coefficients divisible by $`p`$ before taking
the power modulo $`p^2`$. Each remaining input monomial has order
at most $`D/p`$ since $`\Psi`$ multiplies monomial order by $`p`$
or kills the monomial modulo $`p`$. This proves the assertion.
A smallest factor therefore admits induction at $`4D/(3p)`$,
using the other $`p-1`$ factors and $`Y_i`$ as testers.

For $`q(f_i(\Psi T))`$, write $`P=f_i(\Psi X)`$ and use
$`f_i(\Psi R)\in p^h O`$. By binomial expansion and (3) for
$`f_i`$, with corresponding form $`g_i`$, we have

```math
q(f_i(\Psi T))
        \equiv q(P)+g_i(X)-g_i(T)
        = f_i^\star(X)-g_i(T)\pmod {p^h}.
```

The star term vanishes by induction at $`\theta D`$, even with
the tester $`Y_i`$. When $`h\ge2`$, $`g_i`$ has coefficients divisible
by $`p`$, so $`g_i(T)`$ vanishes by the precision-$`(h-1)`$ estimate
for $`T`$. When $`h=1`$, $`g_i(T)`$ uses only coefficients of $`T`$
through $`\theta D`$ modulo $`p`$, and again induction applies with
one further tester. Thus (7) completes the cancellation in (6).
We have proved $`f(T)\equiv_{w_h(D)}0\bmod p^h`$, and adding
$`f(R)`$ proves (5).

## Realization

Taking $`D=D_{\max}`$ in (5), the given block marginals modulo
$`p^e`$ annihilate every linear form taking $`E`$ into $`p^eO`$,
so they lie in $`E\bmod p^e`$ by Smith diagonalization. A preimage
on $`S`$ gives the realizing measure, with the right mass by the
empty block. The argument extends to arbitrary abelian groups
killed by $`p^e`$ by taking cyclic summands of the finite group
generated by the entries. Thus $`W_e`$ suffices. With $`B=dL`$ it
has the stated order, since $`V_*=CB\log\max(1,n/6)`$.
$`\square`$
