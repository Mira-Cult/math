# Integer lifting through central factors of order $`p`$

In the setting of the [central lifting lemma](central.md#the-lifting-lemma)
let $`A_i`$ be the central translation group of variable $`i`$. Suppose
each $`A_i`$ has squarefree exponent. Keep all its hypotheses on the
operations, the quotient solutions and the prescribed tuple $`\alpha`$
on $`T`$. Replace its table hypothesis by an integer stable family
containing $`\alpha`$ on $`T`$, of width

```math
r-1+\max\bigl(\{1\}\cup\{I_p(n):p\mid \textstyle\prod_i |A_i|\}\bigr),
 \qquad
 I_p(n)=
 \begin{cases}
   1& n\lt p^3,\\
   p& p^3\le n\lt p^4,\\
   L_p(n)& n\ge p^4 .
 \end{cases}
```

Here $`L_p(n)`$ is the largest power of $`p`$ at most $`n/p`$ and widths
count blocks. Then a solution extending $`\alpha`$ exists. This bound
feeds into the [Taylor theorem](taylor-bound.md). The
[four-factor refinement](#four-factors) also allows the term
$`r-1+I_p(n)`$ for each $`p^4\le n<p^5`$ to be replaced by
$`\min(r-1+L_p(n),\lceil C(r+p)\rceil)`$ for an absolute $`C`$. For all $`h=\lfloor\log_p n\rfloor\ge3`$ see also
[the relative bound](relative-taylor.md).

## Reduction to one prime

By the [central translation identities](central.md#central-translations)
the groups $`A_i`$ are abelian,
commuting with $`m_i(-,a,b)`$, and act regularly on every central
class. Indeed their orbits are the classes, and any element fixing
one point fixes all by the transitivity of the first translations.
Use the regular action to write

```math
m_i(a x,b y,c z)=a b^{-1}c\,m_i(x,y,z)\quad(a,b,c\in A_i).
```

The first two positions follow from the translation identities.
The third follows from the matrix identity with a reference row
having equal first and second inputs. Here $`\tau_{z,cz}=c`$ by regularity.

At prime $`p`$ quotient each domain and each row by its prime-to-$`p`$
central subgroup, retaining $`A_{i,p}`$. All assumptions pass to the
new instance, including the permutation property by equivariance
and finiteness. Indeed the remaining action is free and the action
formula proves the term condition directly. Its orbits are the classes
over the original quotient, and all translations are realized by the
Mal'tsev identities. The family pushes forward.
For $`p^4\le n`$ apply the central lifting lemma to this system, using
reduction of an integer witness pinned on the whole specified block
at any surviving extension of $`\alpha`$.

Solutions through the prescribed tuple at each prime suffice.
Indeed use $`F_{i,s}=m_i(-,v_i,s)`$ in the original groups. For each
prime lift the obtained solution to any representatives $`s`$, taking
$`v`$ at the pin. As in the central lifting lemma, for a row $`C`$,

```math
F_{C,s}\in z_C A_{C,p'}L_C
```

with $`L_C`$ the row stabilizer, $`A_{C,p'}`$ the prime-to-$`p`$ subgroup
and $`z_C`$ a central translation taking $`v_C`$ to a legal lift.
Indeed legal representatives on that row give $`z_C L_C`$, and we
restore $`s`$ using the action formula. Raise to a power equal to one
modulo the $`p`$-parts of the central
exponents and zero modulo the others. Multiply these group tuples
for all primes. The product belongs to $`z_C L_C`$ by centrality,
and fixes the pin. Evaluating at $`v`$ proves the assertion.

This works also for the empty product.

Henceforth fix one prime $`p`$ with $`n<p^4`$. Reuse the original
notation on its new instance, in which each $`A_i`$ has exponent
dividing $`p`$.

## Retraction

The coefficient of a distinguished input $`x`$ in a term with parameters
is obtained by interpreting $`m(r,s,t)`$ as $`r-s+t`$, $`x`$ as one and
the parameters as zero. It belongs to the formal expression.
Use the monoid of all unary polynomials of coefficient prime to
$`p`$, with one common expression across the variables and each
parameter tuple any lift of a quotient solution. Coefficients
multiply under composition.

Each such map $`g`$ has the rule $`g(a x)=a^d g(x)`$ on central
translations for its coefficient $`d`$. On any row $`C`$ replace the
parameters by legal lifts there. Restoring them changes the output by
a fixed product of central translations $`z_C`$. Thus $`g`$ preserves
quotient solutions and $`g_C(R_C)\subseteq z_C R_C`$.
A positive power preserves every row and has coefficient one
modulo $`p`$ and every $`\exp A_i`$. Indeed the discrepancy after $`l`$
iterations is $`z_C^{1+d+\dots+d^{l-1}}`$. First make $`d^l=1`$
modulo the common multiple of these powers of $`p`$, then repeat
that power a multiple of the same modulus.

After any such $`g`$, postcomposition by $`m(-,g(v),v)`$ restores
$`v`$ without changing coordinate image sizes. Choose a monoid
element of minimum total coordinate image size fixing $`v`$, and
take an idempotent power $`\rho`$ with the preceding properties.
For every monoid element $`h`$, $`\rho h`$ acts bijectively on each
image $`E'_i=\rho_i E_i`$ by minimality.

Restrict the rows to these images and take $`m'_i=\rho_i m_i`$
on them. This remains Mal'tsev with the same central action
formula. The quotient unary hypothesis persists by applying
$`\rho`$ to witnessing lifts and to legal representatives on each
row. Push all stable sets and signed witnesses through the maps,
including the pin. The sizes of the top quotients do not increase
since $`\rho`$ commutes with the central action.

Each unary polynomial of $`m'_i`$ with coefficient prime to $`p`$
is a permutation. Indeed lift each of its individual parameters
separately to a parameter tuple as above. Expanding the occurrences
of $`\rho`$ preserves the coefficient modulo $`p`$. The resulting
map, followed by $`\rho`$, is in the monoid and agrees on $`E'_i`$
with the desired polynomial. This property passes to every
quotient, by lifting parameters and using surjectivity and finiteness.

## Central factors

In any of these algebras or their quotients take a minimal nonzero
congruence $`\eta`$ and a pair $`a\ne b`$ with $`a\mathrel\eta b`$.
The pairs $`(t(a),t(b))`$ over all unary polynomials form precisely
$`\eta`$. Indeed they form a reflexive compatible relation, hence
a congruence by the Mal'tsev identities. It lies inside $`\eta`$
and contains $`(a,b)`$. If we only use polynomials of coefficient
zero modulo $`p`$, the pairs still form a congruence inside $`\eta`$.
It omits $`(a,b)`$, since otherwise $`m(x,t(x),a)`$ has coefficient
one modulo $`p`$ but takes both $`a`$ and $`b`$ to $`a`$. Thus every
such polynomial is constant on the pair, and likewise on every
pair of $`\eta`$.

In any term matrix with two column tuples related entrywise by
$`\eta`$, express each column pair as the image of $`(a,b)`$ under a
unary polynomial. Substituting them gives at each fixed row a
unary polynomial of the same formal coefficient. If the outputs
agree on one row, that coefficient must be zero modulo $`p`$ by the
permutation property. Thus they agree on every row. This proves
centrality.

The central translations for $`\eta`$ form an abelian group acting
regularly on each class, by the central translation identities and
transitivity of the first translations. If $`z`$ sends $`a`$ to $`b`$,
then $`t(b)=z^d t(a)`$ for every unary polynomial of coefficient $`d`$.
Apply this to a polynomial of coefficient $`p`$ (add $`p`$ copies of
the variable using $`m(-,a,-)`$) to obtain $`z^p=1`$,
since $`z^p`$ fixes $`t(a)`$ and the action is free. Every pair of
$`\eta`$ has the indicated form, so all classes are the orbits of
$`\langle z\rangle`$ and have size $`p`$.

Successively taking such quotients gives central factors of order $`p`$
throughout. In particular each $`|E'_i|`$ is a power of $`p`$, hence at
most $`p^3`$. If $`A_i`$ is trivial and $`E'_i`$ nontrivial, now take
$`A_i`$ equal to the central translation group for any such minimal
congruence. All the old quotient solutions still project to quotient
solutions, so every required parameter is still available. All central
actions still have exponent dividing $`p`$. Write $`T_i=E'_i/A_i`$.
Thus $`|T_i|\le p^2`$, and the induced operations have the same
permutation property for polynomials of coefficient prime to $`p`$.

## A simultaneous abelian group law on the quotients

Write $`F=\mathbb F_p`$ and use the image of $`v_i`$ as origin.
On $`T_i`$ the binary operation $`x\circ z=m'_i(x,0,z)`$ is addition
when $`|T_i|\le p`$. When $`|T_i|=p^2`$, take a central factor of order
$`p`$ as above and choose representatives for its quotient of order
$`p`$, using zero over zero. Identify this quotient and the central
translations with $`F`$. By the central action formula we have

```math
(a,b)\circ (u,w)=(a+u,b+w+d_i(a,u)),\qquad
      d_i(0,u)=d_i(a,0)=0 .
```

We will realize abelian heaps $`(x,y,z)\mapsto x-y+z`$ simultaneously
by one term.

Use one test coordinate for every $`i`$ and every triple $`x,y,z`$ in
$`T_i`$. Use three input columns, evaluating to the given triple,
and the anchor $`v`$, zero in each test. Include three extra
coordinates over $`F`$ with addition, taking the three standard basis
vectors on the input columns and zero on the anchor. Generate a
relation $`R`$ from these four columns by $`\circ`$ and these additions.
This amounts to terms in $`m'`$ with parameter $`v`$, and the three
extra coordinates give the formal signed coefficients of the inputs
modulo $`p`$.

The order-$`p`$ coordinates, all the first coordinates in order-$`p^2`$
tests, and the coefficient coordinates give a subgroup $`U`$ by
finiteness. Index the order-$`p^2`$ tests by $`j`$, with first projections
$`l_j:U\to F`$ and corrections $`d_j`$ from their sorts. The fiber
of $`R`$ above zero is a subgroup $`W`$ in the remaining coordinates.
Each fiber is a coset of $`W`$. Indeed right addition of a fixed
tuple of $`R`$ above $`u`$ is a permutation on $`R`$ by the formula
and finiteness, and sends $`W`$ to its translate above $`u`$.

For $`\lambda\in W^\perp`$ write $`g(a)`$ for the common value
of $`\sum_j\lambda_j b_j`$ above $`a\in U`$. Then

```math
g(a+u)-g(a)-g(u)
        =\sum_j\lambda_j d_j(l_j(a),l_j(u)).
```

In particular the right side is a normalized symmetric cocycle on
$`U`$.

For each order-$`p^2`$ sort put

```math
(\partial_1 d_i)(0,t)=H_i'(t)+c_i t^{p-1}
```

in reduced polynomial coordinates, with $`\deg H_i<p`$ and $`H_i(0)=0`$.
Here $`H_i'(0)=0`$ by normalization. Set

```math
\Gamma_i(a,u)=H_i(a+u)-H_i(a)-H_i(u)
               +c_i\frac{(a+u)^p-a^p-u^p}{p}
```

with the final polynomial divided over the integers before reduction.
Use the law
$`(a,b)+(u,w)=(a+u,b+w+\Gamma_i(a,u))`$. This is an abelian group
by symmetry and the cocycle identity for the defining polynomials.

For every $`\lambda`$ in the preceding calculation, replacing all $`d_j`$
by $`\Gamma_j`$ gives the same right side. Indeed the difference $`B`$
is a normalized symmetric cocycle whose first derivative in the
first argument vanishes at zero. The linear substitutions preserve
this differentiation since the polynomial in each first argument
has degree below $`p`$. Use the cocycle identity

```math
B(x+t,y)-B(x,y)=B(t,x+y)-B(t,x).
```

Differentiate at $`t=0`$ in reduced polynomial coordinates on $`U`$.
Both sides have each $`t`$-exponent below $`p`$, so all first derivatives
of $`B`$ in $`x`$ vanish. Reducedness then gives independence of $`x`$,
hence $`B=0`$.

It follows that the new laws preserve $`R`$, since they preserve the
top group $`U`$ and every fiber equation. Thus $`R`$ is a subgroup and
contains the abelian heap of the three input columns. Some term
realizes these heaps at every test simultaneously. Its coefficients
modulo $`p`$ on the three inputs are $`1,-1,1`$, and the coefficient of
the anchor is zero since all formal coefficients sum to one.

## Restoring the Mal'tsev identities

Apply this term to the full restricted domains with parameter $`v`$.
To check preservation of a row, replace the anchor on that row by a
legal representative of the same quotient tuple, then restore it.
By equivariance the change in the output is given by the formal
coefficient of the anchor, zero modulo $`p`$. In coordinates on the central fibers the
term is therefore the abelian heap on the new top groups and the
signed sum plus a top-dependent correction on the bottoms $`A_i`$.

If this term is $`t`$, invert $`x\mapsto t(x,y,y)`$ at each fixed $`y`$
and precompose the first argument by that inverse. The maps are
permutations, being translations on each fiber. Their inverses are
given by a common positive power, so this produces a row-preserving
operation $`t'`$ with $`t'(x,y,y)=x`$. Similarly precompose the third
argument by the inverse of $`z\mapsto t'(y,y,z)`$ to obtain a genuine
Mal'tsev operation. The second change preserves the first identity
since $`t'(y,y,y)=y`$. Both changes retain the abelian quotient law
and the signed central coefficients.

Hence the rows are now preserved by operations of the form in
[the cyclic tensor argument](central-affine.md), with abelian top
$`T_i`$ and bottom $`A_i`$ of exponent dividing $`p`$. Here the exponent
condition is only on the bottom. If $`p^3\le n<p^4`$ use its
[prescribed block result](central-affine.md#a-prescribed-block)
at width $`r+p-1`$, taking a surviving extension of the pin to the
whole block for that result.

For $`n<p^3`$ every restricted sort has order at most $`p^2`$. Use
the [order-p² argument](abelian-extensions.md#the-order-p2-case-at-arbitrary-arity)
on individual variables with the witness at the specified block.
All row tables and unary marginals are available at width $`r`$ in
blocks. On a pinned variable the top is identically zero after
centering in its unary table, so its scalar correction vanishes.
The bottom mean is the prescribed label. Thus in either case we
obtain the desired solution for this prime, finishing the proof.
$`\square`$

## Four factors

Fix a prime with $`p^4\le n<p^5`$. It suffices to work at adequate
width for each prime separately, by the recombination above.
For bounded primes the original $`r-1+p^3`$ fits $`\lceil C(r+p)\rceil`$
by increasing the absolute constant. For larger primes repeat the
[retraction](#retraction) and [central factor](#central-factors)
arguments up to the size estimate. Now each $`|E'_i|`$ is a power of
$`p`$ at most $`p^4`$. If the retained $`A_i`$ is trivial on a nontrivial
sort, choose a minimal central factor as before. Thus
$`T_i=E'_i/A_i`$ has order at most $`p^3`$.

For nontrivial $`T_i`$ choose a minimal central factor in $`T_i`$ of
order $`p`$. Its quotient $`V_i`$ has order at most $`p^2`$. Use the
central translations for this factor to write $`T_i=V_i\times F`$
as sets with $`F=\mathbb F_p`$, using the anchor $`v_i`$ for the
origin. A trivial $`T_i`$ can be given a dummy middle coordinate
at the end. On $`E'_i`$ choose representatives for $`T_i`$, giving
coordinates $`(x,w,a)`$ with $`a\in A_i`$. In these coordinates $`m'_i`$
acts on the middle label by the signed sum plus a function of the
three $`V_i`$ labels, and on the bottom by the signed sum plus a
function of the three $`T_i`$ labels.

Apply the [simultaneous abelian group construction](#a-simultaneous-abelian-group-law-on-the-quotients)
on the $`V_i`$, which inherit the permutation property. Use the same
term on $`E'_i`$ with parameter $`v`$. Its coefficients on the inputs
and anchor are $`1,-1,1,0`$ modulo $`p`$. Replacing the anchor on a
row by a legal lift changes its entries only by the bottom central
action, because the original retained quotient admits this lift.
The anchor coefficient therefore gives preservation of all rows.
The top operations are now abelian heaps, and the two lower
coordinates still have the signed formulas since each lower layer
has exponent dividing $`p`$.

Restore the Mal'tsev identities as above. The fixed-argument
translations to invert fix the top and add to the middle a function
of the top and to the bottom a function of the top and middle.
They are permutations and their inverses have the same form,
so both corrections retain the required triangular formulas.
For any trivial $`T_i`$ now add an $`F`$ coordinate with the unmodified
heap law, restricting this coordinate to zero on all rows and on all
table entries. Add the unary row requiring this middle value as well. All maps preserve the prescribed pin, since the
retraction fixed $`v`$ and the dummy coordinate is fixed.

We have the hypotheses of the [four-factor theorem](four-layers.md)
and the stable family pushed through the restrictions. Take any
surviving extension of the pin to its block. The resulting solution
through this extension gives the required solution at $`p`$, proving
the refinement. $`\square`$
