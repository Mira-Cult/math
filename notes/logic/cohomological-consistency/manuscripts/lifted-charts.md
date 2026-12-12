# Lifted charts and conditional moments

We give the normalization and the low-degree part of
[mixed interpolation](mixed-interpolation.md) used in the
[four-layer theorem](four-layers.md). The top at an individual
variable can be cyclic or elementary.

## Normalizing middle equations

Let $`F=\mathbb F_p`$, $`q=p^2`$. For each $`i`$ let $`V_i=C_q`$ or
$`F^{d_i}`$ with $`d_i\le2`$. Put $`\widetilde V_i=C_{p^3}`$ in the first
case and $`V_i`$ in the second case, with reductions $`\pi_i`$. Take a
subgroup $`R\le\prod V_i`$, and its full preimage $`\widetilde R`$.
Use degree on an abelian group $`U`$ to mean annihilating $`I^{d+1}`$ in
$`F[U]`$ for $`I`$ the augmentation ideal. Equivalently use polynomial
degree in base-$`p`$ digits of cyclic coordinates with weights
$`1,p,p^2,\ldots`$. Expand on binomial functions, using Lucas' identity
from the coefficients of $`(1+t)^x`$ in the field.

Suppose $`s:R\to F`$ obeys

```math
s(x+y)-s(x)-s(y)+s(0)=\sum_i f_i(x_i,y_i),
```

where the right side uses arbitrary scalar functions vanishing on
axes. Then there are $`Q_i:\widetilde V_i\to F`$ depending linearly
only on each $`f_i`$ such that

```math
s(\pi\widetilde x)=s(0)+\sum_i Q_i(\widetilde x_i)
                                      + H(\widetilde x),
                 \qquad \deg H\le 2p-1.                         \tag{A}
```

In particular no rank bound on $`R`$ is needed. The $`Q_i`$ vanish at
zero. A cyclic $`Q_i`$ has degree at most $`q+p-1`$. This suffices to
write a section for every scalar middle coordinate of a row in a
central tower as a function of its own lifted cyclic top plus a
polynomial of degree $`2p-1`$ on the lifted row. Indeed for
$`B w=s(x)`$ project (A) into every character of the middle quotient,
use linearity in the corrections, then apply a linear right inverse
of $`B`$ to the residual.

For a cyclic factor of any group use the parameter

```math
t=\frac1{p-1}\sum_{a\in F^*}a^{-1}([\widehat a]-1),
```

where the unit lifts form the subgroup of order $`p-1`$. These lifts
exist by repeatedly raising any representative to the $`p`$th power
until it stabilizes modulo $`p^3`$. The parameter has leading term
$`[1]-1`$ and transforms by multiplication by $`a`$ under multiplication
of the group by $`\widehat a`$. Thus in cyclic coordinates the group
algebra has these as truncated polynomial generators, each with
truncation at its own group order. Under any homomorphism a source
generator maps to a polynomial supported on degrees congruent to
one modulo $`p-1`$, by the unit action. At $`p=2`$ this is vacuous.

Write $`B_i`$ for the form on two augmentation ideals of $`F[V_i]`$
obtained by pairing with $`f_i`$. For a cyclic coordinate choose $`Q_i`$
by the prescription

```math
Q_i(t^d)=B_i(t^p,t^{d-p})\quad(p\lt d\lt q+p),
```

using evaluation on the lifted cyclic algebra on the left and old
algebra on the right. All other values on powers are zero. For
an elementary coordinate take zero.

To verify (A) evaluate the left side on a monomial in generators
$`u_1\cdots u_D`$ of $`F[\widetilde R]`$ with $`D\ge2p`$, allowing repeated
generators. For any $`p`$-subset $`A`$ of the first $`2p-1`$ positions,
separate the monomial into the product of the factors in $`A`$ and the
rest. Applying the defect identity gives

```math
\sum_i B_i\Big(\prod_{j\in A}v_{ij},\prod_{j\notin A}v_{ij}\Big)
```

where $`v_{ij}`$ is the image of $`u_j`$ in $`F[V_i]`$. Sum over all
these $`A`$. Their number is one modulo $`p`$ by the coefficients of
$`(1+t^p)(1+t)^{p-1}`$ in $`F`$.

For an elementary coordinate, expand the $`v_{ij}`$ in monomials in
at most two parameters. Each contributing choice is linear or has
degree at least $`p`$. If a higher term occurs in the selected $`A`$,
the first input has degree at least $`2p-1`$ and vanishes. A higher
term outside $`A`$ gives degree at least $`D-1\ge2p-1`$ on the second
input. If all are linear, some color (parameter) occurs at least $`p`$
times among the first $`2p-1`$ positions. For a fixed color count
$`k`$ of this color in $`A`$ the multiplicity is
$`\binom{b}{k}\binom{2p-1-b}{p-k}`$, with $`b\ge p`$ its total in the
pool. If $`k<p`$ the first binomial vanishes modulo $`p`$ unless
$`k\le b-p`$, but the second then vanishes. If $`k=p`$ the first input
is zero. This proves cancellation.

For a cyclic coordinate expand the images first in the lifted group
algebra. For any particular choice of terms let the degrees be
$`1+(p-1)h_j`$ and let $`M=\sum h_j`$. The first input to $`B_i`$ has
exponent $`p+(p-1)b`$ where $`b=\sum_{j\in A}h_j`$. The two inputs
together have degree $`d=D+(p-1)M`$. Exponents at least $`q`$ give
zero on the corresponding input. The generating function for the
choices of $`A`$ is

```math
\sum_A z^{\sum_{j\in A}h_j}
       =1+\sum_A\prod_{j\in A}(z^{h_j}-1).
```

Indeed on expanding $`z^{h_j}=1+(z^{h_j}-1)`$, every nonempty proper
selection of $`l<p`$ elements has coefficient
$`\binom{2p-1-l}{p-l}=0`$ in $`F`$. Each nonzero extra product on the
right is divisible by $`(z-1)^p=z^p-1`$ with quotient of degree at
most $`M-p`$. Hence each of its monomials has exponent $`b\ge p`$ or
$`b\le M-p`$. In the former case the first input vanishes. In the
latter the second input has degree at least
$`D-p+(p-1)p\ge q`$ and vanishes. Thus only the constant one on the
right contributes, giving $`B_i(t^p,t^{d-p})`$ if $`d<q+p`$, exactly
$`Q_i`$ on the projected product. This proves (A).

## Hidden row coordinates and conditional descent of low moments

Use the system $`T`$ and the solution as origin from the
[four-layer theorem](four-layers.md#true-quotient-projections). Thus $`V`$ is a product of cyclic $`C_{p^2}`$ and
elementary rank-at-most-two factors, $`\widetilde V`$ replaces cyclic
factors by $`C_{p^3}`$, and $`\pi:\widetilde V\to V`$ is the reduction.
Put $`F=\mathbb F_p`$. Use tildes for full preimages, including on
row top groups $`R_C`$, the top solution space $`\mathcal X`$, and the
subgroup $`X`$ of tops admitting a global middle lift. Explicitly
$`\mathcal X`$ is defined by $`x_C\in R_C`$ on every row. For
$`\sum_C\ell_C B_C=0`$ as a form on global middle labels put
$`\gamma(x)=\sum_C \ell_C s_C(x_C)`$ on $`\mathcal X`$. By the defect
formula each $`\gamma`$ is additive, and $`X`$ is the common kernel of
these forms by linear elimination. Hence $`p\mathcal X\subseteq X`$.
Write $`\widetilde R_C=Y_C`$. Work at any
prime $`p`$ with $`p`$-adic integer tables. All expected values
are computed by linearity on the separate scopes as usual.

Use three types of field functions as tests.

1. Low digits $`l`$ of the ambient cyclic coordinates and all elementary
   coordinates have weight one.
2. Any additive $`a:\widetilde R_C\to F`$ on one row has weight $`p`$.
3. Given an additive $`b:\widetilde R_C\to C_{p^2}`$ whose low digit
   is a linear combination of the low ambient coordinates of that
   row, assign weight $`p`$ to its second digit. Use the convention
   $`b=[b_0]+p b_1`$ mod $`p^2`$ with Teichmüller representatives $`[\ ]`$.

Allow singleton ambient coordinates as rows with full top group.
Each of these readings is an integral function on the row top with
a chosen lift of its field output. Take arbitrary lifted $`T`$
tables (forget only the bottom and allow any lifts of the top).
For example the original tables push forward choosing any unary
sections of $`\pi`$.

**Claim.** For every integer $`d\ge1`$, on compatible lifted $`T`$ tables
of width $`(d+20)(r+p)`$ the expectation modulo $`p`$ of field polynomials
of weighted degree at most $`dp`$ in these readings depends only on
their values on $`\widetilde X`$. This vanishing rule remains valid
against a further arbitrary tester on one full row. Without middle
equations the corresponding space is $`\widetilde{\mathcal X}`$.
For low polynomials alone the rule for $`\widetilde{\mathcal X}`$
holds also modulo $`p^3`$ at width $`(d+50)(r+p)`$, in Teichmüller
representatives.

## Shape of the residual of cyclic normalization

Recall that the normalized row right sides have form

```math
B_C(w-Q(\tilde x))=H_C(\tilde x)
```

where $`Q`$ is unary in the individual lifted top labels, and each
component of $`H_C`$ has intrinsic group-algebra degree at most $`2p-1`$
on $`\widetilde R_C`$ as in the normalization above. In fact its degree
in the readings above is at most $`2p`$. In particular, all the
middle cancellations $`\gamma`$ cutting out $`\widetilde X`$ in
$`\widetilde{\mathcal X}`$ are sums of these low-degree residuals.

To verify the stronger degree bound, choose direct cyclic generators
of $`\widetilde R_C`$ adapted modulo $`p`$ to the kernel of projection to
the low digits. Here adaptation means that some generators have
independent low values and the others have low value zero. Such
generators exist by echelon elimination, processing generators in
order of increasing order. Subtracting linear combinations of the
preceding generators from a new one retains its cyclic order and
the direct product. For any generator with independent low value
the first digit of its cyclic coordinate is an ambient low linear
combination, and its second digit if present is of type 3.

Call the other generators hidden. In the Teichmüller parameters of
the normalization above each hidden generator maps to zero in every
elementary coordinate. In a cyclic coordinate of $`\widetilde V`$ its
parameter maps to $`\delta t^p`$ plus terms of degree at least $`p^2`$,
where $`\delta\in F`$. Indeed the homomorphism sends that generator
to $`p\widehat\delta`$ modulo $`p^2`$, and the assertion follows from
Teichmüller covariance, Frobenius and the kernel of reduction to
the cyclic group of order $`p^2`$.

Consider any product of at least two parameters involving a hidden
generator. Compute the original $`s_C`$ on the product by the defect
identity, splitting off that one hidden generator. In the old group
algebra the hidden parameter is exactly $`\delta t^p`$ in a cyclic
coordinate. Thus this contribution is exactly the $`Q_i`$ term there
from the leading part $`\delta t^p`$ on the lifted product. All powers
of degree at least $`p^2+p`$ are killed by $`Q_i`$. Hence any discrepancy
can only come from an image term of degree at least $`p^2`$ and at
most $`p-1`$ further ordinary generators, with no further hidden one.
This proves that $`H_C`$ is jointly affine in the hidden first digits
and independent of all higher hidden digits. Its coefficients there
have degree at most $`p-1`$ in the independent low digits. In detail,
the change from the ordinary augmentation generator to the
Teichmüller parameter has linear coefficient one and only higher
terms besides, so the same vanishings hold for ordinary parameters.
Use the binomial dual basis and Lucas as in the normalization above.
All remaining terms have intrinsic degree at most $`2p-1`$ and involve
only nonhidden generators. This proves the assertion.

## Extra precision for linear identities

Any identity on $`\widetilde{\mathcal X}`$ which is a sum of row
characters into $`C_{p^3}`$ holds in expectation modulo $`p^3`$,
also against arbitrary further testers whenever the latter and one
more whole row fit. Extend each character to the ambient product
using character extension into $`\mathbb Q/\mathbb Z`$ and the exponent
bound. Their sum is a sum of single-row annihilators by duality.
Split all ambient characters into their individual unary readings
to justify the replacements. After the annihilators vanish what
remains is a sum of zero unary characters.

More precisely, for such an identity the sum of any integer lifts of
the row terms is replaceable by $`p^3`$ times a sum of integer functions
each supported on one row. Indeed each extension step agrees modulo
$`p^3`$ on its legal row, and similarly the vanishing of each local
annihilator. After these changes the remaining exact unary sums
are individually multiples of $`p^3`$. This replacement holds against
any further integer tester with the indicated allowance of one row,
and can be repeated in separate factors of a product.

In particular, take any integer combination $`L`$ of lifted additive
field readings of types 1 and 2, vanishing modulo $`p`$ on
$`\widetilde{\mathcal X}`$. Apply this rule to $`p^2 L`$ and divide by
$`p^2`$. Thus $`L`$ is replaceable in expectations by $`p`$ times a sum
of single-row readings. In $`L^h`$ we may replace any $`j\le h`$ factors,
gaining divisibility by $`p^j`$. In particular $`L^p`$ integrates to
zero modulo $`p^2`$ using two replacements. When some of the additive
readings here already occupy full rows we will apply this only to
low forms involving at most a fixed number of such rows and any
number of individual low digits.

## Descent to the linear top

Restrict all readings to $`\widetilde{\mathcal X}`$. Choose a basis
of their additive field readings by first taking a basis of the
low digits and then extending it by readings of type 2. Each
omitted low or additive reading may be replaced in expectations
modulo $`p`$ by its chosen linear combination by the preceding rule.

For type 3, choose some of the $`b`$ whose low digits form a basis
of the span of the low digits of all these characters. For any
other $`b`$ we have an identity

```math
b=\sum_j c_j b_j+p a
                 \quad\text{on }\widetilde{\mathcal X},
```

where $`c_j`$ are ordinary integers, and $`a`$ is an additive field
character there. The character $`a`$ need not a priori be a sum of
our row readings. We handle this by the following convention.

Represent the low part of each such $`b`$ by an integer linear
combination $`B_b`$ of the individual lifted low digits of its row.
Use $`b'_1=(b-B_b)/p\bmod p`$ in place of $`b_1`$. They differ by a
low polynomial of degree at most $`p`$ because
$`[b_0]\equiv B_b^p\bmod p^2`$. More generally
$`(B_b^p-B_b)/p`$ modulo $`p`$ is a polynomial of degree at most $`p`$,
by reduced interpolation on all low digits.

Put $`L=B_b-\sum c_j B_{b_j}`$. Adjoin the following expression as a
further virtual additive reading of weight $`p`$:

```math
a=b'_1-\sum_j c_j b'_{j1}
                         +(L-L^p)/p\bmod p .                    \tag{1}
```

The expression is a polynomial of weight at most $`p`$, using the
same reduced interpolation on individual low digits. It agrees
with $`a`$ on $`\widetilde{\mathcal X}`$, since $`L`$ is divisible by $`p`$
there. In expectations after multiplying (1) by $`p^2`$, this reading
is replaceable modulo $`p^3`$ by $`p(b-\sum c_j b_j)`$. Indeed their
difference is $`-pL^p`$ modulo $`p^3`$ and the extra precision rule
applies to this $`L`$. Only two whole rows and $`p-2`$ further low
digits are needed in addition to the tester. Therefore every
linear identity of the additive readings, including all virtual
additions, still holds in expectation modulo $`p`$. Multiply by
$`p^2`$, use the replacements, then apply the row character rule
and divide back. Enlarge the additive basis accordingly.

The resulting coordinates on $`\widetilde{\mathcal X}`$, consisting of
the additive basis and the $`b'_{j1}`$ for the chosen low basis of
type 3, range over a full field cube. Indeed the additive basis
has full projection and the latter digits can be varied freely
by adding $`p z`$ for $`z\in\widetilde{\mathcal X}`$, by independence
of the low digits of the $`b_j`$. All changes are weight-preserving
in the sense of not increasing polynomial degree. Thus every
polynomial vanishing on $`\widetilde{\mathcal X}`$ pairs to zero.
Substitute these expressions one factor at a time and use reduced
polynomial uniqueness on the full cube.

## Descent through middle equations

Each $`\gamma`$ is additive on $`\widetilde{\mathcal X}`$ by defect
cancellation and is a sum of $`H_C`$ by the middle equations, with
degree at most $`2p`$ in our readings. On the preceding full cube
its value depends only on the additive coordinates, since it
vanishes under addition of $`p z`$ and that varies all remaining
coordinates freely. Hence it is a linear form in the additive basis.
By the descent just proved the linear form can be replaced in
expectation by that sum of $`H_C`$, even against an additional tester.
Replacing each $`H_C`$ in turn by its middle equation gives zero in
expectation since all coefficients of $`w-Q`$ cancel.

Consequently on $`\widetilde X`$ the sole further conditions are
linear identities on the additive coordinates, with all such
identities available in expectations by the preceding paragraph.
Choose independent coordinates in their image by a linear basis
giving priority to weight-one readings. Once again the substitutions
do not increase degree, and a polynomial zero there integrates to
zero by reduction in those independent coordinates. This proves
the field claim. To check costs, each monomial of weight at most
$`(d+2)p`$ uses at most $`d+2`$ full rows and $`(d+2)p`$ additional low
coordinates even after expanding the virtual readings. The character
steps need at most two further rows and $`p`$ additional low coordinates,
and one more row may be retained as external tester. This is within
the stated bound.

## Precision three for low moments

Modulo $`p^3`$ use the polynomial

```math
F_3(X)=(1-p)X^p+p X^{2p-1}
```

for the Teichmüller lift of the residue when $`p\ge3`$. Indeed at
$`x=\alpha+p u`$, $`\alpha`$ a Teichmüller representative,
$`\alpha^p=\alpha`$ and the first-order discrepancies cancel
modulo $`p^3`$ by the binomial expansion. At $`p=2`$ use $`F_3(X)=X^4`$
instead. All powers in $`F_3`$ are at least three and at most $`2p`$.
For a low relation $`L`$ vanishing modulo $`p`$ on
$`\widetilde{\mathcal X}`$, $`F_3(L)`$ consequently integrates to zero
modulo $`p^3`$ against other low tests and the optional external
tester by three replacements as above.

Choose a low linear basis including the equations of its image on
$`\widetilde{\mathcal X}`$. Modulo $`p^3`$ a substitution of low linear
forms increases total degree by at most $`4p`$: each substituted lift
is $`F_3`$ of an integer linear form and differs from that linear
form by $`p`$ times a polynomial of degree at most $`2p`$ by reduction
and interpolation. At most two changes are needed per product.
In the new coordinates the terms of a polynomial vanishing on the
low image all contain an equation coordinate, by interpolation over
the lifted digits. Substituting back the other factors increases
degree by at most another $`4p`$. The vanishing for each equation
coordinate times this tester has just been proved. The stated width
allows all the observations used. $`\square`$
