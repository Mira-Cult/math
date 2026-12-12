# Local moments for permutation actions

We need tests of a permutation tuple applied to a fixed vector. This
allows a degree bound linear in the number of points. The decomposition
into a $`p`$-group, a group of order prime to $`p`$ and independent choices
follows the strategy of [WP-M, §3](../references.md#wp-m) and
[PW-S, §3](../references.md#pw-s). We include a proof using minimal
nonsolvable quotients and the [two-subgroup coordinates](unitriangular.md).

## Statement

Let $`A_i`$ be nonempty finite sets of size at most $`n`$ and
$`H\le\prod_i\operatorname{Sym}(A_i)`$ the solution set of subgroup
constraints of arity at most $`r\ge1`$. Throughout, the index set is finite,
$`H_C`$ denotes projection on a subset $`C`$, and $`d\ge1`$. Fix any
$`v\in\prod_i A_i`$. We use either a field or an arbitrary abelian
coefficient group killed by $`p^e`$ for a prime $`p`$ and $`e\ge1`$.

**Lemma.** In the field case put $`M=V=K`$ and use the usual pairing
into $`K`$. Otherwise write $`M`$ for the coefficient group and take tests
in $`V=\operatorname{Hom}_{\mathbb Z}(M,N)`$ for any abelian group $`N`$,
paired by evaluation into $`N`$. Suppose compatible $`M`$-tables of
arbitrary common mass on the true projections $`H_C`$ are given through
width $`b`$. If

```math
\sum_C F_C(h_C v_C)=0\quad(h\in H),\qquad F_C:\prod_{i\in C}A_i\to V,
 \qquad |C|\le d,
```

then the sum of the pairings of the displayed functions against
their tables is zero.

Take $`b=2d`$ for characteristic zero or for $`p>n`$, using $`e=1`$ for
fields of characteristic $`p`$. Otherwise put $`L`$ equal to the
largest power of $`p`$ at most $`n/p`$. We may take

```math
D=d(pL-1),\qquad
 b=d+\max\{d,r+D+[1+(p-1)(e-1)]L-2\}.                       \tag{1}
```

In particular this is linear in $`e`$ and in $`n`$ separately since
$`pL\le n`$. If $`H`$ itself is a $`p`$-group the first $`d`$ outside the
maximum can be dropped. The statement for $`p`$-power coefficients
uses only the additive structure of the tables.

The proof will separate coordinates of the solution set by bijections
commuting with all projection maps. Under such a change of coordinates
local tables push forward and remain compatible.

## Removing nonsolvable factors

If $`H`$ is nonsolvable, take a surjection $`\alpha:H\to D`$ onto a
nonsolvable group of smallest possible order. Every proper quotient of
$`D`$ is solvable. Its last stable derived subgroup $`M_0`$ is nontrivial and
perfect, lies in every nontrivial normal subgroup of $`D`$, and is the
unique minimal normal subgroup.

Write $`N_i=\ker(H\to H_i)`$, and call $`i`$ visible if
$`N_i\le\ker\alpha`$. At every other $`i`$ we have $`\alpha(N_i)\ge M_0`$.
Consequently

```math
L=\alpha^{-1}(M_0)\cap\bigcap_{i\text{ not visible}}N_i
 \quad\text{satisfies}\quad \alpha(L)=M_0.
```

Indeed when two normal subgroups have images containing $`M_0`$, their
intersection contains their commutator, whose image contains $`[M_0,M_0]=M_0`$.
This also shows there is a visible coordinate, since $`\bigcap_i N_i=1`$.

Take a Sylow subgroup of $`M_0`$ not normal in $`M_0`$. One exists, since
otherwise $`M_0`$ is a direct product of $`p`$-groups and hence solvable.
Its normalizer $`R`$ in $`D`$ is proper, and $`D=M_0R`$ by Sylow conjugacy in
the normal subgroup $`M_0`$. Write $`\Lambda=D/R`$ for the set of left cosets,
and choose representatives $`s(\lambda)\in L`$ mapping into each
$`\lambda\in\Lambda`$. Put $`J=\alpha^{-1}R`$. This is a proper subgroup of
$`H`$ defined by an additional unary subgroup restriction at any one
visible coordinate.

The bijection

```math
h\longmapsto (s(\lambda)^{-1}h,\lambda),\qquad \lambda=\alpha(h)R,
 \qquad H\longrightarrow J\times\Lambda
```

induces a bijection $`H_C\to J_C\times\Lambda`$ if $`C`$ meets the visible
coordinates, since then $`h_C`$ determines $`\lambda`$. Otherwise
$`H_C=J_C`$, since every $`s(\lambda)`$ is trivial there. These bijections
commute with restrictions, dropping the label when visibility is lost.

Repeat on the strictly smaller $`J`$ until the residual group $`B`$ is
solvable. Each step imposes only a unary restriction. The choices of
labels are independent, and at each coordinate the permutation is a
product of the chosen representatives there, in order, followed by a
permutation from $`B_i`$.

## The coprime part

Suppose first that $`p\le n`$. Choose a Sylow $`p`$-subgroup
$`P`$ in $`B`$ and a Hall $`p'`$-subgroup $`T`$ in $`B`$. For completeness, the
latter exists by induction. In a nontrivial solvable group take a minimal
normal subgroup $`A`$, elementary abelian by solvability and minimality.
Take a Hall $`p'`$-subgroup of the quotient. Its preimage suffices if
$`p\nmid|A|`$. Otherwise the extension of this quotient subgroup $`Q`$ by
$`A`$ splits. Indeed for a section $`\sigma`$ write
$`f(s,t)=\sigma(s)\sigma(t)\sigma(st)^{-1}`$ additively in $`A`$, with $`Q`$
acting by conjugation. Associativity gives

```math
f(s,t)+f(st,u)=s f(t,u)+f(s,tu).
```

Average over $`u\in Q`$, possible since $`p\nmid |Q|`$. Writing
$`a(s)=|Q|^{-1}\sum_u f(s,u)`$ gives
$`f(s,t)=s a(t)+a(s)-a(st)`$, so multiplying $`\sigma(s)`$ on the left by
$`-a(s)`$ yields a homomorphic section.

By the orders, multiplication $`P\times T\to B`$ is bijective. So is each
$`P_C\times T_C\to B_C`$ by surjectivity and coprimality. Adding unary
restrictions to $`P_i`$ defines precisely $`P`$, since the resulting subgroup
is a $`p`$-group containing $`P`$. Thus $`P`$ too is given by subgroup rows of
arity at most $`r`$.

For a field of characteristic zero, or for $`p>n`$, instead take $`P=1`$,
$`T=H`$ and no independent labels, skipping the preceding decomposition.
In all cases $`|T|`$ acts invertibly on $`V`$. Let $`Y`$ denote $`T`$ together with
all independent labels, with projections $`Y_C`$ as just described.
We have compatible bijections $`H_C\cong P_C\times Y_C`$.

For $`p\le n`$, both $`M`$ and $`V`$ are modules over
$`R=\mathbb Z/p^e\mathbb Z`$. This includes fields of characteristic $`p`$.
We first handle the permutation tests on $`P`$ alone, then recombine
with $`Y`$.

## Digit functions and their lifts

For $`a\in\mathbb F_p`$, put $`\tau(a)=\widetilde a^{\,p^{e-1}}`$ in $`R`$ for any
integral lift $`\widetilde a`$. Congruence modulo $`p^h`$ for $`h\ge1`$ implies
congruence of $`p`$th powers modulo $`p^{h+1}`$, by binomial expansion. Thus this
formula is independent of the lift, is multiplicative and satisfies
$`\tau(a)^p=\tau(a)`$. The $`\tau(a)`$ are distinct modulo $`p`$, so their pairwise
differences are units. Every function of finitely many $`\mathbb F_p`$-digits
with values in $`R`$ or $`V`$ has a unique polynomial expansion in the lifted
digits with each exponent at most $`p-1`$. This follows by the invertibility of
the Vandermonde matrix in each digit.

Give each digit a weight in $`[1,L]`$ as in the unitriangular calculation. Put
$`\Delta=(p-1)L`$. Say an expansion has bound $`D`$ if it is a sum of monomials
with coefficients $`p^h c`$ of ordinary weighted degree at most $`D+h\Delta`$,
$`0\le h<e`$, where $`c\in R`$ or $`V`$. This description allows arbitrary sums,
including repeated monomials. It is preserved by reduction of exponents using
$`X^p=X`$. Bounds add under multiplication of scalar polynomials or
multiplication of a vector polynomial by a scalar polynomial. Terms with total
$`h\ge e`$ disappear.

**Lift lemma.**
If a digit function $`f`$ has an $`\mathbb F_p`$-polynomial of weighted degree at
most $`w\le L`$, then $`\tau(f)`$ has bound $`w`$.

Indeed lift each monomial, including its coefficient, multiplicatively to $`R`$.
Call the resulting scalar terms $`m_i`$. Then

```math
\tau(f)=\left(\sum_i m_i\right)^{p^{e-1}}.
```

For a multinomial summand with exponents $`a_i`$ the valuation of its
multinomial coefficient is

```math
h=\frac{\sum_i s_p(a_i)-1}{p-1},
```

where $`s_p`$ is the digit sum in base $`p`$. This follows by summing
$`v_p(t!)=\sum_{j\ge1}\lfloor t/p^j\rfloor=(t-s_p(t))/(p-1)`$.
As $`m_i^p=m_i`$ pointwise, $`m_i^{a_i}=m_i^{s_p(a_i)}`$. For $`h<e`$ the ordinary
weighted degree is at most
$`w(1+(p-1)h)\le w+h\Delta`$. This proves the lemma.

In particular every substitution by digit maps preserving the
$`\mathbb F_p`$-weight bounds preserves these lifted bounds exactly. This
applies to the simultaneous coordinates for two subgroups and their inverses,
translation and retractions, since they have weight at most the digit being
replaced. A bound $`D`$ allows ordinary weighted degree at most $`D+(e-1)\Delta`$.
The extra allowance is paid once, independently of the number of changes of
coordinates.

## The prime-power group argument

Consider the $`p`$-group $`P\le\prod_i\operatorname{Sym}(A_i)`$ defined by
subgroup constraints of arity at most $`r`$, with $`|A_i|\le n`$. We use
the [truncated representation](unitriangular.md#a-truncated-permutation-representation),
with each coordinate conjugated into the displayed Sylow group after padding
by fixed points. Conjugate point labels along with the action. Work on the
ambient truncated unitriangular group $`U`$ and impose the image of each
projected $`P_i`$ as a unary restriction. Pull back the other subgroup
constraints to the products of the $`P_i`$. Local tables on the true projections
of $`P`$ remain compatible and locally legal in this representation.

For a point test $`\mathbf 1_{\{g_i(s)=t\}}`$, different Sylow copies for $`s,t`$
give the zero function. In a copy of size $`p^j`$, require $`g_i^{-1}(t)=s`$. The
digit $`u_a(g_i^{-1}(t))`$ for $`0\le a<j`$ is read by applying the pullback
matrix to the monomial $`u_a`$ and evaluating at $`t`$. Only entries at distances
at most $`p^a\le L`$ in that column can occur. They give an affine linear
expression in the ambient digits of weight at most $`p^a`$. Its lift has bound
$`p^a`$. Interpolate equality to the digit of $`s`$ by an ordinary univariate
polynomial of degree $`p-1`$ on the lifted residues. Multiplying over $`a`$ gives
a scalar representative of the point test with bound

```math
(p-1)\sum_{a=0}^{j-1}p^a=p^j-1\le pL-1.
```

The empty product handles a one-point copy. Thus any linear combination
with coefficients in $`V`$ of products of at most $`d`$ such tests has bound $`D=d(pL-1)`$.

Suppose a sum of such local tests vanishes on $`P`$. Use the copy
construction of the [two-subgroup proof](unitriangular.md#moment-extension) to read
each test through one incidence per variable. The resulting vector polynomial
on the ambient product of copies has bound $`D`$ and vanishes on $`H_0\cap K_0`$,
where $`H_0`$ equates variable copies and $`K_0`$ imposes the separate subgroup
constraints. In simultaneous coordinates setting all forbidden parameters to
zero gives the zero function. Every remaining monomial has a forbidden lifted
digit as a factor. It vanishes on $`H_0`$ or $`K_0`$ except possibly for a paired
$`\theta`$. For this digit split

```math
\tau(\theta)=\tau(t)+(\tau(\theta)-\tau(t)).
```

The first expression vanishes on $`H_0`$, the second on $`K_0`$ in the notation of
the paired factor. The weight increase is at most $`L-1`$. Inverting the coordinate
change still gives a sum of polynomials of bound $`D+L-1`$ each vanishing on
$`H_0`$ or $`K_0`$.

After duplication the first kind vanishes identically. For the second kind
telescope simultaneous substitution of the separate constraint retractions as
in the field argument. Each difference of a raw lifted digit of weight $`a`$ and
its retracted lift depends on one constraint scope and vanishes on legal
assignments there. Its multiplier has bound $`D+L-1-a`$, including any $`p^h`$
factor from the original coefficient. Thus its ordinary degree is at most
$`D+L-2+(e-1)\Delta`$. Every expanded summand is local on at most

```math
W=\max\{d,\ r+D+L-2+(e-1)\Delta\}
```

variables and vanishes on legal assignments there.

The compatible $`M`$-tables pair consistently with all these $`V`$-valued
polynomials. Extend the tables by zero to the ambient digit cubes on their
contexts. The unique reduced expansions above and compatibility give a
well-defined additive pairing on sums of context functions, by pairing each
monomial on the variables it uses. Thus the original test identity pairs to
zero at width $`W`$.

## The remaining factors

For $`P=1`$ set $`W=d`$. Its test identities pair to zero by compatibility
of the total masses. In all cases use the decomposition
$`H_C\cong P_C\times Y_C`$ of
[the coprime part](#the-coprime-part),
with $`Y`$ the product of $`T`$ and the independent labels. For each scope $`C`$ of
size at most $`d`$, let $`Q_C`$ on $`V`$-valued functions of $`Y`$ average over the
kernel of $`T\to T_C`$ and reset every label invisible at $`C`$ to a fixed
basepoint for that label. Write $`K_C=\ker(T\to T_C)`$ and $`\rho_C`$ for the
reset on the independent labels, using the same basepoint per label for every
scope. Thus

```math
(Q_C F)(t,\lambda)=|K_C|^{-1}\sum_{h\in K_C}F(th,\rho_C\lambda).
```

Each $`K_C`$ is normal in $`T`$, the orders act invertibly on $`V`$, and
$`\rho_C\rho_D=\rho_D\rho_C`$. The product $`K_C K_D=K_D K_C`$ is a subgroup. Each
of its elements has exactly $`|K_C\cap K_D|`$ decompositions in either order.
Thus $`Q_CQ_D=Q_DQ_C`$ is averaging over $`K_C K_D`$ followed by their common
composite reset. This includes idempotence for $`C=D`$. The images are exactly
the functions read on $`Y_C`$, as the operators discard precisely the invisible
data and fix those functions.

Let $`\mathcal C`$ be the family of all target scopes. For
$`J\subseteq\mathcal C`$ put

```math
E_J=\prod_{C\in J}Q_C\prod_{C\notin J}(1-Q_C).
```

They sum to the identity. Apply them in the $`Y`$ variable to the given identity
on $`P\times Y`$, treating each term with scope $`C`$ as a function of
$`g_C\in P_C`$ and $`y\in Y`$. Its $`E_J`$-component vanishes unless $`C\in J`$. When
$`C\in J`$ it can be read on $`Y_U`$ for *each* $`U\in J`$. For fixed $`y`$, its
dependence on $`g_C`$ is still a linear combination of products of at most $`d`$
point tests. Indeed the fixed permutations before and after $`g_i`$ merely
change the point labels, and the idempotents take scalar combinations of such
evaluations.

For each nonempty $`J`$ choose $`U\in J`$. For each $`u\in Y_U`$ keep the table
entries with $`Y_U`$-value $`u`$ on scopes $`U\cup X`$ and project to $`P_X`$. These
are compatible tables on true projections of $`P`$ through width $`W`$ when the
given width is $`d+W`$. The $`E_J`$-identity at $`u`$ pairs to zero by the $`p`$-group
argument. Summing over $`u`$ gives the original pairing with the
$`E_J`$-components, since the reads on $`Y_C`$ and $`Y_U`$ agree on true
projections. Then sum over $`J`$. If $`Y`$ is trivial we can use the $`p`$-group
argument directly. This proves the lemma. $`\square`$
