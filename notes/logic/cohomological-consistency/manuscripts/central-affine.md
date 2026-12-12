# Saturated level p on central extensions of abelian groups

Take a prime $`p`$ and arbitrary finite abelian $`p`$-groups $`V_i,W_i`$.
Each variable has its own domain $`V_i\times W_i`$ with the operation

```math
m((x,u),(y,v),(z,w))=(x-y+z,u-v+w+f_i(x,y,z)),
```

where $`f_i(x,x,z)=f_i(x,y,y)=0`$. Every row is preserved by these
operations. The groups may be trivial. We call $`V_i`$ the top and
$`W_i`$ the bottom. This includes the
[vector space case](vector-growth.md) at a single prime.

**Theorem.** Full [saturated integer affine level](nilpotent.md#from-tables-to-a-functional)
$`p`$ suffices independently of the group orders, exponents and
arities. At maximum arity $`r\ge1`$ there are two further assertions
on the original variables.

* If $`p^e`$ annihilates all $`W_i`$ and $`t=\min(e,p)`$ for $`e\ge1`$, a compatible
  mass-one system of locally legal integer tables at width
  $`p+t(r-1)`$ suffices.
* If both tops and bottoms have exponent dividing $`p`$, a compatible
  mass-one system over $`\mathbb F_p`$ at width **$`r+p-1`$** suffices.

These upper bounds require only the stated tables. In the integer
version, if they are witnesses of a stable family pinned on one
whole variable block, the [prescribed block](#a-prescribed-block)
may be honored in the solution, counting blocks for the arity
and width.
The integer assertions hold also with $`p`$-adic integer tables.
For odd $`p`$ and $`r\ge3`$ the vector space bound on original variables
is sharp even with integer weights and every pin, by the
[five-sort example with longer rows](flow-width.md). At arity two its
[binary encoding](small-templates.md#integer-witnesses-and-binary-encoding)
has width $`p+1`$, also sharp, since the tuple sorts can be
put in the same form by [choosing fiber origins](vector-growth.md#growth).

We first prove the two integer assertions. In the case $`e=0`$ the
tops are the whole domain and taking unary means suffices. Assume
$`e\ge1`$ below.

## Bottom cancellation

Use $`J=\mathbb Q/\mathbb Z`$, restricting if desired to its subgroup
annihilated by $`p^e`$. Each row has affine top projection and common
bottom direction subgroup by the
[row structure argument](vector-growth.md#row-structure), which uses
only the group laws. Empty rows reject and true nullary rows can be
removed. Center the tops at the means of the unary tables,
translating each $`f_i`$ accordingly. Then the row top projections
are subgroups $`R_C\le\prod_{i\in C}V_i`$. Here indices are positions
and may repeat, with distinct occurrence projections when needed.
Write $`\delta g(x,y,z)=g(x-y+z)-g(x)+g(y)-g(z)`$. A character of
the product of bottom groups vanishing on the row's common bottom
direction has components $`\lambda_{Ci}`$. Its value $`g_C`$ on
the row depends only on the top, giving

```math
\sum_i \lambda_{Ci}u_i=g_C(x_C),\qquad
    \delta g_C=\sum_i \lambda_{Ci} f_i
```

where on the right each $`f_i`$ has its own projected inputs. The
first equality holds on the whole row, and the second on $`R_C^3`$
by compatibility. All values are killed by $`p^e`$. To obtain a
solution above top zero it suffices to show

```math
\sum_C g_C(0)=0                             \tag{1}
```

for every selection of characters with $`\sum_C\lambda_{Ci}=0`$ at
each variable, including all its occurrences. Indeed the row fiber
at zero is a coset, and a failed simultaneous lift is detected by a
character of the product of the row bottom quotients vanishing on
the image of all global bottom choices. Equivalently use separation
by characters of the finite abelian cokernel.

Project the given tables to the centered tops. They are supported on
subgroups at each vertex, and on subgroups of locally legal choices
for raw data. For saturated data use the lists of at most $`p`$ row and
variable vertices with their selection, duplication and arrow laws.
Convolution and the pushforward $`\Psi`$ under multiplication by $`p`$
commute with all these linear coordinate maps. Subtract the point
mass at zero on every such context, writing $`z`$ for the resulting
compatible family of mass zero. Its mean is zero on every context.
Fix a cancellation as above, and define

```math
\Phi(z)=\sum_C\langle g_C,z_C\rangle .
```

Here $`z_C`$ is the table on the row top, in the saturated case from
that row vertex, and in the raw case read on its full scope. By
the bottom equations and the unary marginals,
$`\Phi(z)=-\sum_C g_C(0)`$. We show $`\Phi(z)=0`$.

## The cyclic identity

On every context form

```math
D(z)=\frac{z^{*p}-\Psi z}{p}
```

using convolution powers. This is integral by Frobenius in the
commutative group ring. It is again a compatible family of mass zero.
For any compatible family $`z`$ of mass zero we will have

```math
\Phi(D(z))=-\Phi(z).                      \tag{2}
```


For a row $`C`$ put

```math
Z_C=z_C^{\otimes p}-\mathrm{diag}_* z_C
                   \quad\text{on }R_C^p .
```

Take $`\sigma`$ the cycle of the $`p`$ slots. The splitting arguments below supply
tables $`Y_C`$ such that

```math
\sum_{j=0}^{p-1}\sigma^j Y_C=Z_C,
```

and whose projections to $`V_i^p`$ agree modulo $`p^e`$ across every
occurrence of variable $`i`$. In particular $`Y_C`$ has mass zero.
Apply to this identity the cyclically invariant operator that pushes
a table forward under addition of the slots and subtracts the sum of
the individual slot pushforwards. Since all marginals of
$`z_C^{\otimes p}`$ on a single slot are zero, division by $`p`$ gives

```math
(+)_*Y_C-\sum_j(\mathrm{pr}_j)_*Y_C=D(z_C)+z_C .
```

On $`R_C^p`$ we have

```math
g_C(\textstyle\sum_j x_j)-\sum_j g_C(x_j)+(p-1)g_C(0)
 =\sum_i\lambda_{Ci}\sum_{j=1}^{p-1}
      f_i(\textstyle\sum_{k\le j} x_{ki},0,x_{j+1,i}).
```

This follows by successive uses of $`\delta g_C`$ with middle input
zero. Integrate against $`Y_C`$ and sum over rows. The right sides
cancel by their common variable projections modulo $`p^e`$.
The constant terms integrate to zero. This proves (2).

The initial $`z`$ lies in the square $`I^2`$ of the augmentation ideal
on each context. Indeed $`v\mapsto [v]-1\bmod I^2`$ is a homomorphism,
so this follows from zero mass and zero mean. In each finite abelian
$`p`$-group ring over $`\mathbb Z_p`$ put $`K=(p)+I`$. Then

```math
D(K^k I^2)\subseteq K^{k+1}I^2\quad(k\ge0).
```

For completeness $`\Psi I\subseteq KI`$, $`D(I)\subseteq I`$,
and $`D(ab)=D(a)b^p+(\Psi a)D(b)`$. For a product $`y`$ of $`d\ge2`$
augmentation elements this gives $`D(y)\in K^{d-1}I^d`$.
For $`p^\ell y`$ with $`\ell+d=k+2`$, the further term
$`D(p^\ell)y^p`$ when $`\ell>0`$ lies in $`K^{\ell-1+pd-2}I^2`$
as required. In the sum rule for $`D`$ all cross terms lie in
$`(K^k I^2)^p`$. Powers of $`K`$ tend to zero $`p`$-adically since modulo
$`p`$ the augmentation ideal is generated by finitely many nilpotents.
Thus $`D^j(z)`$ eventually vanishes modulo $`p^e`$, and (2) yields (1).

## Cyclic splitting at saturated level p

Write $`E`$ for the direct sum of the free $`\mathbb Z_p`$-modules on
the variable and row top alphabets. Let $`U\le E`$ be the submodule
of families satisfying all the arrow equations. It is primitive,
hence a direct summand. Assemble the one-slot marginals of $`z`$
into $`m\in U`$, and the ordered $`p`$-slot tables into $`M\in E^{\otimes p}`$.
The arrow laws in each slot give $`M\in U^{\otimes p}`$ by the direct
summand property. Now

```math
Z=m^{\otimes p}-M\in U^{\otimes p}.
```

It is symmetric. Each coefficient at a pure tensor $`a^{\otimes p}`$
in a basis expansion is divisible by $`p`$. This holds in the point
basis of $`E`$ by duplication and Frobenius. It then holds after
applying any linear form in all slots, since every nonconstant
orbit of the cycle has length $`p`$. The dual basis of $`U`$ extends
to $`E`$.

Choose one basis tensor from each nonconstant orbit and give it
the orbit coefficient, using zero elsewhere on that orbit. Divide
the pure coefficients by $`p`$. This gives $`Y\in U^{\otimes p}`$ whose
cyclic sum is $`Z`$. Project onto each row alphabet in all $`p`$ slots.
The resulting $`Y_C`$ have the desired cyclic sums by duplication and
agree on all variable projections exactly.

## Raw splitting with only t full rows

The case $`t=p`$ is immediate from saturation. Assume $`t=e<p`$.
Use $`E`$ now only on the variable alphabets. Assemble $`m`$ and $`M`$
from the one-slot and $`p`$-slot raw marginals on variables, allowing
repetitions. Put $`Z=m^{\otimes p}-M`$ as before. For each row $`C`$
write

```math
L_C=\mathbb Z_p[R_C],\quad
 E_C=\bigoplus_{i\in C}\mathbb Z_p[V_i],\quad
 A_C:L_C\to E_C,\quad P_C:E\to E_C
```

for the ordinary incidence marginals of a row table and selection of
the row's variable components respectively. Set

```math
U=\{v\in E:P_C v\in A_C L_C\text{ for every }C\}.
```

Take Smith bases, writing $`U=\sum_j p^{b_j}\mathbb Z_p v_j`$ in
a basis of $`E`$, with $`b_j=\infty`$ for missing directions.

We claim each coefficient of $`Z`$ at $`(j_1,\ldots,j_p)`$ has valuation
at least the sum of the $`t`$ largest of $`b_{j_1},\dots,b_{j_p}`$.
Indeed every rational linear form on $`E`$ integral on $`U`$ is a sum
of an integral linear form on $`E`$ and forms $`\lambda P_C`$ with
$`\lambda`$ rational integral on $`A_C L_C`$. To see this, reduce its
values modulo $`\mathbb Z_p`$ to get a homomorphism out of $`E/U`$
to $`\mathbb Q_p/\mathbb Z_p`$. Extend it to the direct sum of
$`E_C/A_C L_C`$ by divisibility, since the $`P_C`$ jointly embed
$`E/U`$ there. Lift the component maps to rational forms using bases
of $`E_C`$. Equivalently apply the elementary Smith argument for
extending a homomorphism to a divisible module over a discrete
valuation ring.

Apply such forms in at most $`t`$ slots of $`Z`$, with integral forms
on the others. Each component form $`\lambda P_C`$ can be evaluated
on one whole row, since $`\lambda A_C`$ is integral on $`L_C`$. Thus
the evaluations of $`M`$ are integral by the raw tables on at most
$`p+t(r-1)`$ variables, using the marginal laws to expand multilinearly.
The evaluations of $`m^{\otimes p}`$ are integral as well.
Use $`v_j^*/p^{b_j}`$ in the chosen slots. If $`b_j=\infty`$ take an
arbitrarily large finite power in the denominator. This proves
the claim.

Write bars for reduction modulo $`p`$ and put

```math
U_1=\bigcap_C \bar P_C^{-1}\operatorname{im}(\bar A_C)
                    \subset \bar E=E/pE .
```

The image of $`U`$ lies in $`U_1`$ and may be smaller. We construct
$`Y`$ over the $`p`$-adic integers with the following properties.

1. $`\sum_{j=0}^{p-1}\sigma^jY=Z\pmod{p^e}`$.
2. $`P_C^{\otimes p}Y`$ lifts through $`A_C^{\otimes p}`$ modulo
   $`p^e`$ for every row.
3. $`Y(\lambda,\ldots,\lambda)=Z(\lambda,\ldots,\lambda)/p \pmod{p^e}`$ for every integral dual form $`\lambda`$ on $`E`$.

Pure coefficients of $`Z`$ are divisible by $`p`$ by symmetry,
duplication and Frobenius, as in the saturated proof.
First split every nonconstant orbit of valuation less than $`e`$,
assigning the coefficient to one orbit member. Its valuation
dominates the sum of all its exponents, so this term belongs to
$`U^{\otimes p}`$. On every pure orbit with $`b_j=0`$, divide its
coefficient by $`p`$, regardless of valuation. Discard everything
else. This defines $`Y_0\in U^{\otimes p}`$ satisfying the first two
conditions.
For any $`\lambda`$ the discrepancy in 3 is

```math
Z(\lambda,\ldots,\lambda)/p-Y_0(\lambda,\ldots,\lambda)
     \equiv p^{e-1}\bar\lambda(u)\pmod{p^e},
 \quad
 u=\sum_{b_j>0}
     \overline{\frac{Z(v_j^*,\ldots,v_j^*)}{p^e}}\,\bar v_j.
```

Indeed omitted nonconstant orbits have $`p`$ equal contributions
before division, and on each pure orbit the $`p`$-th power of a
residue equals that residue.

We claim $`u\in U_1`$. By linear algebra it suffices to test
$`\bar\lambda=\bar P_C^*\bar\mu`$ annihilating the corresponding
individual row image, that is, $`\bar A_C^*\bar\mu=0`$. Take any
integral lift $`\mu`$ and put $`\lambda=P_C^*\mu`$. By raw compatibility

```math
Z(\lambda,\ldots,\lambda)=
      Z_C(A_C^*\mu,\ldots,A_C^*\mu)\equiv0\pmod{p^p}.
```

Also $`\lambda(U)\subset p\mathbb Z_p`$, so
$`Y_0(\lambda,\ldots,\lambda)\equiv0\pmod{p^p}`$. Since $`p>e`$,
the displayed discrepancy implies $`\bar\lambda(u)=0`$, as required.

Use an arbitrary lift $`\widetilde u`$ and take

```math
Y=Y_0+p^{e-1}\widetilde u^{\otimes p}.
```

This preserves 1, and 2 follows from $`u\in U_1`$. Frobenius yields 3.

In each row choose a lift $`Y'_C`$ as in 2 and form
$`D_C=Z_C-\sum_j\sigma^jY'_C`$. The image
$`A_C^{\otimes p}D_C`$ vanishes modulo $`p^e`$ by 1 and 2. Every
pure dual evaluation of this image vanishes modulo $`p^{e+1}`$ by
2 and 3, since cyclic summation multiplies a pure evaluation by
$`p`$. Use Smith bases for $`A_C`$. Split $`D_C`$ integrally in the
source basis, which is possible by the same pure divisibility
as in the original proof. The image of this split still vanishes
modulo $`p^e`$. On nonconstant orbits no factor is lost and every
orbit member incurs the same Smith scaling. On pure orbits one
factor $`p`$ is lost, compensated by the stronger divisibility of the
image on these orbits. Adding this split to $`Y'_C`$ gives the required
exact local cyclic sums and common variable projections modulo $`p^e`$.

## Prime-field tables on vector spaces

Now assume $`pV_i=pW_i=0`$ and work over $`\mathbb F_p`$. The
centering and character cancellation arguments still apply.
Identify $`J[p]`$ with $`\mathbb F_p`$. We need a replacement for
division by $`p`$ in (2).

On a top group $`V`$ of exponent dividing $`p`$, for any mass-zero
table $`z`$ choose an integral mass-zero lift $`\widehat z`$. Define

```math
D(z)=\widehat z^{*p}/p\bmod p .
```

This is integral before reduction, by Frobenius and
$`\Psi\widehat z=0`$. It is independent of the lift. Replacing
$`\widehat z`$ by $`\widehat z+pB`$ changes the convolution power by
a multiple of $`p^2`$ by the binomial theorem. It therefore commutes
with the linear projections of the tables, including for repeated
arguments. The starting table has zero mean, so any such lift has
zero mean in $`V`$. On each context the iterates are reductions of
the corresponding $`p`$-adic iterates above and hence eventually
vanish. We only need the cancellation identity (2).

Use the variable spaces $`E`$, $`E_C`$ and maps $`A_C,P_C`$ of the
raw splitting, now over $`\mathbb F_p`$. Again take
$`U=\bigcap_C P_C^{-1}\operatorname{im}(A_C)`$ and form $`m,M,Z`$
from the raw family. Then $`Z\in U^{\otimes p}`$. Indeed in each
slot $`P_C`$ maps into $`\operatorname{im}(A_C)`$ even with all other
variables fixed at arbitrary labels in the other slots.
This follows by using their joint table with the full row, at a
cost of $`p-1+r`$ variables. It holds for $`m`$ by the same argument.
Take a basis of $`E`$ extending one of $`U`$ to intersect these
conditions in every slot.

All pure coefficients of $`Z`$ vanish in any basis of $`U`$, by
Frobenius and the orbit argument from the saturated proof.
Thus there is a cyclic split $`Y\in U^{\otimes p}`$. For each row
lift $`P_C^{\otimes p}Y`$ through $`A_C^{\otimes p}`$ and form
$`D_C`$ as before. It is in $`\ker A_C^{\otimes p}`$, is invariant
under the cycle, and has zero pure coefficients in any basis.
Choose a basis of the row table space extending a basis of
$`\ker A_C`$. Every contributing orbit has at least one factor
from that kernel. Splitting each orbit inside the kernel thus
gives $`Y_C`$ with cyclic sum $`Z_C`$ and the required common
variable projections.

On $`R_C^p`$ put

```math
H_C(x_1,\ldots,x_p)=
 g_C(\textstyle\sum_j x_j)-\sum_j g_C(x_j)+(p-1)g_C(0).
```

Its integral against $`Y_C`$ is independent of the choice of cyclic
split. The difference of two splits has cyclic sum zero. On a
nonconstant orbit its coefficients sum to zero and $`H_C`$ is
constant. On a constant tuple $`H_C`$ itself is zero since
$`pV_i=pW_i=0`$. In particular one may compute this integral using
a split over the integers of
$`\widehat z_C^{\otimes p}-\operatorname{diag}_*\widehat z_C`$
reduced modulo $`p`$. Such a split exists separately in each row
by orbit selection and the divisibility of the pure coefficients.
The previous calculation now gives

```math
\langle H_C,Y_C\rangle=\langle g_C,D(z_C)+z_C\rangle .
```

Use the compatible field splits to sum these identities over all
rows. The left sides cancel by the same polarization formula.
This gives (2), proving the prime-field assertion.

## A prescribed block

Group each block of variables into one variable taking values in
the product of their domains, and pull the rows back to full
blocks. This retains the operation in the statement and the same
bound on the bottom exponent. Use the tables on unions of full
blocks. A stable family restricts to these contexts. We may take
the greatest such family containing it, still using the original
witness at the specified block $`x`$. That family is closed under
the Mal'tsev operation by the product of pinned witnesses as in
[the Taylor argument](taylor-bound.md#setup-and-operations-on-families).
The new tables are centered at the means of our chosen witness.

The top projection of each block support is a subgroup since it is
closed under the abelian heap and contains zero after centering.
Use these subgroups as top alphabets and intersect the row top
groups with their products. This retains all supporting tables.
The mass-zero family $`z`$ in the cyclic argument has $`z_x=0`$, as
does every iterate under $`D`$. We require each cyclic split to
project to zero on $`x`$ modulo $`p^e`$.

For $`t=p`$ pass to the saturated tables, with each row vertex
reading its full row. In the saturated split choose a basis of the
arrow-compatible module adapted to the kernel of projection to $`x`$.
The kernel splits since the image is free. The projection of $`Z`$
to $`x`$ in all slots is zero by duplication, so every nonzero term
has at least one factor from the kernel. Splitting preserves this.

In the raw proof for $`t=e<p`$, $`U`$ projects onto the full free
module $`E_x`$ on the top alphabet of $`x`$. Indeed the other pinned
witnesses supply every basis vector, using their compatible unary
and row tables on the same centered alphabets. Choose a section
with image $`E'\subseteq U`$. Then both $`E`$ and $`U`$ split off $`E'`$,
with respective complements the kernels of projection. Choose a
Smith basis on these kernels and any basis of $`E'`$. Again every
term of $`Z`$ has at least one factor in the kernel of projection.
Therefore $`Y_0`$ projects to zero at $`x`$ in all slots, and $`u`$
does too. This gives the required zero projection of $`Y`$ modulo
$`p^e`$, retained by all the local lifts and corrections.

Add bottom pin equations at $`x`$ for the character test at top zero.
These pins already have the desired means. In (2) the contributions
at the other blocks cancel as before, and at $`x`$ they vanish
individually since the cyclic splits have zero projection. The
constant pin equations contribute nothing to $`\Phi`$ on mass-zero
tables. Thus the bottom equations are solvable with these pins.
The chosen top zero also honors the point mass, proving the claim.
