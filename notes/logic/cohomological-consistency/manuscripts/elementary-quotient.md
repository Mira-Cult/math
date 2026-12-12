# Integer level p for an abelian normal subgroup with elementary abelian quotient

**Theorem.** Let $`p`$ be prime. Suppose each variable group $`G`$ is
a finite $`p`$-group with an abelian normal subgroup $`A`$ such that $`G/A`$
is elementary abelian. Use arbitrary cosets of subgroups of products
as constraint tables. Full saturated integer affine level $`p`$ suffices,
independently of group order, arity and nilpotence class. We use the
[diagram and level conventions](nilpotent.md#from-tables-to-a-functional)
of the class bound. In particular raw integer width $`rp`$ suffices
when the arity is at most $`r`$.

The bound is [sharp for every prime](prime-class.md).
For $`p=2`$ this gives the exact saturated integer level **two** for
the full coset language of every nonabelian group of this form, at
each arity bound $`r\ge4`$. This includes all nonabelian dihedral
$`2`$-groups and the generalized quaternion and semidihedral groups.
The integer cases of the dihedral question in
[Gkantzounis, §8](../references.md#gk) follow.

We give a word construction different from the class argument. Its
input is the first $`p`$ signed moments on the diagram. The word must
respect each arrow as an operation on these groups. We first describe
words by integral walks, then obtain the required walk coefficients
from a power series in a commutative group algebra.

## Words as walks

At a vertex with finite nonempty alphabet $`D`$, set
$`V_D=C_p^D`$, written multiplicatively with standard generators $`u_i`$.
A word on the alphabet gives a walk from $`1`$ in this group. Letter
$`i`$ traverses a directed edge $`v\to vu_i`$ and its inverse traverses
one backwards. Record the endpoint $`v_*`$ and the signed edge counts
$`C_i\in\mathbb Z[V_D]`$, with the coefficient at $`v`$ counting the
edge starting at $`v`$. Then

```math
\sum_{i\in D}(u_i-1)C_i=v_*-1 .                              \tag{1}
```

The exponent sum is $`\sum_i\varepsilon(C_i)`$, with
$`\varepsilon(\sum a_g g)=\sum a_g`$.

Choose $`p^e`$ an exponent of every group in the instance, including
the products at tuple vertices. **Word values in any of these groups
depend only on the endpoint and on the counts modulo $`p^e`$.** Indeed
for any substitution $`g_i`$, the quotient values modulo $`A`$ determine
a homomorphism on $`V_D`$. Choose representatives $`t_v`$ of its values,
with $`t_1=1`$. Label each directed edge $`v\to vu_i`$ by
$`t_v g_i t_{vu_i}^{-1}\in A`$. The walk value is the product of its
edge labels (inverted on reverse traversals) followed by $`t_{v_*}`$,
by cancellation. The labels commute and have exponent dividing $`p^e`$.
The same argument uses the product of the normal subgroups on a tuple
vertex. No splitting of the extension is required.

We will construct $`C_i`$ over the $`p`$-adic integers $`\mathbb Z_p`$,
satisfying (1) exactly and having total augmentation one. We require
naturality. For every arrow $`\alpha:D\to E`$ let $`\alpha_*`$ denote the
induced map of group algebras, sending $`u_i`$ to $`u_{\alpha(i)}`$.
Require

```math
v_*^E=\alpha_*(v_*^D),\qquad
 C_j^E=\sum_{\alpha(i)=j}\alpha_*(C_i^D).                       \tag{2}
```

Indeed, renaming letters by $`\alpha`$ acts on a walk by precisely these
rules. At each vertex lift counts modulo $`p^e`$ to integers. The error
in (1) has total augmentation zero, with each entry a multiple of
$`p^e`$. Route this error to a root along a spanning tree to restore
(1), changing counts only by multiples of $`p^e`$. This integral
chain is a walk with the given endpoints. Interpret negative counts
by reversals, add cancelling traversals in both directions along a
spanning tree for connectivity, and use an Euler trail. Thus (2) gives
words commuting with every arrow as operations on the indicated groups.
Their exponent sums are one modulo $`p^e`$, so the
[anchor iteration](nilpotent.md#normalizing-the-anchor) gives a
solution, using any common class bound for these finite $`p`$-groups.

## Moment forms and a polynomial

Let $`L`$ be the free abelian group on symbols $`[i]_D`$ for the labels of
all diagram vertices, modulo

```math
[j]_E=\sum_{\alpha(i)=j}[i]_D
```

for every arrow, and modulo torsion in the resulting quotient. This
is finite free. The given saturated tables induce symmetric multilinear
forms $`M_j:L^j\to\mathbb Z`$, $`1\le j\le p`$. On a list of generators
take the weight for the displayed labels on those vertices. Multilinear
extension descends by the arrow laws, and then kills torsion in every
slot. Write $`m=M_1`$. Within any vertex,

```math
\sum_{i\in D} m([i]_D)=1,\qquad
 M_j([i_1]_D,\ldots,[i_j]_D)=
 \begin{cases}
 m([i_1]_D)&\text{if all }i_a\text{ are equal},\\
 0&\text{otherwise}.
 \end{cases}                                                  \tag{3}
```

Here we used normalization, duplication and marginalization.

Choose a basis of $`L`$. In formal coordinates $`X`$ of an element of $`L`$
form the polynomial

```math
Q(X)=\frac{1}{p}\sum_{j=2}^p\binom pj
        \big(m(X)^j-M_j(X,\ldots,X)\big).
```

It has integral coefficients, all monomials of degree at least two.
For the last summand all mixed terms have coefficient divisible by
$`p`$ by symmetry. On any basis element $`x`$ one has
$`M_p(x,\ldots,x)\equiv m(x)^p\pmod p`$, since both are additive modulo
$`p`$ and agree on the generating symbols by (3).

At vertex $`D`$, specialize

```math
X=X_D=\sum_{i\in D}[i]_D(u_i-1)
 \quad\text{over }\mathbb Z_p[V_D].
```

All coordinates lie in the augmentation ideal $`J=\ker\varepsilon`$.
By (3),

```math
\sum_{j=1}^p\binom pj M_j(X,\ldots,X)
 =\sum_i m([i]_D)(u_i^p-1)=0 .
```

Hence

```math
1+pQ(X)=(1+m(X))^p .                                         \tag{4}
```

The coordinate vector $`X_D`$ maps to $`X_E`$ under every $`\alpha_*`$.

## Integral extraction of a linear factor

Use the formal series over the rationals

```math
H(X)=(1+m(X))(1+pQ(X))^{-1/p}
 =(1+m(X))\sum_{n\ge0}
    \frac{(-1)^n\prod_{h=0}^{n-1}(1+hp)}{n!} Q(X)^n .
```

We construct a series $`\Phi_X(Z)`$, linear in $`Z`$, with
$`\Phi_X(X)=H(X)-1`$. Keep $`m(Z)`$ for the term $`m(X)`$. For every
$`n\ge1`$ expand $`Q^n`$ by the multinomial theorem in its monomials
$`X^{\beta_j}`$ with multiplicities $`a_j`$, $`\sum_j a_j=n`$. In each
term replace one coordinate factor of one such monomial by the
corresponding coordinate of $`Z`$, using any fixed rule depending only
on the basis, polynomial and multiplicities. Keep the outer factor
$`1+m(X)`$ unchanged.

After specialization, $`H(X)`$ and $`\Phi_X(Z)`$ converge integrally for
arbitrary $`Z`$ over the group algebra. Indeed $`Y^p\in pJ`$ for $`Y\in J`$
by reduction modulo $`p`$ and $`u_i^p=1`$. Iteration and base-$`p`$ digits give

```math
Y^a\in p^{v_p(a!)}J\quad(a\ge1),
 \qquad v_p(a!)=\sum_{b\ge1}\lfloor a/p^b\rfloor .
```

For the power $`p^b`$ iteration gives divisibility by
$`p^{1+p+\cdots+p^{b-1}}`$ and the quotient still has augmentation zero.
The only denominators after multinomial expansion are $`\prod_j a_j!`$.
Each monomial with $`a_j>0`$ has degree at least two, so even after
the replacement it has a coordinate factor repeated $`a_j`$ times
(use another occurrence in the monomial if necessary). These powers
absorb the indicated denominators and their quotients remain in $`J`$.
There are at least $`n-1`$ additional factors in $`J`$ for $`\Phi`$, at
least $`n`$ for $`H`$. Finally $`J`$ is nilpotent modulo $`p`$, since there it
is generated by the $`u_i-1`$ whose $`p`$-th powers vanish. Thus the terms
tend to zero $`p`$-adically. In particular

```math
H(X)\equiv1+m(X)\pmod{J^2},\qquad
 \Phi_X(Z)\equiv m(Z)\pmod J.
```

Here $`J^2`$ is closed, as a submodule of a finite free
$`\mathbb Z_p`$-module.

## The endpoint

By (4), $`H(X)^p=1`$. The formal binomial identity used here specializes
legitimately by the convergence just proved. Products of terms with
total positive multiplicity $`n`$ belong to $`J^n`$, so regrouping the
Cauchy product by $`n`$ is valid. We claim

```math
H(X)=\prod_{i\in D}u_i^{m([i]_D)} .
```

Evaluate on any character with values in the $`p`$-th roots of unity,
and write $`\zeta`$ for a primitive such root. Under this evaluation
$`J`$ maps into $`(\zeta-1)`$. Thus the two sides agree modulo
$`(\zeta-1)^2`$ by the first congruence above and the linear term of the
product. They are $`p`$-th roots of unity, which are distinct modulo this
ideal. Indeed $`\mathbb Z_p[\zeta]/(\zeta-1)=\mathbb F_p`$ by the
cyclotomic polynomial (Eisenstein after translation), and
$`(\zeta^a-1)/(\zeta-1)`$ reduces to $`a`$ for $`1\le a<p`$. The characters
separate the group algebra over the characteristic-zero splitting
field, by character orthogonality. This proves the claim.

Take the displayed product as $`v_*`$ and $`C_i=\Phi_X([i]_D)`$. Then
(1) follows from $`\Phi_X(X)=H(X)-1`$, and (2) from the defining
relations of $`L`$, the naturality of $`X`$ and linearity in $`Z`$. The
second congruence gives total augmentation one by (3). These are the
required coefficients, completing the upper bound.

## Sharpness for the binary case

If $`p=2`$ and $`G`$ is nonabelian, the quotient by $`\gamma_3(G)`$ is a
nonabelian class-two group, since its lower central series strictly
descends until trivial. Its commutator subgroup has even order. Thus
[Gkantzounis, Theorem 3.11](../references.md#gk) gives a basic integer
obstruction in that quotient at arity bound $`r\ge4`$. Pull every coset
back along the quotient map. A solution would give a quotient solution.
The basic affine tables lift along any set-theoretic section, using
the same section on each coordinate of a constraint tuple, which
preserves all marginal laws. Level one therefore fails for $`G`$. Together
with the upper bound and the [fixed-template criterion](../references.md#bhz)
this proves $`\lambda_{\mathbb Z}(G,r)=2`$.

For nonabelian dihedral $`2`$-groups the equality holds already
for $`r\ge2`$. Each has a cyclic normal subgroup of index two and
contains the dihedral group of order eight. Use the [binary
obstruction in that subgroup](wreath-binary.md#the-group-of-order-eight)
and impose membership by a unary row. $`\square`$
