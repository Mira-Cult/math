# Central lifting directly to Sylow subgroups

This is the central step in the [quantitative Taylor argument](taylor-bound.md).
We adapt the transporter method of [PW26, §§3–5](../references.md#pw26).
The retraction in that argument makes the translations into permutations.
A group word then sends the local data to a Sylow subgroup, one prime
at a time. We arrange for a prescribed pin to survive every step.

## A word for central cosets

Let $`G_x`$ be finite groups, $`A_x\le Z(G_x)`$ and write
$`G_C=\prod_{x\in C}G_x`$, $`A_C=\prod_{x\in C}A_x`$. Suppose the rows on
scopes $`C`$ are

```math
z_C L_C,\qquad z_C\in A_C,\quad L_C\le G_C .
```

Different rows may use the same scope. Assume

```math
H=\{h\in\prod_x G_x:\ h_C\in A_C L_C\text{ for every row}\}
```

projects onto every $`G_x`$. This is a subgroup containing $`\prod_x A_x`$.

**Word lemma.** For each prime $`p`$ dividing $`|H|`$, choose a Sylow
$`p`$-subgroup $`P`$ of $`H`$ and write $`P_x=\operatorname{pr}_x P`$. Let $`m_p`$
equal $`1`$ modulo the $`p`$-part of the exponent of $`H`$ and $`0`$ modulo the
complementary part. There are maps $`G_x\to P_x`$ fixing the identity
and carrying each row into

```math
(z_C^{m_p}L_C)\cap\prod_{x\in C}P_x .
```

To solve the original, it suffices to solve these instances for the
primes dividing at least one $`|A_x|`$.

**Proof.** In the group $`H^H`$ of functions with pointwise multiplication,
form $`D=\langle t,\Delta P\rangle`$, where $`t(h)=h`$ and $`\Delta P`$ denotes
the constant functions with values in $`P`$. Take a Sylow $`p`$-subgroup $`Q`$
of $`D`$ containing $`\Delta P`$. At each $`h\in H`$, evaluation sends $`Q`$
onto $`P`$, since the image is a $`p`$-group containing $`P`$. In the
abelianization $`D/D'`$ the image of $`Q`$ is the entire $`p`$-part, by the
index formula. Hence it contains the image of $`t^{m_p}`$. Choose $`q\in Q`$
with that image and write

```math
q=t^{m_p}c,\qquad c\in D'.
```

Express $`c`$ as a product of commutators of words in $`t`$ and constants
from $`P`$. Use this very expression at coordinate $`x`$, substituting the
input for $`t`$ and the $`x`$-components for the constants. It maps $`G_x`$
into $`P_x`$, since every input is the $`x`$-component of some $`h\in H`$.

On a row, all constants lie in $`A_C L_C`$. A row input lies there too.
Every commutator in that group lies in $`L_C`$ by centrality of $`A_C`$.
The power of the input belongs to $`z_C^{m_p} L_C`$. This proves the map
property even for a tuple with no simultaneous extension to $`H`$.
To fix the identity, replace $`q(t)`$ by $`q(t)q(1)^{-1}`$. Indeed
$`q(1)\in P`$, and its row restrictions lie in $`L_C`$ by the same
commutator calculation on the constants alone.

Multiply the solutions for the specified primes in a fixed order.
Each $`z_C`$ has order dividing the exponent of $`H`$, with all its prime
divisors in this list. The sum of the corresponding $`m_p`$ is therefore
$`1`$ modulo the order of $`z_C`$. Centrality gives a solution in every row.
If the list is empty, take the identity. $`\square`$

## Central translations

A Mal'tsev operation satisfies $`m(u,v,v)=u`$ and $`m(v,v,u)=u`$.
For a congruence $`\eta`$, centrality means the term condition
$`C(1,\eta;0)`$. For each term $`f(r,c)`$ and two column tuples $`c,c'`$
related entrywise by $`\eta`$, equality $`f(r,c)=f(r,c')`$ at one row $`r`$
implies the same at every other row. Fixed parameters are allowed by
repeating them. We use this in the one-operation reduct with basic
operation $`m`$.

For $`a\mathrel\eta b`$ put $`\tau_{ab}u=m(u,a,b)`$. If a term matrix on
rows $`r,r'`$ and these two column tuples has entries
$`\left(\begin{smallmatrix}A&B\\C&D\end{smallmatrix}\right)`$, then
$`D=m(C,A,B)`$. Indeed the top row of
$`m(f(-,\cdot),f(r,\cdot),B)`$ is constant $`B`$, so the bottom entries agree.
In particular changing $`\eta`$-related parameters in a unary polynomial
changes its output by one fixed $`\tau_{AB}`$, since $`A\mathrel\eta B`$.

Two consequences are

```math
m(\tau_{ab}u,v,z)=\tau_{ab}m(u,v,z),\qquad
 m(\tau_{ab}u,b,z)=m(u,a,z).
```

For the first, use the matrix for $`m(m(u,a,\lambda),v,z)`$ with
$`\lambda=a,b`$ and first row $`(u,v,z)=(a,a,a)`$. For the second, use
$`m(m(u,a,\lambda),\lambda,z)`$ and note equality for $`u=a`$.
Setting $`z=a`$ in the second gives $`\tau_{ba}\tau_{ab}=1`$. Thus these
translations are permutations and commute with every map $`m(-,v,z)`$,
including one another.

## The lifting lemma

Consider a finite instance with nonempty domains $`E_x`$ of size at most $`n`$.
Let $`T`$ be a subset of one block of variables and $`\alpha`$ a prescribed
tuple on $`T`$. Suppose the following hold.

* Each $`E_x`$ has a Mal'tsev operation $`m_x`$ with central congruence
  $`\eta_x`$. The operations preserve every row coordinatewise.
* Every map $`m_x(-,a,b)`$ is a permutation.
* In the quotient instance with rows $`\pi_C R_C`$, where
  $`\pi_x:E_x\to E_x/\eta_x`$, every unary label belongs to some solution.
  Some quotient solution has a lift $`v`$ with $`v_T=\alpha`$. Lifts
  here are arbitrary representatives, without a requirement of
  simultaneous membership in the original rows.
* Each scope meets at most $`r\ge1`$ blocks. For each prime $`p`$ dividing
  the order of a central translation on some $`E_x`$, there are compatible
  $`\mathbb F_p`$-tables of mass one on locally legal tuples at width
  $`r+L_p(n)-1`$, where $`L_p(n)`$ is the largest power of $`p`$ at most $`n/p`$.
  Their marginal on the whole specified block is a point mass at some
  extension of $`\alpha`$.

Then the instance has a solution taking $`\alpha`$ on $`T`$.

**Proof.** Fix the lift $`v`$ in the hypothesis. For any
lift $`b`$ of any quotient solution consider

```math
T_b=(m_x(-,v_x,b_x))_x.
```

At each row $`C`$ independently choose lifts of the two quotient tuples
inside $`R_C`$. With these legal parameters the row map preserves $`R_C`$.
By the matrix identity, the actual map on the row differs from this legal
one by a tuple of central translations, commuting with the legal map.
All components of both maps are permutations by hypothesis. All maps

```math
F_{x,s}=m_x(-,v_x,s),\qquad s\in E_x,
```

occur this way by the unary hypothesis.

Let $`A_x`$ be the group generated by the central translations and $`G_x`$
the group generated by $`A_x`$ and all $`F_{x,s}`$ in $`\operatorname{Sym}(E_x)`$.
Then $`A_x\le Z(G_x)`$. Let $`L_C\le G_C`$ be the setwise stabilizer of $`R_C`$.
For each $`C`$ choose $`w_C\in R_C`$ lifting $`\pi_C v_C`$ and set
$`z_C=\tau_{v_C,w_C}`$ coordinatewise. For $`s\in R_C`$ and $`u\in R_C`$,
the cancellation identity gives

```math
F_{C,s}(z_C^{-1}u)=m_C(u,w_C,s)\in R_C .
```

As $`F_{C,s}z_C^{-1}`$ is bijective and $`R_C`$ finite, this means
$`F_{C,s}\in z_C L_C`$. Conversely any solution $`g`$ of the coset rows
$`z_C L_C`$ yields a solution $`(g_x(v_x))_x`$, since $`z_Cv_C=w_C`$ and
$`z_C`$ is central.

The group $`H`$ in the word lemma projects onto each $`G_x`$. Indeed every
$`T_b`$ belongs to $`H`$, because its legal-parameter map at each row is now
a permutation preserving $`R_C`$ and the discrepancy is in $`A_C`$. These
tuples project onto all the generators $`F_{x,s}`$, and $`\prod_x A_x\le H`$.

The primes dividing some $`|A_x|`$ are exactly those dividing the order
of at least one central translation, since these generators commute.
They are at most $`n`$. For each such prime push the given tables forward
by $`s\mapsto F_{x,s}`$ and then the maps in the word lemma.
The new tables are compatible of mass one on locally legal tuples for
the indicated intersections. They show each intersection is nonempty,
hence a coset in $`\prod_{x\in C}P_x`$. Each $`P_x`$ is a $`p`$-subgroup of
$`\operatorname{Sym}(E_x)`$. On the prescribed block the tables give a
point mass at a tuple equal to the identity on $`T`$, since
$`F_{x,v_x}=1`$ and the word maps fix the identity.
The [prescribed-block proposition](block-magnus.md#application-to-sections-of-symmetric-groups)
therefore gives a solution honoring that point mass. The word lemma
combines the solutions, still with identity coordinates on $`T`$.
Evaluation at $`v`$ gives the desired solution through $`\alpha`$.
$`\square`$
