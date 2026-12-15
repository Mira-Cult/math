# Ordering the exchanges in two one-element contractions

Let $`N`$ be a finite oriented matroid on the disjoint union
$`A\sqcup B\sqcup\{a,b\}`$, with $`A+a,A+b,B+a,B+b`$ bases.
Write $`C`$ for the signed fundamental circuit of $`b`$ at $`A+a`$,
normalized by $`C(b)=+`$. Take $`D`$ to be the signed fundamental
cocircuit of $`a`$ at $`B+a`$, normalized by $`D(b)=+`$. This normalization
is possible since $`B+b`$ is a basis. Suppose
```math
 C(e)D(e)\ge0\qquad (e\in A+b),
```
identifying signs with $`0,1,-1`$.

**Theorem.** Any prescribed order of $`B`$ admits an order of $`A`$
such that replacing equal prefixes in $`A`$ gives a basis in both
$`N/a\backslash b`$ and $`N/b\backslash a`$ at every step. In particular,
if the underlying matroids of the two minors are dual to one another,
the order gives a full serial symmetric exchange in either minor.

A sufficient condition for the latter conclusion, including the sign
hypothesis, is that the oriented dual of $`N`$ be obtained by reversing
the signs on $`A+b`$. Indeed the two underlying minors are then dual.
The cocircuit $`D`$ has support in $`A+a+b`$, so up to the normalization
its signs are those of $`C`$ reversed on $`A+b`$.

**Proof.** We use the following elementary signed circuit rules.
A signed circuit is determined up to sign by its support. If two
signed circuits with different supports have opposite nonzero signs
at $`i`$, there is a signed circuit omitting $`i`$ and using at each
other element only zero or one of the two given signs. Also a signed
circuit and a signed cocircuit with intersecting supports have both
signs among the products of their entries.

At a current state put $`Z=(A-X)\cup Y`$, with $`Y`$ the prescribed
prefix used so far, and $`R=A-X`$. Maintain that $`T=Z+a`$ is a basis
and the signed fundamental circuit $`c`$ of $`b`$ at $`T`$, with $`c(b)=+`$,
satisfies
```math
 c(r)\in\{0,C(r)\}\qquad(r\in R).
```
Then $`Z+b`$ is a basis as well. In fact $`c(b)D(b)=+`$ and $`D`$ vanishes
on $`B`$, so only $`a`$ can give a negative product. Hence $`c(a)\ne0`$.

Take the next prescribed $`f\in B-Y`$. Let $`d`$ be its signed
fundamental circuit at $`T`$. Its support meets $`R`$, since $`Y+f+a`$
is independent. For each $`i\in R`$ with $`d(i)\ne0`$ the set
$`T-i+f`$ is a basis. Let $`c_i`$ be the signed fundamental circuit
of $`b`$ there with $`c_i(b)=+`$. Choose $`i`$ minimizing
```math
 |V_i|,\qquad V_i=\{r\in R:c_i(r)\notin\{0,c(r)\}\}.
```
If $`c(i)=0`$ then $`c_i=c`$. Otherwise eliminate $`i`$ between $`c`$ and
the appropriate signing of $`d`$. The resulting circuit must be
$`c_i`$ since it lies in $`(T-i+f)+b`$ and its sign at $`b`$ can only
be positive. In particular every $`s\in V_i`$ has $`d(s)\ne0`$.

If $`c`$ vanishes at any candidate $`s`$ then $`V_s`$ is empty. Thus
if $`V_i`$ is nonempty, any $`s\in V_i`$ has $`c_i(s)=-c(s)\ne0`$.
Eliminate $`s`$ between $`c`$ and $`c_i`$. The resulting circuit must
be $`c_s`$ by the same unique-circuit argument, and
$`V_s\subseteq V_i-\{s\}`$, contradicting minimality.
Thus $`V_i`$ is empty. Moving $`i,f`$ preserves the invariant, which
proves the theorem.

## Relation to real matrices

For an invertible real $`H`$ with $`HH^T=I+uu^T`$ put $`v=H^{-1}u`$.
Take $`N`$ represented by the columns
```math
 A_i=(e_i,0),\quad B_j=(H_j,v_j),\quad
 a=(0,1),\quad b=(u,1).
```
Here $`H_j`$ is column $`j`$. The two minors are represented by
$`[I\mid H]`$ and $`[I\mid H-uv^T]=[I\mid H^{-T}]`$, so are dual
as unoriented matroids. The dependence
$`b-a-\sum_i u_i A_i=0`$ gives $`C`$. The linear functional
$`(z,t)\mapsto t-u^Tz/(1+u^Tu)`$ vanishes on $`B`$ because
$`v^T=u^T H/(1+u^Tu)`$. It is positive on $`b`$ and has the signs
of $`-u`$ on $`A`$, so gives the desired $`D`$. Thus the theorem yields
every prescribed column order. Transposition gives every prescribed
row order, since it transposes both nonsingularity tests.

The unoriented hypotheses alone would not suffice. Reduce the
[three-by-three example](rank-one.md#two-exceptional-singular-values)
modulo two. Both matrices remain invertible, with the same
obstruction to prescribing columns one and two as first and last.
Now $`H-H^{-T}=uv^T`$ with $`u=(0,1,1)^T`$, $`v=(1,1,0)^T`$.
Using the same displayed columns for $`N`$ over the two-element
field realizes the two required contractions, and all four
specified sets are bases. Thus the desired conclusion can fail
for an arbitrary matroid with these underlying basis and duality
properties.
