# Realizing the sign model with elementary binary linear constraints

For $`H_0`$ this gives a construction of actual nonnegative
kernels realizing the sign model of [Peng–Wu, v1.0.0, §4, equation
(11)](https://doi.org/10.5281/zenodo.25018435). It also works on a
larger class of incidence graphs. The construction uses characteristic
two. There is no assumption about rank-layer limits.

## The parity identity

Let $`H=(P,F;E)`$ be a fixed finite simple bipartite graph with
point vertices $`P`$ and face vertices $`F`$. Assume that

* every vertex has degree at most three, and
* any two distinct points occur together in at most two faces.

This includes the five cyclic triples of $`H_0`$.
Let $`\mathcal C`$ be the set of four-cycles, regarded as four-element
sets of incidences.

**Theorem.** For every $`q=2^m`$ with $`m\ge1`$ there are two kernels $`K_+,K_-`$ on
uniform sets of size $`2q^3`$ on each side, with values $`0,2q`$ and
both degree functions equal to one. For every active subset $`B\subseteq E`$
and signs $`\xi_e\in\{-1,1\}`$ on $`B`$,

```math
\mathbb E\prod_{(i,j)\in B}K_{\xi_{ij}}(X_i,Y_j)
 =
 \prod_{\substack{C\in\mathcal C\\ C\subseteq B}}
 \left(1+\prod_{e\in C}\xi_e\right)+O_H(q^{-1}).
\qquad\text{(1)}
```

All vertex variables are independent. The error is uniform in the
active subset and prescribed signs.

Write $`\chi(s)=(-1)^{\mathrm{Tr}(s)}`$ for the additive character
from the absolute trace on $`\mathbb F_q`$. A point variable is
$`X=(u,v,r,\epsilon)`$, and a face variable is
$`Y=(w_0,w_1,w_2,\omega)`$, with three field elements and a fair sign
on each side. Put $`x=(u,v)`$, $`w=(w_0,w_1,w_2)`$, and

```math
\begin{aligned}
 \ell_x(w)&=w_0+v w_1+u w_2+(v w_2)^{q/2},\\
 K_\xi(X,Y)&=q\,1_{\{r=\ell_x(w)\}}
       \big(1+\xi\epsilon\omega\chi(u w_1)\big).
 \end{aligned}
\qquad\text{(2)}
```

The degree assertions follow by integrating over $`\epsilon,r`$ or
$`\omega,w_0`$. Define

```math
U_x(t)=(t,vt,ut+vt^2),\qquad g_x=(0,u,0).
```

The map $`U_x`$ is additive. Since trace is invariant under squaring,
orthogonality gives

```math
q\,1_{\{r=\ell_x(w)\}}=
 \sum_{t\in\mathbb F_q}\chi(tr+U_x(t)\cdot w).
```

Expand (2) at each active incidence using this identity and an
indicator $`s_{ij}\in\{0,1\}`$ of the chosen sign term. Set
$`s_{ij}=t_{ij}=0`$ off $`B`$. Integrating all vertex variables
except the $`x_i`$ leaves a signed count, with coefficient
$`\prod_{(i,j)\in B}\xi_{ij}^{s_{ij}}`$, of the following solutions.
The $`s`$-labels have even sum at each vertex and

```math
\sum_j t_{ij}=0\quad(i\in P),\qquad
 \sum_{i\in N(j)}\big(U_{x_i}(t_{ij})+s_{ij}g_{x_i}\big)=0
 \quad(j\in F).
\qquad\text{(3)}
```

## The generic count

Suppose first that all $`v_i`$ are distinct. Write

```math
h_{ia}=\frac{u_i+u_a}{v_i+v_a}\qquad(i\ne a).
```

Call the point choices good if, in addition, for each $`i`$
the sum of the $`h_{ia}`$ over any nonempty subset of
$`P\setminus\{i\}`$ is nonzero. The probability of failure is
$`O_H(1/q)`$. Indeed coincidences among the $`v_i`$ cost this much,
and conditional on their distinctness each forbidden sum is a
nonconstant linear form in the independent uniform $`u_a`$.

At a face, each pair of active points $`i,a`$ gives a local solution
by taking $`s=1`$ at both endpoints and $`t=h_{ia}`$ at both.
Indeed the two vectors $`g_{x_i}+U_{x_i}(h_{ia})`$ and
$`g_{x_a}+U_{x_a}(h_{ia})`$ coincide. We may add any subset of
these pair solutions since the equations are additive. On good choices
all these sums are distinct by the defining property of the $`h_{ia}`$.

They exhaust the local solutions with even $`s`$-sum. To see this,
for each fixed $`s`$ the number of solutions is at most that for
$`s=0`$, by additivity. With at most two active points the first two
components $`\sum t_i=\sum v_i t_i=0`$ force $`t=0`$.
For three points with distinct $`v_i`$, these components force
$`t_i=\lambda(v_a+v_b)`$, with $`a,b`$ the other two points.
The third component is quadratic in $`\lambda`$, with nonzero
quadratic coefficient

```math
v_i(v_a+v_b)^2+v_a(v_i+v_b)^2+v_b(v_i+v_a)^2
 =(v_i+v_a)(v_a+v_b)(v_b+v_i).
```

Thus at most two solutions occur for each of the four even
$`s`$-patterns, matching the eight pair subsets.

The point equations in (3) now say precisely that each point pair
is chosen an even number of times across faces. These choices
automatically give even $`s`$-sums at the points. Since each pair
occurs at most twice, we independently choose whether to use both
occurrences of each pair whose four incidences are active. The signed
sum factors into exactly the product on the right of (1), including
when two chosen four-cycles share an incidence, since $`\xi_e^2=1`$.

## Bounding exceptional choices

For any fixed $`s`$, the number of $`t`$-solutions in (3) is bounded
by the number for $`s=0`$ with every incidence active. Indeed any
nonempty solution set is a translate of a homogeneous solution set,
and allowing inactive incidences to vary enlarges the latter. We
bound this full homogeneous count.

Partition the points into groups $`A`$ of equal $`v_i`$. At a face
where all the $`v_i`$ are distinct there are at most two choices
before imposing point equations, by the quadratic calculation.
At every other face, the first two components force the sum of
$`t_i`$ within each group to vanish separately, since at most two
groups occur. A group contributing just one point then contributes
zero. In the only possible group with at least two points the
quadratic terms cancel, leaving $`\sum u_i t_i=0`$.
Thus, after fixing at most $`2^{|F|}`$ choices, the remaining face
variables are in independent field-linear spaces, one family for
each group.

Fix a group $`A`$ of size $`k\ge2`$. For each face $`j`$ let $`V_j`$
be the space of vectors on $`A`$ supported in $`A\cap N(j)`$
and satisfying

```math
\sum_{i\in A}t_i=\sum_{i\in A}u_i t_i=0 .
```

These spaces are zero on faces meeting $`A`$ at most once.
Write $`D=\sum_j\dim V_j`$, $`r_A=\dim\sum_j V_j`$.
The point equations prescribe the sum of vectors from the $`V_j`$,
so the number of choices is at most $`q^{D-r_A}`$.
A singleton group contributes no free variables.

Partition $`A`$ into $`b`$ blocks by connecting two points when
their $`u_i`$ agree and they share a face, and taking connected
components. We claim

```math
D-r_A\le (k-1)+(k-b)-1 .
\qquad\text{(4)}
```

Let $`h_j`$ count the blocks meeting face $`j`$. Distinct blocks
there have distinct $`u_i`$. Put $`s_A=\sum_{i\in A}(3-\deg i)`$.
Counting the ranks of the two defining equations for $`V_j`$ gives

```math
L:=3k-D=s_A+\sum_j\min(h_j,2).
```

The sum of the $`V_j`$ contains all within-block differences of
coordinate vectors, by connectedness. These span the kernel of
the map summing coordinates in each block. Thus $`r_A=k-b+r'`$
where $`r'`$ is the dimension of the image under this map.
Each face with $`h_j=3`$ contributes an image vector supported
on exactly its three blocks, since three distinct field elements
have a nonzero affine dependence with all coefficients nonzero.
It remains to prove $`L+r'\ge2b+2`$, equivalent to (4).

For a block count its incident faces plus the degree deficits
$`3-\deg i`$ of its points. A singleton contributes three.
A nonsingleton contributes at least four, since even two of its
points have at most two common faces. Let $`H_*`$ be the sum of
these counts over the blocks and let $`T_*`$ count faces with
$`h_j=3`$. Then $`L=H_*-T_*\ge 2H_*/3`$.

* If at least two blocks are nonsingletons, $`H_*\ge3b+2`$,
  so $`L\ge2b+2`$ by integrality.
* If exactly one is a nonsingleton, $`H_*\ge3b+1`$ and
  $`L\ge2b+1`$. When $`T_*>0`$ use $`r'\ge1`$.
  Otherwise $`L=H_*\ge2b+2`$.
* If all are singletons, $`b=k\ge2`$, $`H_*=3b`$ and
  $`T_*\le b`$. Only $`T_*=b-1`$ or $`b`$ need attention.
  For $`b-1`$ use $`r'\ge1`$. For $`b`$ the triples include
  two different supports, since each point then occurs three
  times and two points cannot be together three times.
  Hence $`r'\ge2`$.

For any fixed partition into groups and blocks, the equalities of
the $`v_i`$ within each group and of the $`u_i`$ within each block
cost at most $`\prod_A q^{-(k-1)-(k-b)}`$ in probability.
Thus if any group is nonsingleton, (4) makes the expected homogeneous
count on that partition $`O_H(q^{-1})`$. There are boundedly many
partitions. If all groups are singletons, the count is bounded by
$`2^{|F|}`$ even on the exceptional choices of the $`u_i`$.
Summing also over the boundedly many $`s`$-patterns proves that
the total exceptional contribution is $`O_H(q^{-1})`$.
This proves (1).

## Consequence for sign obstructions

Let the vertices carry independent types with one finite law per side,
and sample independent incidence marks $`z_{ij}\in\{-1,0,1\}^J`$
given the types, from one common law depending on the type pair.
For any nonnegative type kernel $`w(a,b)`$, give each vertex
independent copies of its field-and-sign label in (2), one per
coordinate of the finite set $`J`$, and form the kernel

```math
W_q((a,X),(b,Y))
 =w(a,b)\,\mathbb E_{z\mid a,b}
     \prod_{k:z_k\ne0}K_{z_k}(X_k,Y_k).
```

Its degrees equal the corresponding type degrees of $`w`$.
Expanding independently at each incidence and applying (1)
coordinatewise gives

```math
\lim_{q\to\infty}t_{P,F}(H,W_q)
 =
 \mathbb E\left[
 \prod_{(i,j)\in E}w(a_i,b_j)
 \prod_{C\in\mathcal C}\prod_{k\in J}
 \left(1+\prod_{e\in C}z_{e,k}\right)
 \right].
```

Here $`t_{P,F}`$ denotes the rectangular homomorphism density.
For $`w=1`$ this is exactly the Peng–Wu sign model after averaging
the fair pair signs. A pair used only once averages away, while two occurrences
leave the displayed square factor.

For $`H_0`$, a strict value below $`(\mathbb Ew)^{15}`$ on
the right would therefore yield a genuine finite counterexample.
Indeed take a large enough $`q`$ and symmetrize the rectangular kernel
$`W_q`$ on the product of its two spaces as
$`V((x,y),(x',y'))=W_q(x,y')W_q(x',y)`$.
Its mean is $`(\mathbb E w)^2`$ and its density is
$`t_{P,F}(H,W_q)^2`$, since the cyclic graph is isomorphic to its
part-swap. Scaling to $`[0,1]`$ preserves strictness.
No such choice of marks and weights is asserted here.
