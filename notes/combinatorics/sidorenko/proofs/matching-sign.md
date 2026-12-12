# Signed partial matchings and lifted squares

For $`H_0`$ use rows and columns indexed modulo five, adjacent
when their indices differ by $`0,\pm1`$. This note uses the
[affine realization](affine-sign-realization.md) to allow a different
matching of coordinates at every incidence. The coordinate actions
need not commute. We give a finite operator test and show that a
uniformly random permutation with arbitrary signs and deletions
satisfies the bound, with no limit on the number of coordinates.
This concerns a class of limiting models. The unrestricted density
Sidorenko inequality for $`H_0`$ remains open.

## Model and realization

Give the vertices independent types, with finite positive probability
laws $`\mu,\nu`$ on rows and columns. Fix $`d`$ labels on each side.
At each incidence of types $`a,b`$ draw a signed partial matching
$`P`$ from a law depending only on $`a,b`$, independently given
all the types. This is a $`d\times d`$ matrix with entries in
$`\{0,1,-1\}`$ and at most one nonzero entry per row and per column.

Replace each vertex by its $`d`$ labeled copies, using the matched
edges with their signs above each incidence. Given a four-cycle
$`C`$ of the original graph, let $`\mathcal L(C)`$ denote all
four-cycles of this new graph projecting to $`C`$. Define

```math
\Phi_C=\prod_{L\in\mathcal L(C)}
          \left(1+\prod_{e\in L}\operatorname{sign}(e)\right).
```

With any nonnegative type kernel $`w`$ of mean one, put

```math
Z=\mathbb E\left[\prod_{ij\in E(H)}w(a_i,b_j)
                          \prod_{C\subseteq H:\ C\simeq C_4}\Phi_C\right].
 \tag{1}
```

The diagonal matching case is the multi-coordinate sign model with
weights. A strict $`Z<1`$ would disprove Sidorenko's inequality for
the graph $`H_0`$.

Indeed the graph on copies has maximum degree at most three.
Two point copies above the same point have no common face.
For copies above distinct points, each original common face gives
at most one common face copy. Hence point codegree is at most two,
and every four-cycle on copies projects to a four-cycle.
Give each vertex independent field-and-sign labels from equation (2)
of the affine realization, one per copy. The rectangular kernel

```math
W_q((a,X),(b,Y))=w(a,b)\,
     \mathbb E_{P\mid a,b}\prod_{u,v:\ P(u,v)\ne0}
                         K_{P(u,v)}(X_u,Y_v)
```

has the same degrees as $`w`$, since the factors in one matching
use disjoint labels. Expand independently at all incidences.
For each fixed choice of matchings, the affine theorem on the
graph of copies gives the factors $`\Phi_C`$ in the limit.
There are finitely many choices for fixed $`d`$, so $`t(H,W_q)\to Z`$.
A strict violation transfers by the product-space symmetrization at
the end of the affine realization.

## Exact transfer

Write $`I_k`$ for all **ordered** $`k`$-tuples of distinct labels,
including the empty tuple for $`k=0`$. Set

```math
P_k(u,v)=\prod_{\ell=1}^k P(u_\ell,v_\ell),\qquad
 M_k(a,u;b,v)=w(a,b)\,\mathbb E(P_k(u,v)\mid a,b).
```

View $`M_k`$ as a matrix operator from column types and tuples to
row types and tuples, using $`\nu,\mu`$ on types and counting measure
on tuples. In particular $`M_0=w`$. Define its symmetric operator
on the product of the two spaces by

```math
F_k((a,u;b,v),(a',u';b',v'))=
 M_k(a,u;b',v')M_k(a',u';b,v).
```

On the rung states $`s=(a,b,P)`$ use the probability law $`\pi`$
given by $`w\,d\mu\,d\nu`$ and the specified conditional matching.
Define

```math
(\Lambda_k f)(a,u;b,v)=
      w(a,b)\mathbb E(P_k(u,v)f(a,b,P)\mid a,b).
```

Functions on $`\pi`$-null states can be set to zero. Then

```math
T=\sum_{k=0}^d\frac1{k!}\Lambda_k^* F_k\Lambda_k,\qquad
 Z=\operatorname{tr}T^5,\qquad
 \langle1,T1\rangle_\pi=\sum_{k=0}^d\frac{\tau_k}{k!},
 \quad \tau_k=\|M_k\|_{S_4}^4.
 \tag{2}
```

To verify the trace, fix the two diagonal matchings of an original
square. Distinct lifted four-cycles over it are disjoint, since one
copy fixes all subsequent copies along the four edges. In the expansion
of $`\Phi_C`$, selecting $`k`$ lifted cycles and ordering them assigns
a tuple to each of the four vertices. For tuples $`u,v,u',v'`$ at
the two rungs, the diagonal sign products are $`P_k(u,v)`$ and
$`P'_k(u',v')`$. The two off-diagonal matchings contribute, after
averaging with their type weights,
$`M_k(a,u;b',v')M_k(a',u';b,v)`$.
Summing over tuples and dividing by $`k!`$ counts every selection
once. Using unordered tuples in the definition of the actions could
count a longer lifted cycle which permutes the labels after four
steps. Each off-diagonal edge belongs to just one original square,
so these conditional averages multiply around the five rungs,
giving the trace. Finally $`\Lambda_k1=M_k`$, viewed as an array,
and $`\langle M_k,F_k M_k\rangle=\tau_k`$.

## A sufficient condition with arbitrarily many labels

Assume now $`w=1`$. For $`k\ge1`$ let

```math
c_k=\max_{a,b}
 \left\|\mathbb E\!\left[
   \operatorname{vec}(P_k)\operatorname{vec}(P_k)^{\mathsf T}
                             \mid a,b\right]\right\|_{\rm op}.
```

Here $`\operatorname{vec}`$ lists the entries in any fixed order
and the second moment is uncentered. Write

```math
\mathcal K=\{k\ge1:\operatorname{rank}(M_k)\ge2\},\qquad
 D=\sum_{k\in\mathcal K} c_k^2/k!,\quad
 \tau_*=\sum_{k\in\mathcal K}\tau_k/k!,\quad
 \tau=\sum_{k\ge1}\tau_k/k!.
```

All indices stop at $`d`$.

**Proposition.** One has

```math
Z\ge(1+\tau)^5-\frac{(D\tau_*)^{5/2}}{3\sqrt3}.
 \tag{3}
```

In particular $`Z\ge1`$ whenever $`D\tau_*\le(90\sqrt3)^{2/5}\tau`$.
This holds in each of the following classes, with arbitrary finite
type laws and $`d`$.

* At each type pair start with a permutation whose point probabilities
  are at most $`2/d!`$, and then delete entries and choose signs in
  any manner, including additional conditional randomness.
* Each partial matching has at most two nonzero entries.
* Each $`M_k`$ with $`k\ge2`$ vanishes.

To prove this, write $`A_-`$ for the positive negative part of a
selfadjoint $`A`$. The singular-basis calculation in the
[multi-coordinate bound](multicoordinate-sign-model.md),
equation (3), applies to arbitrary rectangular $`M_k`$ with the
stated measures. It gives

```math
\operatorname{tr}(F_k)_-^5
 =\sum_{i<j}(s_i(M_k)s_j(M_k))^5
 \le\frac{\tau_k^{5/2}}{3\sqrt3}.
```

In particular a channel of rank at most one is positive semidefinite
after lifting. The $`k=0`$ term is the constant projection.
Also $`\|\Lambda_k\|_{\rm op}^2\le c_k`$ by the conditional second
moment at each type pair. Min–max, the Schatten triangle inequality
and the ideal property give

```math
\begin{aligned}
 \|T_-\|_{S_5}
 &\le\sum_{k\in\mathcal K}\frac{c_k}{k!}
              \|(F_k)_-\|_{S_5}\\
 &\le(3\sqrt3)^{-1/5}\sum_{k\in\mathcal K}\frac{c_k\sqrt{\tau_k}}{k!}
 \le (3\sqrt3)^{-1/5}\sqrt{D\tau_*}.
 \end{aligned}
```

By (2) the largest eigenvalue of $`T`$ is at least $`1+\tau`$.
This proves (3). The sufficient condition follows from
$`(1+\tau)^5-1\ge30\tau^{5/2}`$.

For the first class, every $`P_k`$ is itself a signed partial
matching. At most $`(d)_k=d!/(d-k)!`$ entries are nonzero, and a
specified entry is nonzero with probability at most $`2/(d)_k`$.
Therefore the absolute row sums of its conditional second moment
matrix are at most two. This gives $`c_k\le2`$ and
$`D\le4(\exp(1)-1)<7<(90\sqrt3)^{2/5}`$.
For the second class, $`P_1,P_2`$ have at most two nonzero entries
each and the other positive orders vanish, giving
$`D\le4+4/2=6`$.
For the third, the conditional second moment for $`P_1`$ is diagonal.
Two different entries in a common row or column cannot be nonzero
together, and the other cross moments are entries of $`M_2`$ when
$`d\ge2`$. Hence $`c_1\le1`$ and $`D\le1`$.
