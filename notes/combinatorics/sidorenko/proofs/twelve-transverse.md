# The parity limit for the twelve-vertex graph

This proves the analytic hypothesis of the
[activation argument](twelve-activation.md#graph-normalization-and-premise)
for [the minimum-order question](../README.md#exact-minimum).
Use the cyclic faces

```math
021,\quad 0542,\quad 015,\quad 123,\quad 1345,\quad 243
```

in order, with indices $`0,\ldots,5`$. Write $`Y=Y_1`$ and $`Z=Y_4`$
for the centers of the two quadrilaterals. The other faces are
triangles. A pair of distinct points occurring together in a face
is called a cofacial pair. Each of the ten boundary edges lies in
two faces. The four diagonals $`04,25,14,35`$ occur in one face each.
The pair $`03`$ occurs in none.

Let $`D=2r`$ be any sufficiently large even integer, fixed throughout,
and let $`q`$ tend to infinity through odd primes. Write $`\mathcal S`$
for the symmetric $`D`$ by $`D`$ matrices over $`\mathbb F_q`$ with uniform
measure. Put $`\chi(0)=0`$ for the quadratic character, and write

```math
c_0=\chi((-1)^r),\qquad d(M)=\chi(\det M),\qquad
 \eta_{ik}=d(X_i-X_k).
```

The pair signs are independent of the order of the pair since $`D`$
is even. Each $`K_\xi`$ is the normalized indicator of rank $`r`$ with
quotient determinant sign $`\xi`$ as in the activation argument.
We have $`K_\xi(-M)=K_{c_0\xi}(M)`$.

**Theorem (RL12).** For independent uniform $`X_i,Y_j\in\mathcal S`$,
any set $`B`$ of active incidences and any assignment of signs
$`\xi_\kappa\in\{-1,1\}`$ on $`B`$,

```math
\mathbb E\prod_{(i,j)\in B} K_{\xi_{ij}}(X_i-Y_j)
 =
 \prod_{e:\,U_e\subseteq B}\left(1+\prod_{\kappa\in U_e}\xi_\kappa\right)
 +O_D(q^{-1/400}).                                                \tag{1}
```

Here $`e`$ ranges over boundary edges and $`U_e`$ is the square of
four incidences of the two endpoints with the two adjacent faces.
Together with the activation argument, (1) implies that the
lexicographic minimum pair is at most $`(12,20)`$.

The [entropy theorem](twelve-entropy.md) controls singular
configurations for arbitrary active sets. We first use the marginal
conclusion of that theorem to remove centers of active degree at
most three. We keep the fully active quadrilaterals in the measure.
After conditioning on their centers, the remaining sign calculation
will use only a two-factor character estimate.

## Replacing the small stars

Let $`A_j=\{i:(i,j)\in B\}`$, and call a face full in this proof
if $`|A_j|=4`$. For cofacial $`i,k\in A_j`$ put
$`\epsilon_{ik,j}=c_0\xi_{ij}\xi_{kj}`$. For a face which is not full
set

```math
F_j=\mathbb E_{Y_j}\prod_{i\in A_j}K_{\xi_{ij}}(X_i-Y_j),
 \qquad
 G_j=\prod_{\{i,k\}\subseteq A_j}(1+\epsilon_{ik,j}\eta_{ik}).
```

Here the second product ranges over two-element subsets.
Let $`\nu`$ denote the measure obtained from independent uniforms by
weighting by all active incidence factors of **full** faces only.
Write $`\int f\,d\nu`$ without dividing by its mass. We claim that
the left side of (1) equals

```math
\int\prod_{j:\, |A_j|<4}G_j\,d\nu+O_D(q^{-1/400}).
                                                                  \tag{2}
```

Restrict first to the event that all cofacial differences are
nonsingular. This costs $`O_D(q^{-1/400})`$ for the original integral
and for (2), by the entropy theorem for the respective sets of active
incidences and the bound $`0\le G_j\le 8`$. On that event integrate
out all centers other than the full ones to obtain the product of
the $`F_j`$. Replace these factors one at a time. For the replacement
at face $`j`$, factors already replaced are bounded, and we restore
the remaining $`F_\ell`$ for $`\ell\ne j`$ as integrals over their
centers. Thus we need only bound the integral of $`|F_j-G_j|`$
on the event, for a measure of the same form as in the entropy
theorem with another subset of active incidences. Choose three
points of face $`j`$ including all of $`A_j`$. Enlarge the event
to transversality of just these three points. On this locus,
the three-point marginal is bounded in density by $`O_D(1)`$
relative to three independent uniform matrices. For that law
the integral is $`O_D(q^{-1/2})`$ by
[OAI26, Lemma 4.5, (4.10)–(4.12)](../REFERENCES.md). That local
lemma allows any subset of the three spokes and requires $`r>1`$.
This proves (2).

## Correlation of determinant characters

For any size $`m\ge 1`$, write $`d`$ also for the determinant character
on symmetric $`m`$ by $`m`$ matrices. For a uniform such matrix $`W`$
we use

```math
|\mathbb E d(W)|=O_m(q^{-1}),\qquad
 |\mathbb E d(W)d(W-H)|=O_m(q^{-1})\quad(H=H^T\ne0).           \tag{3}
```

The second estimate is uniform even for singular nonzero $`H`$.

We use repeatedly that a nonzero polynomial of total degree $`b`$
vanishes on at most a fraction $`b/q`$ of independent uniform
arguments. Induct on the number of arguments, separating the
leading coefficient in the last argument and applying the
univariate root bound.

For the first estimate, condition on all entries except the first
diagonal entry. The determinant is affine in this entry with
nonzero slope except on a set of probability $`O_m(1/q)`$ by the
polynomial bound. For the second estimate, by congruence take
$`H_{11}\ne0`$ using odd characteristic. This change preserves the
uniform law and determinant signs. Both affine functions have
nonzero slopes and distinct roots outside the zero set of a
nonzero polynomial of bounded degree. Indeed the slopes are
nonzero determinant polynomials. For the distinct roots, the
cross product of their slope and constant coefficients is not
identically zero. Set the off-diagonals of $`W`$ to zero and its
lower block to $`zI`$. The first determinant has root zero, and
the second at that root has leading term $`-H_{11} z^{m-1}`$.
For distinct roots $`a,b`$ the sum of $`\chi((t-a)(t-b))`$ over $`t`$
is $`-1`$, by using $`(t-a)/(t-b)`$ for $`t\ne b`$. This proves (3),
also with empty lower block.

## Mass and forced signs

Call a cofacial pair forced if it lies in a full face. Except on
a set of $`\nu`$-mass $`O_D(q^{-1/400})`$, every cofacial difference
is nonsingular by the entropy theorem. On that locus a full face
$`j`$ forces

```math
\eta_{ik}=\epsilon_{ik,j}
                   \qquad (i,k\in A_j,\ i\ne k)              \tag{4}
```

by [OAI26, Lemma 4.4, (4.8)](../REFERENCES.md). In detail,
$`X_i-Y_j`$ and $`X_k-Y_j`$ have complementary rank-$`r`$ images
because their difference is invertible. In the concatenated basis
of these images their difference has the form $`P\,\mathrm{diag}(R,-S)P^T`$
with $`R,S`$ the two nonsingular quotient forms, giving (4).

With zero or one full face the mass of $`\nu`$ is one by translation
invariance and the normalization of each factor. With two full faces
the only pair forced twice is $`45`$. In this case write

```math
a_i=c_0\xi_{i1}\xi_{i4}\quad(i=4,5).
```

We have

```math
\int 1\,d\nu=1+a_4a_5+O_D(q^{-1/400}).     \tag{5}
```

Indeed the points $`0,2,1,3`$ attach to only one full center each,
so integrating them gives one. Points $`4,5`$ each give a two-spoke
factor with leaves $`Y,Z`$. Restrict to $`\det(Y-Z)\ne0`$ at cost
$`O_D(q^{-1/400})`$ by the entropy theorem on the opposite side.
On that locus the factors are uniformly bounded and agree in
$`L^1`$ for independent uniform $`Y,Z`$ with
$`1+a_i d(Y-Z)`$ up to $`O_D(q^{-1/2})`$ by
[OAI26, Lemma 4.5, (4.16)](../REFERENCES.md).
Reversing both differences multiplies both layer signs by $`c_0`$,
so leaves $`a_i`$ unchanged. We may now integrate the product of the
bounded approximations without the restriction, losing $`O_D(1/q)`$.
Use (3) and the singular probability $`O_D(1/q)`$ for $`Y-Z`$ to get
(5). The sign $`a_4a_5`$ equals
$`\epsilon_{45,1}\epsilon_{45,4}`$. Thus incompatible prescriptions
in (4) give negligible mass, in agreement with the zero on the
right side of (1). We may henceforth assume compatibility.

## The free signs

For any nonempty set $`L`$ of distinct **unforced** cofacial pairs
we prove

```math
\int\prod_{ik\in L}\eta_{ik}\,d\nu
                          =O_D(q^{-1/400}).                  \tag{6}
```

In particular the signs in this calculation need no joint
independence assumption.

### Zero or one full face

With one full face condition on its center. The four incident
point matrices are independent translates of the respective
signed rank layers. The two outside matrices are independent
uniforms, independent of these four. With no full face all six
are independent uniforms. In either case each point distribution
has largest atom $`O_D(1/q)`$. For a layer this follows already
from the uniformity of its image among $`r`$-subspaces, of which
there are at least $`q^{r^2}`$ by taking graphs of maps between
complementary $`r`$-spaces.

Choose a point $`i`$ incident with $`L`$ for which all its neighbors
in $`L`$ are outside the full face. If there is an endpoint in
the full face choose that endpoint, since every pair within that
face is forced. Otherwise any endpoint works. With no full face
choose any endpoint as well.

For the conditional law $`\mu`$ of $`X_i`$, put

```math
f_\mu(W_1,\ldots,W_k)=\mathbb E_{X\sim\mu}\prod_{\ell=1}^k d(X-W_\ell)
```

where $`k\ge1`$ is the degree of $`i`$ in $`L`$. For independent uniform
$`W_\ell`$, expanding the square with $`X,X'`$ independent of law $`\mu`$
gives

```math
\mathbb E_W |f_\mu(W)|^2 =
 \mathbb E_{X,X'}\big(\mathbb E_{U\ {\rm uniform}}
                       d(X-U)d(X'-U)\big)^k=O_D(1/q).
                                                                  \tag{7}
```

Indeed $`X=X'`$ has probability at most the largest atom, and
otherwise the inner mean is $`O_D(1/q)`$ by (3). Hence
$`\mathbb E_W|f_\mu(W)|=O_D(q^{-1/2})`$, uniformly in the center.
Integrating $`X_i`$ first and bounding all factors away from $`i`$
by one in absolute value leaves exactly this upper bound. This
proves (6) in these cases.

### Two full faces

The unforced pairs are precisely $`01,12,23`$. They form a path.
In particular any nonempty $`L`$ has a leaf $`i`$, and its unique
neighbor $`j`$ in $`L`$ is attached to the other full center. Write
$`Y',Z'`$ for the centers attached to $`i,j`$ respectively, in either
order. The shared points $`4,5`$ occur in no unforced pair.

Restrict to $`Y'-Z'`$ nonsingular at cost $`O_D(q^{-1/400})`$ as
in (5). Integrate $`4,5`$. The resulting weight on $`Y',Z'`$ is
bounded by $`O_D(1)`$ on this locus, again by the two-spoke bound
in Lemma 4.5. The other four points are drawn independently given
the centers, each from the indicated translate of a single
signed rank layer. Integrate $`X_i`$ first. Only its one pair
sign occurs, leaving $`f_{\mu_{Y'}}(X_j)`$ with $`k=1`$ in (7).
Take absolute values and drop all other pair signs. Bound the
weight on the centers by its uniform upper bound and remove the
restriction. We are left, up to this constant, with

```math
\mathbb E_{Y',Z'}\mathbb E_{X_j\mid Z'} |f_{\mu_{Y'}}(X_j)|
```

under **independent uniform** centers. Averaging the translated
law of $`X_j`$ over $`Z'`$ makes $`X_j`$ uniform and independent of
$`Y'`$. Equation (7) therefore bounds this expectation by
$`O_D(q^{-1/2})`$. This finishes (6).

## Recovering all square factors

In (2) replace each forced sign by (4), at cost $`O_D(q^{-1/400})`$
by the singular estimate. Products of boundedly many sign factors
are bounded independently of $`q`$. For each unforced sign use
$`\eta_{ik}^2=1`$ off that same exceptional set. Expanding the
result as a multilinear polynomial, all nonconstant monomials
have integral $`O_D(q^{-1/400})`$ by (6). Thus the answer is the
mass of $`\nu`$ times the average obtained by giving each unforced
pair an independent uniform sign, up to the required error.

A boundary pair tested by two nonfull faces, with active endpoints
in both, therefore gives
$`1+\epsilon_{ik,j}\epsilon_{ik,\ell}`$. If one face is full and
the other tests this pair, (4) gives the identical expression.
The pair shared by two full faces, when present, gives that
expression through (5). In each case this equals the four-sign
factor on the right of (1). A pair tested by at most one face,
including any diagonal, contributes one. This accounts for all
pairs and proves (1). All estimates are uniform since the
collection of active sets and sign assignments is finite.
$`\square`$
