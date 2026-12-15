# Conditional twelve-vertex incidence counterexample under RL12

**Status.** This manuscript proves the implication from the explicit
rank-layer parity limit **RL12**. The separate
[transverse proof](twelve-transverse.md) establishes RL12 using the
[singular-configuration entropy theorem](twelve-entropy.md). Together the
three arguments establish unconditionally that the lexicographic
minimum pair is at most $`(12,20)`$. They do not establish minimality or
supply an explicit numerical witness.

**Provenance.** The rank-layer kernel and sign-activation method are adapted
from [OAI26](../REFERENCES.md), §§3.1–3.5, especially equations
(3.2)–(3.4), (3.6)–(3.16), and (3.17)–(3.28).
The use of a *whole surviving orbit* of stable-color-preserving incidence
endomorphisms adapts [AK26](../REFERENCES.md), §§4–7. The graph and its
self-dual symmetrization here are different. The cited OAI26 parity identity
is equation (3.4); equation (3.5) defines its oriented density.

## Graph, normalization, and premise

Let $`P=\{0,\ldots,5\}`$ and $`F=\{F_0,\ldots,F_5\}`$ be disjoint.
Give the faces the following **cyclic boundary orders**:

| Face | Boundary |
|---|---|
| $`F_0`$ | 0,2,1 |
| $`F_1`$ | 0,5,4,2 |
| $`F_2`$ | 0,1,5 |
| $`F_3`$ | 1,2,3 |
| $`F_4`$ | 1,3,4,5 |
| $`F_5`$ | 2,4,3 |

Let $`H`$ be the 12-vertex bipartite point-face incidence graph. It has twenty
incidences $`C`$ and hence twenty edges. The ten unordered boundary edges $`E`$
of the point graph are

$`01,02,12,05,45,24,15,13,23,34`$.

Each belongs to exactly two faces. For $`e=\{v,w\}`$ in faces $`F_{j},F_{k}`$, set
$`U_e=\{(v,j),(w,j),(v,k),(w,k)\}`$, a four-element set of incidences. The two
faces of each edge are distinct, and distinct faces share at most one
boundary edge. The face-neighbor graph is connected: for instance the edges
$`02,01,12,45,24`$ give a spanning tree rooted at $`F_0`$. The
[finite checker](../code/verify_twelve_activation.py) verifies these statements directly from the cyclic
orders.

For a finite kernel $`W:X\times Y\to[0,\infty)`$, with finite probability laws on $`X,Y`$, let

```math
t_{P,F}(W)=\mathbb E\prod_{(i,j)\in C}W(X_i,Y_j).
```

The expectation uses independent vertex draws, including repeated *values* at distinct
vertices. Write $`W^T(y,x)=W(x,y)`$. For a symmetric kernel $`V`$, write $`t(H,V)`$
for the analogous ordinary homomorphism density.

Fix one positive even dimension $`D=2r`$ with $`r\ge1`$. For each odd prime $`q`$, let $`S_D`$ be the finite
space of symmetric $`D\times D`$ matrices over $`\mathbb F_q`$ with uniform measure. With
$`\mathrm{sgn}(Z)`$ the quadratic character of the determinant of the induced
nondegenerate form on the quotient by $`\mathrm{rad}(Z)`$, define

```math
K_\xi(Z)=\frac{\mathbf{1}_{\{\mathrm{rank}(Z)=r,\ \mathrm{sgn}(Z)=\xi\}}}
{\Pr(\mathrm{rank}(Z')=r,\ \mathrm{sgn}(Z')=\xi)},
\qquad \xi\in\{+1,-1\}.
```

The denominators are positive, and $`K_\xi`$ is rational,
nonnegative, and of mean one.

**Premise RL12.** As $`q\to\infty`$ through odd primes, for every active incidence set
$`B\subseteq C`$ and signs $`\xi\in\{\pm1\}^B`$, independent uniform $`X_i,Y_j\in S_D`$ satisfy

```math
\mathbb E\prod_{(i,j)\in B}K_{\xi_{ij}}(X_i-Y_j)
=\prod_{e\in E:\,U_e\subseteq B}\left(1+\prod_{\kappa\in U_e}\xi_\kappa\right)+o(1).
\qquad\text{(RL12)}
```

The error is uniform over this finite family; pointwise convergence for
each pair $`(B,\xi)`$ is equivalent. The premise concerns **every** active set,
since independent coordinate activations produce arbitrary sets. The cited
OAI26 13-point theorem has triangular faces and does not supply RL12 for
these quadrilateral faces. No reverse-difference
limit is needed below.

**Conditional theorem.** If RL12 holds for one fixed even $`D`$, there is a
finite uniform rational nonnegative symmetric matrix $`A`$ with

```math
t(H,A)<(\mathrm{mean}A)^{20}.
```

There is also a finite simple graph $`G`$ with at least one edge and
$`t(H,G)<p(G)^{20}`$, where $`p(G)=2|E(G)|/|V(G)|^2`$ and $`t`$ counts all
homomorphisms. Thus RL12 would imply that the lexicographic minimum pair is at most
$`(12,20)`$; it would not establish minimality.

## Stable maps and self-duality

Starting one-dimensional color refinement from the two part colors, the
stable cells are

```math
\begin{array}{ll}
\text{points:}&\{0,3\},\ \{1,2\},\ \{4,5\},\\
\text{faces:}&\{F_0,F_3\},\ \{F_1,F_4\},\ \{F_2,F_5\}.
\end{array}
```

The degree and neighbor-degree refinement gives these cells in two rounds.
Writing the three point cells as $`A,B,C`$ and face cells as $`D,E,L`$ in the
displayed order, their neighbor-cell histograms are respectively
$`A:D+E+L`$, $`B:2D+E+L`$, $`C:2E+L`$, $`D:A+2B`$, $`E:A+B+2C`$,
$`L:A+B+C`$. Thus the partition is stable.
Every stable-color-preserving incidence endomorphism is either the identity
or the reversal

```math
\rho_P=(0\ 3)(1\ 2)(4\ 5),\qquad
\rho_F=(F_0\ F_3)(F_1\ F_4)(F_2\ F_5).\qquad\text{(1)}
```

Here endomorphisms may initially repeat images. To see the claim without an
injectivity assumption, label the two vertices in each stable cell by bits:
$`0,1`$ for $`\{0,3\}`$, $`\{1,2\}`$, $`\{4,5\}`$, $`\{F_0,F_3\}`$, $`\{F_1,F_4\}`$, $`\{F_2,F_5\}`$ in
that order. The incidence relations between the point cells $`A,B,C`$ and
face cells $`D,E,L`$ are: matchings with equal bits for $`A-D,A-E,A-L,B-L`$;
matchings with opposite bits for $`B-E,C-L`$; complete $`K_{2,2}`$ for
$`B-D,C-E`$; and no other edges. Let $`t`$ be the image bit of point $`0`$.
The three equal-bit matchings from $`A`$ determine images of $`F_0,F_1,F_2`$ to
have bit $`t`$. The incidences of $`F_2`$ with point $`1`$, and of $`F_4`$ with point
$`1`$, then force the image bit of point $`3`$ to be $`1-t`$. The remaining
matching constraints determine every point and face image. Choosing $`t=0`$
gives the identity; choosing $`t=1`$ gives (1). Both are automorphisms.
The reversal also maps the listed cyclic face boundaries to cyclic face
boundaries, and so permutes the ten boundary edges and their four-corner
sets $`U_e`$.
Equivalently, the checker enumerates all $`2^{12}=4096`$ stable-cell maps and
finds exactly these two endomorphisms.

The incidence graph is also self-dual. An explicit part-swapping involution
$`\delta`$ is

```math
\begin{array}{c|cccccc}
v&0&1&2&3&4&5\\\hline
\delta(v)&F_2&F_1&F_4&F_5&F_3&F_0\\
\end{array}
\qquad
\begin{array}{c|cccccc}
v&F_0&F_1&F_2&F_3&F_4&F_5\\\hline
\delta(v)&5&1&0&4&2&3
\end{array}\qquad\text{(2)}
```

Checking the twenty incidences shows that (2) preserves adjacency. Hence
for **every** rectangular kernel $`W`$, independently of `RL12`, reindexing
source vertices gives the exact equality

```math
t_{P,F}(W^T)=t_{P,F}(W).\qquad\text{(3)}
```

This permits exact symmetrization for the oriented kernel.

## One coordinate per incidence and the negative orbit

Use the twenty incidences $`C`$ themselves as independent matrix coordinates.
At a target corner $`\kappa=(v,j)`$, let $`e,f`$ be the two boundary edges of $`F_j`$
meeting at $`v`$. Put $`M_\kappa=U_e\cup U_f`$ and $`\Gamma_\kappa=U_e\triangle U_f=M_\kappa\setminus\{\kappa\}`$. Their sizes
are seven and six, since $`U_e\cap U_f=\{\kappa\}`$. Choose a rational
$`\theta\in(0,1)`$, say $`\theta=1/2`$, and signs $`\sigma_\kappa`$ with exactly one negative sign.

For an incident target type pair $`\kappa`$, choose one of two activation branches
with probability $`1/2`$ each. In the first, activate $`S=M_\kappa`$ and assign sign
vector $`\xi`$ probability $`2^{-7}(1+\sigma_\kappa \theta\prod_{\gamma\in\Gamma_\kappa}\xi_\gamma)`$; in the second,
activate $`S=\Gamma_\kappa`$ and assign sign vector probability
$`2^{-6}(1-\sigma_\kappa \theta\prod_{\gamma\in\Gamma_\kappa}\xi_\gamma)`$. At a nonincident target type pair,
activate nothing. These are normalized positive rational laws.

For $`\alpha\subseteq C`$, set $`\varphi_\alpha(S,\xi)=\prod_{\gamma\in\alpha}\xi_\gamma`$ when $`\alpha\subseteq S`$, and set $`\varphi_\alpha(S,\xi)=0`$ otherwise. Let
$`A_{ab}(\alpha,\beta)=\mathbb E(\varphi_\alpha\varphi_\beta)`$ for the law at target types $`(a,b)`$. Every
nonempty $`\varphi_\alpha`$ has mean zero: the only possibly biased nonempty character
is $`\Gamma_\kappa`$, and its two branch biases cancel. Therefore

```math
A_{ab}(\varnothing,\beta)=0\quad(\beta\ne\varnothing),\qquad
A_{ab}(\alpha,\beta)=0\quad
(\alpha\cap\beta=\varnothing,\ \alpha\cup\beta\ne\varnothing).\qquad\text{(4)}
```

At an incident target corner with adjacent edges $`e,f`$, the exceptional
overlap is

```math
A_\kappa(U_e,U_f)=\sigma_\kappa\theta/2.\qquad\text{(5)}
```

For arbitrary part-preserving type map $`m=(a:P\to P,b:F\to F)`$, including maps
with repeated images, define the full all-nonempty coefficient

```math
C(m)=\sum_{\alpha:E\to\mathcal P(C)\setminus\{\varnothing\}}
\prod_{\kappa=(i,j)\in C}
A_{a(i),b(j)}\bigl(\alpha_{e(\kappa)},\alpha_{f(\kappa)}\bigr).\qquad\text{(6)}
```

The key support identity is

```math
\bigcap_{\kappa\in U_g}M_\kappa=U_g
\quad\text{for every boundary edge }g.\qquad\text{(7)}
```

To prove it, availability is symmetric: $`\gamma\in M_\kappa`$ exactly when the two
corners lie in one common $`U_e`$. Fix a coordinate $`\gamma=(v,j)`$ and its two
boundary edges $`e=\{v,w\}`$, $`f=\{v,z\}`$. The possible active corners in
$`M_\gamma`$ lie on only three faces: $`F_j`$, its opposite face across $`e`$, and
its opposite face across $`f`$. On $`F_j`$ they use just $`v,w,z`$; on the two
opposite faces they use respectively $`v,w`$ and $`v,z`$. If all four corners
of some square $`U_g`$ lie in $`M_\gamma`$, its two faces must be among these
three. $`F_j`$ with either opposite face forces $`g=e`$ or $`g=f`$, because two
faces share at most one boundary edge. The two opposite faces alone cannot
support a square: their available endpoint sets intersect only at $`v`$.
Thus $`U_g\subseteq M_\gamma`$ precisely when $`\gamma\in U_g`$, proving (7).

In a nonzero term of $`C(\mathrm{id})`$, (7) gives $`\alpha_g\subseteq U_g`$ for every $`g`$.
At each corner the two nonempty adjacent labels must intersect by (4),
and their available supports meet only at that corner. Therefore the
corner belongs to both labels. Applying this to all four corners of each
$`g`$ forces $`\alpha_g=U_g`$. Thus there is exactly one nonzero term, and (5)
gives

```math
C(\mathrm{id})=\prod_{\kappa\in C}(\sigma_\kappa\theta/2)
=-(\theta/2)^{20}.\qquad\text{(8)}
```

For the reversal $`\rho`$, relabel the ten boundary edges by $`\rho`$ and reindex
the twenty source corners. The unique nonzero labeling is
$`\alpha_g=U_{\rho(g)}`$; its product uses each target sign once, so

```math
C(\rho)=-(\theta/2)^{20}.\qquad\text{(9)}
```

The local laws need not be invariant under $`\rho`$; the full-product
reindexing is enough. If $`m`$ is not an incidence endomorphism, one source
incidence maps to a nonincident type pair. Its activation is empty and
every summand of (6) is zero, so $`C(m)=0`$.

## Rational pinning and density expansion

We use a finite score lemma, the nondiscrete version of the cited OpenAI
color-refinement pinning step. For any finite bipartite graph, there are
**integer** vertex scores $`s_a`$ and pair scores $`s_{ab}`$ such that

```math
Q(m)=\sum_{v\in V(H)}s_{m(v)}+\sum_{(i,j)\in C}s_{a(i)b(j)}.
```

This score is maximized precisely by maps preserving every stable color. To prove it,
let $`\ell_t`$ be the colors after round $`t`$ and $`h_t(v)`$ the histogram of
$`\ell_{t-1}`$-colors of neighbors. At round $`t`$ assign vertex score
$`-\|h_t(v)\|^2`$ and pair score
$`2h_t(a)(\ell_{t-1}(b))+2h_t(b)(\ell_{t-1}(a))`$. If a map preserves prior
colors, its round-score loss from the identity is
$`\sum_v \|h_t(m(v))-h_t(v)\|^2`$, a nonnegative integer, zero exactly when
the next colors are preserved. Weight finitely many rounds by sufficiently
large descending integer powers. The first failed round then dominates
all later gains. A map preserving final colors ties the identity at all
rounds. This proves the assertion without assuming that the maximizing
maps are graph endomorphisms.

Let $`Q^*`$ be the maximum. Set $`s_{\max}=\max_{a\in P,b\in F}s_{ab}`$.
Choose a sufficiently large integer $`T>1`$, with
$`Z_P=\sum_{a\in P}T^{s_a}`$ and $`Z_F=\sum_{b\in F}T^{s_b}`$.
Use type priors $`\pi_a=T^{s_a}/Z_P`$, $`\nu_b=T^{s_b}/Z_F`$, and thinning probabilities
$`\lambda_{ab}=T^{s_{ab}-s_{\max}}`$. At each type pair use the activation law above with
probability $`\lambda_{ab}`$ and the empty law otherwise. These are all rational.
In a fully nonempty term, thinning contributes exactly one factor $`\lambda_{ab}`$
per source incidence. Its prior-weighted coefficient is

```math
c(T)=Z_P^{-6}Z_F^{-6}T^{-20s_{\max}}
\sum_{m=(a,b)}C(m)T^{Q(m)}.\qquad\text{(10)}
```

At maximum score, non-endomorphisms have zero coefficient and (1) are
the only endomorphisms. Their sum is $`-2(\theta/2)^{20} T^{Q^*}`$. Every remaining
map has a strictly lower integer score, so its finite total contribution
is $`o(T^{Q^*})`$ as $`T\to\infty`$. Fix a finite integer $`T`$ with $`c(T)<0`$.

Define $`X=P\times S_D^C`$, $`Y=F\times S_D^C`$ with the rational type priors and
independent uniform matrix coordinates, and

```math
W_q((a,x),(b,y))=\mathbb E_{S,\xi\mid a,b}
\prod_{\gamma\in S}K_{\xi_\gamma}(x_\gamma-y_\gamma).\qquad\text{(11)}
```

This is a finite rational nonnegative kernel. It has mean exactly one at
every type pair: independent uniform coordinate differences and
$`\mathbb E\,K_\xi=1`$ give this before averaging the law.

In the oriented $`H`$-density, expand each incidence's law independently,
even if several source vertices happen to draw the same type. Apply
`RL12` separately to each of the twenty independent matrix coordinates,
then expand its ten square factors. A square $`e`$ receives a coordinate
subset $`\alpha_e\subseteq C`$; at a corner the two labels contribute exactly the moment
in (6). If one adjacent label is empty and the other is nonempty, (4)
kills the term. The boundary cycle of each face and then connectivity of
the face-neighbor graph force every surviving term to have either all
labels empty or all labels nonempty. The former contributes one; (10)
is the latter. Since all sums are finite, the premise's $`o(1)`$ survives:

```math
t_{P,F}(W_q)=1+c(T)+o(1).\qquad\text{(12)}
```

Fix a sufficiently large odd prime $`q`$ so that $`t_{P,F}(W_q)<1`$; denote
this kernel by $`W`$. Its mean is one. By the exact self-duality (3),
$`t_{P,F}(W^T)=t_{P,F}(W)<1`$.

## Symmetric rational matrix and simple host

On the product probability space $`\Omega=X\times Y`$, set

```math
V((x,y),(x',y'))=W(x,y')W(x',y).\qquad\text{(13)}
```

It is symmetric, finite, rational and nonnegative, and $`\mathbb E V=1`$. The two
factors in the product over the incidences of $`H`$ use disjoint families
of independent vertex coordinates. Hence

```math
t(H,V)=t_{P,F}(W)t_{P,F}(W^T)=t_{P,F}(W)^2<1.\qquad\text{(14)}
```

All atom weights of $`\Omega`$ are rational. Clone each atom in proportion to
its weight, using a common denominator, to obtain a uniform finite set;
copy the rational values of $`V`$ between clones. This produces the stated
uniform rational symmetric matrix $`A`$ with mean one and (14).

For a finite simple host, choose a rational $`L\ge\max V`$ and put $`U=V/L`$.
Then $`0\le U\le1`$, $`\mu=\mathbb E U=1/L>0`$, and $`\tau=t(H,U)<\mu^{20}`$. Let
$`\Delta=\mu^{20}-\tau>0`$. Sample $`n`$ independent atom labels and independently
place each unordered edge $`\{a,b\}`$ with probability $`U(z_a,z_b)`$; place no
loops. For ordinary homomorphism density, an injective source map has
expected indicator $`\tau`$. The fraction of source maps identifying any two
of the twelve vertices is at most $`66/n`$, so
$`\mathbb E\,t(H,G_n)\le\tau+66/n`$. Also $`\mathbb E\,p(G_n)=(1-1/n)\mu`$, and Jensen plus
$`(1-1/n)^{20}\ge1-20/n`$ gives
$`\mathbb E\,p(G_n)^{20}\ge\mu^{20}(1-20/n)`$. Thus any integer
$`n>(66+20\mu^{20})/\Delta`$ makes $`\mathbb E\bigl(t(H,G_n)-p(G_n)^{20}\bigr)<0`$. At least one
realization has the required strict inequality, and it has an edge.

## Verification boundary

The [stdlib checker](../code/verify_twelve_activation.py) verifies the literal incidences and two
occurrences per boundary edge, the support identity, face-dual
connectivity, stable cells and their only two endomorphisms, and the
self-dual involution. It does **not** establish `RL12`, the score lemma,
the coordinate expansion, or the sampling argument. The latter three
are proved above; RL12 is proved in the separate
[transverse manuscript](twelve-transverse.md). The quadrilateral faces
require that additional proof. No numeric prime, explicit matrix table
or simple host is supplied.
