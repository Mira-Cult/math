# Exact saturated levels for binary abelian cosets

For a finite group $`G`$, let $`\lambda_R(G)`$ be the least full
saturated affine level sufficient to decide all instances of
unary and binary subgroup cosets of $`G`$, allowing infinity.
Use a nonzero associative unital coefficient ring $`R`$ and put
$`\lambda_R(1)=1`$. Binary here specifies arity two. The
[abelian saturated formula at arity at least three](../references.md#gk)
of Gkantzounis, Theorem 3.8 and Corollary N.2, depends on the
exponent for finite coefficient rings. At arity two the two
largest cyclic summands at each prime matter, and there
is an additional threshold for their gap. We use the [same
diagram conventions](nilpotent.md#from-tables-to-a-functional).
The [pinned width on original variables](binary-abelian.md)
is a different parameter.

**Theorem.** Let $`A`$ be a nontrivial finite abelian group and $`R`$ a
nonzero associative unital coefficient ring. Use every unary and
binary coset over $`A`$. For $`p\mid |A|`$ let $`t\ge s`$ be the largest
and second largest cyclic exponent indices of $`A_p`$, with $`s=0`$ on a
cyclic component. Put

```math
h=\min\{a\ge0:p^aR=p^{a+1}R\},\qquad \min\varnothing=\infty .
```

The level $`\lambda_R(A)`$ is the maximum over $`p`$ of the entries
in this table.

```math
\begin{array}{c|c}
 \text{condition}&\text{level}\\ \hline
 s=0 &1+\mathbf1_{\{h=0\}}\\
 s\ge1,\quad h=0 &\infty\\
 s\ge1,\quad 1\le h\le s &p^{s-h}+\mathbf1_{\{t\ge s+2\}}\\
 s\ge1,\quad s<h<\infty &1+\mathbf1_{\{t\ge 2h-s+2\}}\\
 s\ge1,\quad h=\infty &1 .
 \end{array}
```

Thus every finite abelian group has saturated integer level one
at arity two. For $`\mathbb F_p`$ on an abelian $`p`$-group, the level
is $`1`$ if $`s=0`$ and $`p^{s-1}+\mathbf1_{\{t\ge s+2\}}`$ otherwise.

At each variable and each row occurrence there is a vertex,
labeled by its element or legal tuple. Projection from a row to
a position gives an arrow. At
saturated level $`L`$ we have mass-one tables on all lists of at most
$`L`$ such vertices, commuting by pushforward with arrows in any slot,
coordinate selection, duplication and permutations. The result
concerns existence of such tables, including for infinite $`R`$.

## Reductions

Solve separately on the Sylow components. Subgroup cosets split and
tables push forward. Conversely a lower example on one component
embeds in the whole group, using unary subgroup membership. Write
$`C_j=\mathbb Z/p^j\mathbb Z`$, including the trivial $`C_0`$. Thus we
may work with $`A=C_t\oplus B`$ where $`B`$ has exponent $`p^s`$.

The [coefficient reductions](abelian-width.md#upper-bound)
will be used throughout. For $`1\le l\le h`$ finite, send any
given finite tables additively to $`C_l`$, taking one to one.
When $`h\ge t`$ use $`l=t`$. Ordinary means in $`A`$ then solve the
instance at level one, since the weighted mean of a coset stays
in it and commutes with projection. For lower bounds at
$`0<h<\infty`$ we construct data over both $`C_h`$ and
$`\mathbb Z[1/p]`$ for the same instance, then use the [additive
combination](abelian-width.md#transfer-to-the-given-template).
If $`h=0`$, the prime is a unit and $`\mathbb Z[1/p]`$ alone suffices.

Every unary or binary subgroup coset is an intersection of fibers of
homomorphisms to $`C_t`$, by decomposing the quotient into cyclic groups.
Write one such equation on a row as

```math
a_i x_i+a_j x_j+p^{t-s}g(h_i,h_j)=d,\qquad
 (x_i,h_i),(x_j,h_j)\in C_t\oplus B,                          \tag{1}
```

where $`g:B^2\to C_s`$ is a homomorphism. The subscripts name the two
positions even for a repeated variable. Unary rows omit one term,
equivalently using a dummy variable pinned to zero with its point
weights. Every equation uses the tables at the original row vertex
and its arrows.

## Cyclic groups when p is a nonunit

We construct centres for $`\mathbb F_p`$-weights of mass one on cyclic
$`p`$-groups, natural under all affine maps, including maps with smaller
image. The centre belongs to the smallest coset containing the support.
This suffices for (1) with $`B=0`$. The two expressions $`a_i x_i`$ and
$`d-a_j x_j`$ have identical distributions by the row marginal laws,
so their centres agree.

For $`p=2`$ choose the unique residue of nonzero mass at each step
through the nested residue classes, starting at the whole group.
At each step a class of mass one has exactly one of its two children
of mass one. This choice respects translations, multiplication by a
unit, quotient by a subgroup and inclusion of a subgroup, by the
nested residue partitions. They generate all affine maps.

For odd $`p`$ proceed in order of increasing group size. In $`C_j`$ for
a proper support coset use its already defined centre, choosing any
origin and a cyclic identification. For full support coset prescribe
the image modulo $`p^{j-1}`$ as the centre of the pushed weights. We
must lift it equivariantly under affine automorphisms. The case
$`j=0`$ is immediate.

Take a Sylow $`p`$-subgroup $`P`$ of the affine stabilizer of the weights.
It fixes a support element by counting orbits modulo $`p`$. Translate
this element to zero. Then each element of $`P`$ acts by a unit $`u`$
congruent to one modulo $`p`$. Every nonfixed orbit of this unit loses
a factor $`p`$ in size under reduction modulo $`p^{j-1}`$. Indeed for
$`u\ne1`$ put $`k=v_p(u-1)\ge1`$. By the binomial theorem,
$`v_p(u^{p^l}-1)=k+l`$ using an integer lift, since $`p`$ is odd.
Thus at a point of valuation $`a<j-k`$ the orbit size is $`p^{j-k-a}`$
before projection and $`p^{j-k-a-1}`$ afterwards. Each nonfixed orbit
therefore contributes zero to the pushed weights. This works for every
$`u`$ in $`P`$. Since all the fixed subgroups are linearly ordered, the
pushed weights are supported in the image of $`\operatorname{Fix}(P)`$.
By induction their prescribed centre belongs to this image. Choose
any fixed lift and undo the translation.

The orbit of this lift under the whole stabilizer has size prime to
$`p`$, since its point stabilizer contains $`P`$. Averaging this orbit in
the prescribed fiber, a torsor for $`\mathbb F_p`$, gives a point fixed
by the whole stabilizer. Choose one per isomorphism class and transport.
This proves equivariance. Compatibility with a single reduction follows
by construction for full support coset. On a proper support coset it
follows from induction applied to the restriction of the reduction.
Compatibility with subgroup inclusion follows from use of the smallest
support coset. These maps and affine isomorphisms generate all affine
maps, completing the induction.

## A criterion for affine readings

Assume $`s\ge1`$, use $`C_l`$ tables for $`1\le l\le s`$, and put
$`D=p^{s-l}`$. Consider new variables $`y_i`$ in finite abelian groups
of exponent dividing $`p^s`$, each read from one original variable.
We wish to solve a list of affine equations

```math
f_i(y_i)=f_j(y_j)\quad\text{in }C_s .
```

The maps may depend on the equation. A fixed constant is also allowed
on one side. The answers need not be attained by a label of the
original variable. Suppose for every list $`Y`$ of at most $`D-1`$
original variables and fixed values on $`Y`$, the two distributions
on $`C_s`$ obtained from the tables on $`(Y,i)`$ and $`(Y,j)`$ by retaining
these fixed values and applying the two maps agree. No division by
the mass is meant here. We claim the affine equations are solvable.

Indeed otherwise there is a linear combination of their discrepancies
identically equal to a nonzero constant in $`C_s`$. To see this, take
the product of their target groups and divide by the image of the
joint homogeneous map. A homomorphism to $`C_s`$ detects the nonzero
constant class, by cyclic decomposition. Absorb the individual
coefficients into the $`f`$'s. Use the [faithful character](abelian-width.md#upper-bound)
$`\chi(u)=(1+X)^u`$ in $`C_l[X]/(X^{D+1})`$.
Telescope the product of the characters of the discrepancies minus
one. It is a nonzero polynomial whose coefficients do not depend on
the variables. Each telescoping term is a factor

```math
\chi(f_i)-\chi(f_j)
```

times $`\chi(-f_j)`$ and characters of earlier discrepancies. This
difference has zero constant coefficient. Expand the other factors
as products of unary characters. Each term through degree $`D`$ now
has this unary difference at positive degree times a tester on at
most $`D-1`$ other variables. The given equalities make its pairing
zero. Pairing sums of functions on at most $`D`$ variables is well
defined by the constant and nondefault-indicator basis as in the
same proof. A nonzero constant has nonzero pairing by mass
one, a contradiction.

If $`t=s`$, apply the criterion to (1) directly by putting the two
positions on opposite sides. The distributions agree by the arrow
laws, at level $`D`$.

## A one-digit gap

Suppose $`t=s+1`$. Use level $`D`$. Choose $`b_i\in C_{s+1}`$ lifting
the unary mean modulo $`p`$ of $`x_i\bmod p`$. Use the multiplicative lift
$`\tau(u)=\widehat u^{\,p^s}\bmod p^{s+1}`$ of residues. It is well
defined by the binomial theorem. Write

```math
x_i=b_i+\tau(u_i)+p z_i,\qquad u_i\in\mathbb F_p,\quad z_i\in C_s .
```

Taking means in (1) modulo $`p`$ gives
$`d\equiv a_i b_i+a_j b_j\bmod p`$. On every legal tuple,
$`\bar a_i u_i=-\bar a_j u_j`$ in $`\mathbb F_p`$, so

```math
\tau(\bar a_i)\tau(u_i)=\tau(-\bar a_j)\tau(u_j).
```

The sign stays inside the lift to include $`p=2`$. Use new variables
$`w_i,z_i,h_i`$ with $`w_i\in C_s`$ reading $`\tau(u_i)\bmod p^s`$.
Impose that last equality with $`w_i,w_j`$ modulo $`p^s`$. Subtract
the equality before reduction from (1) after substituting the
readings, and divide the resulting equation by $`p`$. This gives

```math
a_i z_i+a_j z_j+g(h_i,h_j)
 +\frac{a_i-\tau(\bar a_i)}p w_i
 +\frac{a_j+\tau(-\bar a_j)}p w_j
 =\frac{d-a_i b_i-a_j b_j}p
 \quad\text{in }C_s.
```

Both new equations hold on every legal tuple, so the criterion gives
a solution in the new variables.

Lift all $`w_i`$ one digit to $`W_i\in C_{s+1}`$ satisfying the scaling
equalities over $`C_{s+1}`$. Edges with exactly one nonzero coefficient
force that coordinate to zero. Edges with two nonzero coefficients
identify the values by multiplicative lifts of nonzero field elements.
On a connected component of the latter edges, if any coordinate is
forced to zero or any cycle multiplier is nonidentity, all $`w_i`$
there are zero since such a multiplier differs from one by a unit.
Use zero lifts. Otherwise all cycle multipliers are one already in
$`C_{s+1}`$ by multiplicativity, so lift a root arbitrarily and transport.
Now $`x_i=b_i+W_i+p z_i`$ and the chosen $`h_i`$ satisfy (1).

## The general upper bound

For $`s\ge1`$ and $`h>0`$ take $`l=\min(s,h)`$ and $`D=p^{s-l}`$ as above.
We prove level $`D+1`$ suffices. The same proof with $`s=0`$ and $`D=1`$
gives level two over any $`R`$ for a cyclic group, without any use
of the affine readings criterion.

For any list $`Y`$ of at most $`D-1`$ variables, any variable $`v`$,
and any labeling of $`(Y,v)`$ of nonzero table entry, retain that
labeling in all the tables on $`(Y,v,\cdot)`$. This gives compatible
level-one data of a nonzero mass with a point mass of that weight
at $`v`$, by the diagonal law. We make no division by this mass.

For each $`i`$ and $`0\le a\le t`$ make a node $`(i,a)`$ reading
$`x_i\bmod p^a`$. Include directed truncation maps downwards. In (1)
let $`e_i`$ be the order exponent of $`a_i`$ in $`C_t`$, with $`e_i=0`$
if $`a_i=0`$, and similarly for $`j`$. For every $`q\ge s`$, multiplying
(1) by $`p^q`$ eliminates the $`h`$ terms. The remaining equation
gives a partial bijection between the nodes

```math
(i,(e_i-q)_+),\qquad (j,(e_j-q)_+)
```

because each corresponding coefficient acts injectively on the
indicated residues. Include both directions.

Start at the full residues of all the labels at $`v`$ in the
conditionings above. Propagate values along the indicated maps.
Any path from such a start has a defined image. Indeed in its
conditional level-one data the distribution at every visited node
is the same nonzero mass at the propagated value, successively by
the row laws. Thus the reachable residue sets are nonempty and match
bijectively at every two-way edge.

Let $`\alpha_i`$ be the largest precision at which only one residue
is reachable at $`i`$. Fix a lift $`b_i`$ in $`C_t`$ of this residue.
Every nonzero entry of a table on $`(Y,i)`$ as above satisfies
$`x_i\equiv b_i\bmod p^{\alpha_i}`$. Call (1) high if
$`\max(e_i-\alpha_i,e_j-\alpha_j)>s`$. In every high equation

```math
e_i-\alpha_i=e_j-\alpha_j=e>s.                  \tag{2}
```

Indeed take $`q=\max(s,e_j-\alpha_j)`$ in its partial bijection.
The right node has just one reachable residue, so the left node
does too. Thus $`e_i-\alpha_i\le q`$, and symmetry proves (2).

For every (1) put $`e=\max(s,e_i-\alpha_i,e_j-\alpha_j)`$.
Multiplication by $`p^e`$ gives a deterministic bijection between
two singleton reachable sets. Hence $`d-a_i b_i-a_j b_j`$ is divisible
by $`p^{t-e}`$. On a legal tuple the two events

```math
x_i\equiv b_i\pmod{p^{(e_i-e)_+}},
 \qquad x_j\equiv b_j\pmod{p^{(e_j-e)_+}}
```

are equivalent by that bijection. In the table on $`Y`$ and the row,
retain any fixed values of $`Y`$ and restrict the row to this event.
Both endpoint marginals are unchanged since the restriction is read
on either side and both marginals are supported there. This step
allows cancellations on projections of signed row tables.

On the indicated supports write $`x_i=b_i+p^{\alpha_i}v_i`$ with
$`v_i\in C_{t_i}`$, $`t_i=t-\alpha_i`$. Outside the supports extend
readings arbitrarily. For a low equation $`e=s`$, divide (1) after
subtracting the constants by $`p^{t-s}`$. This gives an affine equation
in $`h_i,h_j`$ and the residues of $`v_i,v_j`$ modulo $`p^s`$, using the
whole coordinate if its exponent is smaller. Indeed the coefficient
of $`v_i`$ is $`a_i p^{\alpha_i}/p^{t-s}`$ as a homomorphism to $`C_s`$.
The two sides of this equation have equal distributions in the
criterion. On the restricted row the difference reading
$`a_i(x_i-b_i)/p^{t-s}`$ is defined even on labels outside the support
and agrees with the desired reading on the endpoint marginal.
The opposite position works the same way. At $`s=0`$ these equations
are automatic.

On a high equation the row event is exactly the pair of forced
$`\alpha`$-residues. Division by $`p^{t-e}`$ and normalization of the
unit coefficients gives

```math
v_j=\gamma v_i+c+p^{e-s}g'(h_i,h_j)\pmod{p^e},             \tag{3}
```

where $`\gamma`$ is a unit and $`g'`$ is linear. Take a maximum-weight
spanning forest of the high edges, of weights $`e`$. The path for any
nonforest edge has all weights at least that edge's weight. By unit
affine changes of the $`v_i`$, normalize each forest edge to
$`\gamma=1,c=0`$ as in the [pinned proof](binary-abelian.md#upper-bound).
Carry the same changes
through the readings and low equations.

### Fixing initial digits on return paths

Orient each nonforest edge once. For such an edge $`i\to j`$ of
weight $`e`$, every $`v_i`$ occurring at a nonzero entry of a table
on $`(Y,i)`$ as above satisfies

```math
(\gamma-1)v_i+c=0\pmod {p^{e-s}}.           \tag{4}
```

Indeed take the corresponding conditional level-one data starting
at that very label at $`i`$. At each high edge restrict the row to
the pair of forced $`\alpha`$-residues as before. This time the
marginals may change, but they become exactly the conditional
marginals restricted to these residues at each vertex. The
conditional mass at $`i`$ remains nonzero. Along the forest path to
$`j`$ these restricted distributions of $`v\bmod p^{e-s}`$ agree,
and on the designated edge they transform by $`\gamma v+c`$.
The point mass at $`i`$ forces (4), also for a loop.

At each $`i`$ intersect all conditions (4) originating there.
They define a nonempty coset

```math
v_i\equiv b'_i\pmod {p^{q_i}}
```

since they hold throughout the unary support. If there are none use
$`q_i=0`$. On a nonisolated vertex $`q_i+s\le t_i`$ by the edge
weights. Use the standard representative $`0\le b'_i<p^{q_i}`$.
On the indicated supports define

```math
w_i=(v_i-b'_i)/p^{q_i}\bmod p^s .
```

In (3) the quantity $`((\gamma-1)v_i+c)/p^{e-s}\bmod p^s`$ is
an affine function of $`w_i`$. Indeed (4) holds on the entire coset,
so both $`(\gamma-1)b'_i+c`$ and $`(\gamma-1)p^{q_i}`$ are divisible
by $`p^{e-s}`$. For a forest edge the quantity is zero. Thus the
high equations on these supports take the form

```math
v_j-v_i=p^{e-s}d_{ij}(w_i,h_i,h_j)\pmod{p^e},               \tag{5}
```

where $`d_{ij}`$ is affine into $`C_s`$.

We justify using (5) inside the restricted row tables. For a
nonforest edge, the condition (4) at $`i`$ is equivalent on its
restricted row to $`v_j`$ being in the same fixed set modulo
$`p^{e-s}`$, by (3). Thus one may further restrict to this event
without changing either marginal. The marginal at $`j`$ obeys the
event because the distributions modulo $`p^{e-s}`$ are related by
$`\gamma v+c`$, and the marginal at $`i`$ is supported on fixed points.
This holds for every fixed $`Y`$. On this further restricted row
$`((\gamma-1)v_i+c)/p^{e-s}`$ is defined. Its reading need agree
with the affine function of $`w_i`$ only on the endpoint marginal,
where all the conditions (4) hold.

### Affine equations on digit windows

For the variables involved in high equations use the readings

```math
r_{i,a}=\left\lfloor v_i/p^{a-s}\right\rfloor\bmod p^s,
                    \qquad s\le a\le t_i ,
```

using standard representatives. Keep the low equations and replace
each high one by

```math
r_{j,a}-r_{i,a}=p^{e-a}d_{ij}(w_i,h_i,h_j)
                    \quad(s\le a\le e)\quad\text{in }C_s.       \tag{6}
```

The discarded low digits agree on the restricted row, since
$`v_j-v_i`$ vanishes modulo $`p^{e-s}`$. Hence the two sides of (6)
after separating the terms by position have equal distributions
in the criterion, by the preceding justification for (5).
At each nonisolated vertex impose also

```math
r_{i,a}=\left\lfloor b'_i/p^{a-s}\right\rfloor
                      +p^{q_i+s-a} w_i\pmod{p^s},
                  \qquad s\le a\le q_i+s.                      \tag{7}
```

These unary affine equations hold on all the indicated supports.
Take the readings as independent coordinates grouped at each
original variable. The criterion supplies a simultaneous solution.
For $`s=0`$ all the new groups are trivial and this is automatic.

### Lifting the prescribed digits

Prescribe $`v_i=b'_i+p^{q_i}w_i`$ through precision $`s+q_i`$ at every
nonisolated vertex using the solution just found. We claim the
forest equations (5) can be solved with these prescriptions. Their
right sides are now fixed. For any two vertices $`i,j`$ in one tree,
compare their prescriptions at precision

```math
a=\min(s+q_i,s+q_j,\text{minimum path weight}).
```

Their low $`a-s`$ digits agree. Indeed the original unary marginal
distributions on these digits agree along the path by its restricted
edge tables. The two ends each have all these digits forced by $`b'_i`$
and $`b'_j`$ respectively, so equality follows by mass one. The next
$`s`$ digits of their prescribed values are $`r_{i,a},r_{j,a}`$ by
(7). Telescope (6) at $`a`$, multiplying by $`p^{a-s}`$. Together
these checks say the prescriptions agree after adding the successive
forest differences of (5) modulo $`p^a`$.

This pairwise agreement suffices. Increase the precision one digit
at a time. At a given precision keep the forest edges whose weights
reach it, on the vertices whose $`t_i`$ reach it. In each remaining
tree, choose a root value at the new precision and transport along
the edges. If there is a prescribed vertex at this precision, use
one as root. All such prescriptions agree by the preceding check.
Otherwise choose any lift of the root's preceding value. The old
digits are preserved throughout.

For a nonforest edge of weight $`e`$, telescope (6) at $`a=e`$ around
its cycle and multiply by $`p^{e-s}`$. This gives exactly the
consistency of (5) modulo $`p^e`$, so the nonforest equation follows
from the forest ones. On the constructed labels (5) is indeed (3)
by the prescribed digits. The low equations hold by (7) at $`s`$.
Isolated vertices use their low coordinates, lifting if needed.
Undo the changes and recover the original $`x_i`$. This proves the
general upper bound.

## Level one for larger coefficient exponents

Assume $`1\le s<h<\infty`$, use $`C_h`$ weights, and put
$`N=2h-s+1`$. For $`j\le N`$ we construct centres $`\mu_j(m)\in C_j`$
for signed $`C_h`$-weights $`m`$ of mass one on $`C_j`$. They commute
with all affine maps between these groups. We also need the following
response to small shifts. If a coupling of $`m,m'`$ is supported on
pairs $`(x,x')`$ with $`x'\equiv x\bmod p^{(j-s)_+}`$, then

```math
\mu_j(m')-\mu_j(m)=\sum_{x,x'} \lambda(x,x')(x'-x)
                 \quad\text{in } C_j,                         \tag{8}
```

where $`\lambda`$ denotes the coupling. These weighted differences are
well defined since they are killed by $`p^s`$.

This suffices for (1) at $`t\le N`$. Use the centres $`\mu_t`$ at the
cyclic variables and ordinary means in $`B`$. The expressions
$`a_i x_i`$ and $`d-a_j x_j`$ have the row coupling with differences
$`p^{t-s}g(h_i,h_j)`$. By (8) and affine naturality this is (1)
for our chosen values.

### Reference means

For any mass-one distribution $`\rho`$ on a finite set, choose lifts
$`\widetilde\rho`$ to the $`p`$-adic integers, of sum one, equivariantly
under permutations and giving zero to entries equal to zero. For
example, divide the standard nonnegative representatives by their
total, a $`p`$-adic unit. This also commutes with extension by zero.

For $`j`$ put $`d=(j-s)_+`$ and let $`\rho`$ be the reduction of $`m`$ to
the lower residues $`C_d`$, meaning pushforward on labels. Define

```math
B_j(m)=
 \sum_{z\in C_d}\widetilde\rho(z)\widehat z+
 \sum_{x\in C_j}m(x)(x-\widehat{x\bmod p^d})
                        \quad\text{in }C_j .                  \tag{9}
```

Here $`\widehat z`$ is any choice of representatives, and the second
sum is well defined since its differences are killed by $`p^s`$.
The answer is independent of those representatives. Indeed their
changes are multiples of $`p^d`$ and $`\widetilde\rho`$ reduces to
$`\rho`$ modulo $`p^h`$.

These means commute with affine isomorphisms and inclusions
$`C_a\to C_j`$ given by multiplication by $`p^{j-a}`$. For an
isomorphism take the images of the representatives. For an inclusion,
the labels on the lower residues are also embedded if $`a\ge s`$,
and form just one residue if $`a<s`$. In either case use the scaled
representatives on this image. The means satisfy (8) since $`\rho`$
is unchanged there. Modulo $`p^{\min(j,h)}`$ they are the ordinary
linear means.

### Correcting quotient maps

We seek

```math
\mu_j(m)=B_j(m)+E_j(\rho),\qquad
                  E_j(\rho)\in p^h C_j .
```

Since the correction depends only on $`\rho`$, (8) will persist.
The correction is to transform by the linear part of affine
isomorphisms and inclusions. For $`j\le h`$ use zero correction.
For $`j>h`$ write $`\pi`$ for one-step reduction on cyclic labels at
either precision, and also on their weights by pushforward. We need

```math
E_j(\rho)\bmod p^{j-1}=A_j(\rho),\qquad
 A_j(\rho)=E_{j-1}(\pi\rho)+D_j(\rho),                       \tag{10}
```

where $`D_j=B_{j-1}(\pi m)-\pi B_j(m)`$. In $`C_{j-1}`$ one has

```math
D_j(\rho)=
 \sum_{z\in C_{d-1}}
 \left(\widetilde{\pi\rho}(z)-
          \sum_{y\in C_d:\,\pi y=z}\widetilde\rho(y)\right)\widehat z.
                                                                    \tag{11}
```

Indeed subtract (9) in the two precisions. The difference between
representatives of $`y`$ and of $`\pi y`$ is a multiple of $`p^{d-1}`$,
so its product with the lifted mass only needs the mass modulo
$`p^s`$, already supplied by $`\rho`$. This proves (11). In particular
$`A_j`$ depends only on $`\rho`$ and belongs to $`p^h C_{j-1}`$.
It transforms by the linear part under affine automorphisms by (9)
and induction. Any choice of lift of that linear part works, since
$`p^d`$ annihilates $`p^h C_j`$.

We maintain a stronger property. If an affine stabilizer of $`\rho`$
on $`C_d`$ has linear part $`u`$ with $`k=v_p(u-1)<d`$, then

```math
E_j(\rho)\in p^{N-k} C_j .             \tag{12}
```

For $`j\le h`$ this is immediate. We now give the inductive choices.

If the support of $`\rho`$ has a proper coset hull, identify that
coset with $`C_{d-b}`$ by $`z\mapsto a+p^b z`$, with $`1\le b\le d`$,
and denote the pulled-back distribution by $`\rho'`$. Use
$`E_j(\rho)=p^b E_{j-b}(\rho')`$. This prescription is independent
of the origin and transforms as required by induction. It obeys
(10). To check this, lift $`\rho`$ to any $`m`$ supported in the
corresponding coset at precision $`j`$, possible since (10) depends
only on $`\rho`$. Then reduce by one digit on this smaller cyclic
group and use naturality under inclusion in (9) and at the previous
stage. This works even if the support hull shrinks further after
projection, since the very prescription respects any inclusion
by composition. For (12) the stabilizer on the smaller group has
the same valuation if $`k<d-b`$, so use induction. If $`k\ge d-b`$,
then $`h+b\ge N-k`$ since $`j\ge h+1`$, proving the bound directly.

Suppose now the support coset is all of $`C_d`$. We check that
$`A_j(\rho)`$ satisfies (12) modulo $`p^{j-1}`$. At $`j=h+1`$ it is zero.
For $`j\ge h+2`$ fix any affine stabilizer with $`k=v_p(u-1)<d`$.
If $`k=0`$, equivariance already gives $`A_j=u A_j`$, forcing
$`A_j=0`$. If $`k>0`$, that affine permutation has $`p`$-power order.
Indeed both its multiplier and the group of translations have
$`p`$-power order. It fixes a support label by mass one modulo $`p`$.
Translate that label to zero, so the stabilizer element acts by
multiplication by $`u`$.

In (11) the parenthesized coefficients are constant on the $`u`$-orbits
of $`C_{d-1}`$ and divisible by $`p^h`$. The sum of representatives
over each orbit is divisible by $`p^{d-1-k}`$, since multiplication
by $`u`$ fixes the sum modulo $`p^{d-1}`$. Thus $`D_j`$ is divisible by
$`p^{h+d-1-k}`$, which suffices since

```math
h+d-1=h+j-s-1\ge 2h-s+1=N .
```

If $`k<d-1`$, the term $`E_{j-1}(\pi\rho)`$ has the bound by induction.
If $`k=d-1`$, its divisibility by $`p^h`$ suffices by the same inequality.
This proves the claim about $`A_j`$.

For each affine orbit of full-hull distributions, choose a
representative. Lift its $`A_j`$ by zero if zero, otherwise by any
lift in $`p^h C_j`$. Every required divisibility in (12) persists,
since for nonzero $`A_j`$ the required exponent is less than $`j-1`$.
Hence this lift is fixed under multiplication by every linear part
of its stabilizer, as $`j\le N`$. A multiplier equal to one on $`C_d`$
also fixes it since it belongs to $`p^h C_j`$. Transporting these
choices gives the desired equivariance. This completes (10) and
(12), with the inclusion rule above. All affine maps between
cyclic groups factor into the reductions, inclusions and affine
isomorphisms checked here. The centres are proved.

## Additional unary equations

We record a strengthening for [coprime actions](binary-hall.md).
Assume $`A`$ is a $`p`$-group, $`s\ge1`$, $`h>0`$, $`l=\min(s,h)`$
and $`D=p^{s-l}`$. In addition to the original rows, called strong
rows, allow **weak equations**. Each requires an affine reading
of one variable in a cyclic $`p`$-group to vanish. For such an
equation, instead of a row vertex ask that the reading distribution
be concentrated at zero against up to $`m`$ other slots. This means
that with labels on any list of up to $`m`$ vertices fixed, the
distribution of that reading from one more slot has zero weight
outside zero, without normalizing. Repetitions are allowed. The
same property holds after the coefficient reduction to $`C_l`$.
A simultaneous solution exists in either case below.

1. The strong rows have level $`D+1`$ tables and $`m=D-1`$.
2. The strong rows have level $`D`$ tables, $`D\ge2`$, $`t\le s+1`$,
   $`m=D-2`$, and all weak targets have order less than $`p^s`$.

In the first case we can take all weak targets to be subgroups
of $`C_t`$. Indeed the image of an affine map contains zero by
the assumed support with mass one, and is thus a subgroup of
exponent dividing $`p^t`$.

### With an extra level

Apply the reachability, forest normalization and cycle restrictions
of the [general upper bound](#the-general-upper-bound) to strong
equations alone. We modify the final affine equations and digit prescriptions.
A weak equation in $`C_t`$ has the form

```math
a_i x_i+p^{t-s} g(h_i)=d .
```

Put $`e=\max(s,e_i-\alpha_i)`$ as there. On the indicated supports,
substitution of $`x_i=b_i+p^{\alpha_i}v_i`$ gives a left side congruent to $`a_i b_i`$
modulo $`p^{t-e}`$. By the distribution assertion at the empty
tester, $`d`$ has the same congruence. The assertion against all
the indicated testers therefore persists after subtracting
the constants, dividing by $`p^{t-e}`$ and making the forest
normalizations, since these substitutions hold on the nonzero
endpoint entries with those testers.

If $`e=s`$, include this low affine equation directly. If $`e>s`$,
unit normalization gives

```math
v_i+p^{e-s}\widehat g(h_i)=c\quad\text{in }C_e .
```

Include all the affine window equations

```math
r_{i,a}+p^{e-a}\widehat g(h_i)
       = \left\lfloor c/p^{a-s}\right\rfloor\pmod {p^s},
              \qquad s\le a\le e .
```

The left side on the readings is the corresponding window of the
whole left side of the weak equation, since its second term before
taking the window is a multiple of $`p^{e-s}`$. Thus the required
distribution identities hold, even without pointwise restrictions
on the low digits of $`v_i`$. If $`i`$ was isolated from strong high
rows but has such a high weak equation, give it windows as well,
using $`q_i=0,b'_i=0`$ in (7). This is possible
since $`t_i\ge e>s`$.

Apply the affine readings criterion to the enlarged list. After
choosing its solution, prescribe $`v_i`$ also through precision $`e`$
as $`c-p^{e-s}\widehat g(h_i)`$ for each such high weak equation.
These prescriptions satisfy exactly the comparison used for the
original prescriptions in the forest lifting proof. Namely for any
two prescriptions compare at the minimum precision $`a`$ of the two
prescriptions and all intervening forest weights, allowing two
prescriptions at one vertex. The low $`a-s`$ digits of both
prescriptions are fixed and agree. For weak prescriptions these
digits are fixed on the unary **distribution** by the weak
equality, and the distribution transports along the forest,
just as for the original prescriptions. The next $`s`$ digits
are the chosen $`r_{i,a}`$ by the extra window equations or the
original (7), so telescope the forest equations (6) there.
Thus we can lift all prescriptions. The cycle and low-row
arguments are unchanged.

### With smaller targets

Here $`l=h<s`$. If $`t=s`$, keep
all equations as affine equations in $`C_s`$. If $`t=s+1`$, apply the
one-digit-gap argument to strong rows. The weak
equations in $`C_{s+1}`$ have all coefficients and constants divisible
by $`p^2`$ when viewed as contributions to $`C_{s+1}`$.
Substitute $`x_i=b_i+\tau(u_i)+p z_i`$ and divide by $`p`$. This gives
a single weak affine equation on $`w_i,z_i,h_i`$ in $`C_s`$, since no
extra Teichmüller scaling equality is needed at coefficients
divisible by $`p`$. At lifting, any choice of lifts of $`w_i`$ thus
still works for these equations. In either case the weak discrepancies
in $`C_s`$ are multiples of $`p`$, with distribution concentrated
at zero against $`D-2`$ slots. The strong equations have comparison
of distributions against $`D-1`$ slots.

If the enlarged affine system is inconsistent, take a linear
combination of its discrepancies equal to $`c=p^{s-1}`$
as in the affine readings criterion, scaling any nonzero constant
and absorbing coefficients into the equations. Write $`S`$ for the sum
of its strong discrepancies and $`W`$ for the sum of the weak ones.
With the same character
$`\chi(v)=(1+X)^v`$ in $`C_h[X]/(X^{D+1})`$, that criterion's
telescoping proof gives $`\langle\chi(S)\rangle=1`$ by pairing
with the tables. Now expand $`\chi(-W)`$ as a product of the
factors $`1+(\chi(-W_j)-1)`$ for individual weak discrepancies.
Each term using from one to $`D-1`$ differences pairs to zero, since
any one of its factors has expectation zero against $`D-2`$ other
slots. This applies also with repeated variables. The remaining
nonconstant terms require $`D`$ factors each at degree one. We show
that the sum of these degree-$`D`$ terms pairs to zero as well.

Each $`W_i`$ is a multiple of $`p`$. Write $`Z_i`$ for
the standard representative of $`W_i`$ divided by $`p`$, an integer
function of that one weak reading. For each $`(D-1)`$-element
subset $`J`$ of the weak equation indices, pair $`S+W=c`$ with
$`\prod_{j\in J} Z_j`$ modulo $`p^h`$. The strong discrepancy terms
vanish by the strong distribution property against $`D-1`$ slots.
The constant vanishes since $`s-1\ge h`$. The terms with $`W_i`$ for
$`i\in J`$ vanish by the weak property, testing the single function
$`W_i Z_i`$ against $`D-2`$ other slots. Thus summing the equalities
over $`J`$ gives

```math
D p\sum_{|I|=D}\left\langle\prod_{i\in I}Z_i\right\rangle
                          =0\pmod {p^h}.
```

The degree-$`D`$ sum in question uses the multiplier $`(-p)^D`$ instead
of $`Dp`$. Since $`D`$ is a power of $`p`$ and $`1+v_p(D)\le D`$, the
first multiplier is divisible by the second. Consequently
$`\langle\chi(-W)\rangle=1`$. But $`\chi(S)=\chi(c)\chi(-W)`$ gives
$`1=\chi(c)`$, impossible.

## Unit-prime obstructions

If $`p`$ is a unit and $`s=0`$, level one misses an inconsistent cycle
of translations on $`C_1`$, using uniform weights there and on the
graphs. This gives the lower bound two. If $`s\ge1`$, at any proposed
level use the star example below over $`C_1`$ with inconsistent totals,
taking the graph sufficiently large. The uniform witnesses over
$`\mathbb Z[1/p]`$ give false acceptance, so no finite level suffices.

## Lower data on stars

Suppose $`1\le h\le s`$ and put $`D=p^{s-h}`$. Use the complete
bipartite star instance of the [binary width lower bound](binary-abelian.md#lower-bound)
over $`C_s`$. Each vertex has a prescribed sum of incident edge values, and the
left-minus-right total is $`p^{s-1}`$, so no labeling is possible.
A star is a full incident list obeying its sum. On sets of observed
stars require agreement on shared edges. Use equally large sides
of the graph, much larger than $`D`$.

Encode each star with pairs in $`C_s^2`$ as there,
using the two entries of a pair for a running sum and the next edge.
Use separate variables $`B_0,B_1\in C_s`$ for the values of each edge
at its two ends, requiring them by binary projections within their
own stars. All these groups embed in $`A`$, using unary memberships.
First impose $`B_0=B_1`$ directly. Later these equalities will be
replaced by homogeneous gadgets having canonical solutions for equal
values. All rows have arity at most two.

Over $`\mathbb Z[1/p]`$ use uniform tables on legal observations of
at most $`D+1`$ stars. They are nonempty cosets in products of $`C_s`$,
and restrict surjectively by correcting a newly added star at a
fresh neighbor. Hence all fibers have equal size, a power of $`p`$.
Reading each within-star variable and row at its star and the
remaining equality or gadget vertices canonically at either endpoint
gives saturated data through $`D`$. To switch endpoints in one slot
uses at most $`D+1`$ stars, where the readings agree. This argument
works at any fixed level if the graph is large enough.

### Modular tables

We need ordinary compatible $`C_h`$-tables through $`D`$ legal stars.
When $`h>1`$ we also require that **after reduction modulo $`p^{h-1}`$**,
one can switch endpoints in a single edge reading in the presence
of any $`D-1`$ other star observations. Here are the details.

Use the rectangular design of the
[higher-arity proof](abelian-width.md#the-lower-bound-and-its-design-input)
with sides
$`2D+p^{s-1},2D`$, starting from the square of the larger size and
deleting $`p^{s-1}`$ rows. Set the charges at the design vertices
to one and elsewhere to zero. The same integer coefficients give
the design extension identities through degree $`D-1`$ modulo $`p^h`$,
and when $`h>1`$ through degree $`D`$ modulo $`p^{h-1}`$. Indeed the
omitted-row bound in that proof has at least $`2D`$ retained rows.
For $`1\le a<D`$ the relevant binomial coefficients
$`\binom{p^{s-1}}a`$ have valuation $`s-1-v_p(a)\ge h`$ and at $`a=D`$
valuation $`h-1`$. Degree zero uses only the empty matching.

Through $`D-1`$ stars over $`C_h`$ use the matching tables of
the [binary width proof](binary-abelian.md#lower-bound) for the empty pin.
Cover all observed design
vertices by a partial matching, taking each selected edge to meet
an observed star, and set the corresponding edge values to one
and all others to zero. Give the matching its design weight.
For $`h>1`$ use the same rule through $`D`$ over $`C_{h-1}`$. These
tables are compatible in their respective ranges and agree under
coefficient reduction on the overlap. Within a range the two
endpoints give identical distributions on their shared edge in the
presence of one fewer other observations. Indeed each prescribed
observation is read by products of matching edge indicators and their
complements. A monomial specifying nonconflicting edges has the
design weight of that matching, independently of the cover, by the
extension identities as in the same proof.

Extend the $`C_h`$-tables to $`D`$ stars as in that proof.
We recall the slight adjustment to prescribe their reductions.
For each top context first lift the $`C_{h-1}`$-table arbitrarily
on the legal tuples when $`h>1`$, or use zero as the trial table for
$`h=1`$. Its facet discrepancies from the prescribed $`C_h`$-tables
are divisible by $`p^{h-1}`$. Divide by this power to obtain
$`\mathbb F_p`$-tables. These satisfy the component-sum condition of the
[two-facet criterion](prime-facets.md#completing-facets-in-a-maltsev-relation).
Indeed the prescribed facets agree on the sums at
each fixed stem of $`D-2`$ other stars and each value of the shared
edge if the two additional stars are opposite, by the edge assertion
above. For stars on the same side equality of total mass at that
stem suffices. These are exactly the components, since the two
stars can vary independently after fixing any shared edge and the
stem. The trial table's facets also have the component-sum property.
Complete the divided differences over $`\mathbb F_p`$ by the two-facet
criterion on the legal affine relation, and add the correction
multiplied by $`p^{h-1}`$. For $`D=1`$ only the total mass needs to
be corrected. This proves both claims about the ordinary tables.

For $`D>1`$ the direct equalities now give saturated data through
$`D-1`$. Each equality row reads one endpoint, and changing to the
other within a list uses at most $`D`$ stars where the values agree.
All arrow and coordinate laws follow. This proves the lower bound
$`D`$, automatic at $`D=1`$.

## A binary equality gadget

Let $`k\ge1`$ with $`t\ge s+2k`$. Use the subgroup $`C_{s+2k}\oplus C_s`$
of $`A`$. Besides two external variables $`B_0,B_1\in C_s`$, take
$`X\in C_{s+2k}`$, $`Z\in C_{s+k}`$ pinned to zero, and
$`Y_l=(a_l,b_l)\in C_{s+2k}\oplus C_s`$ for $`l=0,1`$. Impose
the binary rows

```math
\begin{gathered}
a_l=X,\qquad b_l=B_l,\qquad
 a_0-p^k b_0=Z\pmod{p^{s+k}},\\
 a_1+p^{2k} b_1=(1+p^k)X\pmod{p^{s+2k}}.
\end{gathered} \tag{13}
```

These are separate subgroup constraints. One can use an equality
copy of $`X`$ to give the last row and $`a_1=X`$ different scopes.
Every solution has $`B_0=B_1`$. For each $`u\in C_s`$ choose a
canonical solution at $`B_0=B_1=u`$ using $`X=p^k\widehat u`$ for
a representative of $`u`$. Let $`P(u)`$ be its level-one point
tables at all gadget vertices, including tuple vertices.

For level-one signed data over $`C_a`$ with $`a\ge k`$, use labels
$`*`$ and $`j=0,\ldots,p^a-1`$ each of weight one, of total weight one
in $`C_a`$. At $`*`$ take zero values and at $`j`$ take

```math
\begin{aligned}
 X&=1+p^k j,& a_0&=X,& b_0&=j,\\
 a_1&=1+p^k((j+1)\bmod p^a),&
 b_1&=j+p^{a-k}\mathbf1_{\{j=p^a-1\}} .
 \end{aligned}
```

Use these distributions on the variables, with $`B_l`$ reading
$`b_l`$. The row to $`Z`$ uses actual residue $`a_0-p^k b_0`$,
whose distribution is $`\delta_0`$ since its $`p^a`$ copies of one
cancel. The row $`a_1=X`$ uses the common distribution of its
two sides. The last row in (13) uses the joint assignment on the
displayed labels, since the wrap in $`a_1`$ is corrected by the
last summand in $`b_1`$. Thus every row separately gives the
required marginals on all variables. Write $`M`$ for this signed
system. Its endpoint distributions $`m_0,m_1`$ satisfy

```math
m_1-m_0=\delta_{p^a-1+p^{a-k}}-\delta_{p^a-1}
                         \qquad\text{on }C_s .
```

Translate all the labels in this system by a solution of the
homogeneous gadget with both endpoints $`u-(p^a-1)`$. Subtract the
linear combination of the $`P(v)`$ with coefficients the translated
left marginal at $`v`$. The result $`N_u`$ has mass zero and endpoint
marginals $`0,\delta_{u+p^{a-k}}-\delta_u`$, retaining all arrow laws.

### Failure of level one for larger coefficients

Suppose $`h>s\ge1`$ is finite and $`t\ge 2h-s+2`$. Take $`a=h`$,
$`k=h-s+1`$. Pin $`B_0=u`$, $`B_1=u+p^{s-1}`$, making the gadget
inconsistent. Yet $`P(u)+N_u`$ has these point marginals over $`C_h`$.

Over $`\mathbb Z[1/p]`$ use the uniform distribution on
$`X\equiv p^k u\bmod p^{s+k}`$, taking $`b_l=B_l`$ at the pinned
values and $`a_l`$ distributed as $`X`$. The last row assigns
$`a_1=(1+p^k)X-p^{2k} B_1`$, which preserves the stated uniform
distribution since $`p^{2k}(B_1-u)=0\bmod p^{s+k}`$. All rows
separately have the indicated marginals. This proves the required
lower bound two over $`R`$ by the coefficient combination.

### Passing from ordinary width D to saturated level D

Assume $`1\le h\le s`$ and $`t\ge s+2`$. Use $`k=a=1`$ in the gadget
construction, initially over $`\mathbb F_p`$. For $`y\in C_s`$ put

```math
U(y)=\sum_{0\le u<\widehat y}N_u
```

with the usual representative. Thus $`U(y)`$ has zero mass and
endpoint marginals $`0,\delta_y-\delta_0`$. Lift the individual tables
of $`U(y)`$ to $`C_h`$ arbitrarily with mass zero at each vertex.
Use the exact indicated lifts on the endpoints. Write $`\widetilde U`$
for these lifts. For endpoints $`x,y`$ assign the tables

```math
Q(x,y)=P(x)+\widetilde U(y)-\widetilde U(x).
```

They have mass one at each vertex, with endpoint weights
$`\delta_x,\delta_y`$. Every entry is a sum of functions of the two
endpoints separately. They satisfy the arrow laws modulo $`p`$, and
on the diagonal they are precisely the canonical point systems.
Consequently the error in any arrow law, at any label, has the form

```math
p(f(x)-f(y)).
```

Indeed it is a sum of unary functions, vanishes on the diagonal
and is divisible by $`p`$ pointwise. Subtract the value of one unary
function at zero before dividing.

Use an independent gadget at every edge of the star construction
in place of the direct equality. On the product of all separate
star alphabets, with no shared-edge equalities imposed, use point
systems on the within-star data and $`Q(x,y)`$ on each gadget at its
two endpoint readings. The assignments agree at the interfaces.
For a list of at most $`D`$ vertices and specified labels, take the
product of their local weights. Expand it and pair with the ordinary
$`C_h`$-star tables constructed above. Each term uses at most $`D`$
stars, so the cylinder basis gives a well-defined answer.
Selection, permutation and normalization follow pointwise.
For an arrow error, expand the other at most $`D-1`$ slots into
terms reading at most $`D-1`$ other stars. Each $`p(f(x)-f(y))`$
pairs to zero with that tester. For $`h=1`$ it is identically zero.
For $`h>1`$ this is exactly the extra edge agreement modulo $`p^{h-1}`$.

For duplication, compare two slots at the same vertex with a
single slot there. Expand the other at most $`D-2`$ slots, each
reading one star per term. For a within-star vertex include its
own star. For a gadget vertex include **both** its endpoint stars.
In either case the resulting set has size at most $`D`$. The star
table there obeys all shared-edge equalities, so the two endpoints
agree on its support. Hence the local weights at the repeated
vertex are point weights there, since $`Q(x,x)=P(x)`$. Multiplying
two such weights gives zero for different labels and the single
weight for the same label. This proves duplication, vacuous for
$`D=1`$.

We obtain full saturated level $`D`$ acceptance, also over $`R`$ by
the uniform system and coefficient combination. Every genuine
solution still requires the forbidden shared-edge equalities by
(13). This proves the lower bound $`D+1`$ and completes the theorem.
