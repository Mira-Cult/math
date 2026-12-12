# A class bound for integer affine consistency on nilpotent groups

**Theorem.** Give each variable its own finite group of nilpotence
class at most $`c\ge1`$. Each constraint table may be an arbitrary
coset of a subgroup of the product of the groups at its argument
positions. **Full saturated integer affine level $`c`$ decides
satisfiability**, independently of group orders and relation arities.

With maximum arity at most $`r\ge1`$, even a single normalized system of
compatible integer tables supported on locally legal assignments
through width $`rc`$ suffices. In particular this is a sufficient
[cohomological width](fixed-point.md).

This answers the class-bound question of
[Gkantzounis, §8 and Appendix X](../references.md#gk), extending
the degree-two word construction there. In that paper's notation,
$`\lambda_{\mathbb Z}(G,r)\le c`$ for the full language of cosets
over a class-$`c`$ group, by the fixed-template criterion
[Barto–Hadek–Zhuk, Corollary 6.12](../references.md#bhz).
We distinguish this saturated level from width on original variables.

The class bound is [sharp at class three](class-three.md) even with
only unary and binary relations.

## Sharper prime-specific bounds

For $`u\ge1`$ write $`[u]_p=p^{\lfloor\log_p u\rfloor}`$. For a fixed prime
$`p`$, take the product $`G`$ of the Sylow $`p`$-subgroups of all variable
groups. Omit trivial products. Write $`C`$ for its nilpotence class,
$`\gamma_1(G)=G`$, $`\gamma_{i+1}(G)=[\gamma_i(G),G]`$ and
$`e_i=\log_p\exp\gamma_i(G)`$ for $`1\le i\le C`$. The following levels
suffice for the Sylow component.

* Integer tables suffice at level $`[C]_p`$.
* Tables over $`\mathbb F_p`$ suffice at level
  $`[\max_{1\le i\le C} i p^{e_i-1}]_p`$.

For example, the dihedral group of order sixteen has class three, so
integer level two suffices. It contains the order-eight dihedral group
as a subgroup, giving the matching lower bound for the full language
at arity bound $`r\ge4`$ by [Gkantzounis, Theorem 3.11](../references.md#gk).
One can impose subgroup membership by a unary relation and use the
same constraints inside the subgroup, pushing the obstructing
saturated tables forward along inclusion.

Take the maximum over primes for a common level, using separate field
tables in the second assertion. Indeed a finite nilpotent group
splits as the product of its Sylow subgroups. Each subgroup splits
along the same coordinates, since each component of any one element
is obtained by powering using the Chinese remainder theorem. The same
holds for cosets by translation. Project all tables and constraints to
one prime at a time, then combine the solutions. In the rest of the
proof all groups are $`p`$-groups.

We work with Magnus expansions of group words. At each degree $`j`$ we
correct the word without disturbing earlier degrees. The main issue
is integrality. A product of lower coefficients involves shuffles
in which blocks can merge. We construct a triangular change of
coordinates so the lower-degree corrections can always be expressed
using lists of blocks of one size at a time. This lets degree $`j`$
use only $`[\lfloor D/j\rfloor]_p`$ vertices per argument for a target
degree $`D`$.

## From tables to a functional

Use the label-cover diagram of [Gkantzounis, §2](../references.md#gk). It has a vertex for each
variable, with its group as domain, and a vertex for each constraint
occurrence, with its full tuple table as domain. Each occurrence position
gives an arrow $`\alpha:D_y\to D_x`$ from the tuple domain to the variable
domain. Empty domains reject. Nullary constraints are immediate. No
distinctness assumption on the variables of a tuple is needed.

We use the following consequences of a full saturated level-$`L`$ solution over
the given ring.
For lists of at most $`L`$ vertices there are mass-one signed tables
on the product domains. These commute by pushforward with coordinate
selection, permutation, duplication and the application of arrows in
any one slot. Equivalently, use the ordered length-$`L`$ tables with the
product-arrow and coordinate-map laws of
[Barto–Hadek–Zhuk, Definition 3.1](../references.md#bhz). Shorter nonempty lists
are obtained by padding and projecting. Coordinates of repeated vertices
agree on the support because copying one over the other fixes the table,
and the coordinate laws give independence of padding and permutation.
These implications also appear at the start of the proof of
Gkantzounis Lemma 3.2. Give the empty list mass one.

Given compatible mass-one tables on locally legal assignments
at raw width $`rL`$, assign to a list the pushforward of the table on the
union of the original scopes, counting a variable vertex as a singleton.
Every tuple read this way is legal by raw support, and restrictions yield
the required laws. A surviving cohomological fixed point at any such width
supplies a raw family by taking the empty pin, extending by zeros and
forgetting larger contexts. A global solution supplies point masses for
all tests.

For the integer assertion put $`f=e_1`$ and for the field assertion put
$`f=1`$. Define

```math
D=\max_{1\le i\le C} i p^{\max(0,e_i-f)},\qquad
 t_j=[\lfloor D/j\rfloor]_p\ (1\le j\le D),\qquad L=t_1.
```

These are exactly the claimed levels. Write $`S`$ for the given table
ring ($`\mathbb Z`$ or $`\mathbb F_p`$) and $`R=\mathbb Z/p^f\mathbb Z`$ for
the ring in which the word corrections will be made.

Write $`\Omega=\prod_x D_x`$ over **all** diagram vertices, including
occurrences. Its members are unrestricted assignments, generally violating
the arrows. For $`t\ge0`$ let $`A_t\subseteq S^\Omega`$ be the
span of functions of at most $`t`$ vertices. Choose a base value in each
domain. The constant $`1`$ and the non-base point indicators form a
basis in each coordinate. Their tensor products give a
basis of $`S^\Omega`$ in which $`A_t`$ is the span of the elements with
at most $`t`$ nonconstant factors. Thus $`A_t`$ is a direct summand and
$`A_u A_v\subseteq A_{u+v}`$ for pointwise multiplication.
The tables define an $`S`$-linear functional $`m`$ on $`A_L`$ by integration
on the indicated coordinates. Indeed they agree on basis elements by the
marginal laws, and expansion in the basis recovers integration on any
allowed list. In particular $`m(1)=1`$.

For $`1\le t\le L`$ let $`I_t\subseteq A_t`$ be the span in $`A_t`$ of

```math
(h(\omega_x)-h(\alpha(\omega_y)))\,g(\omega),
  \qquad \alpha:D_y\to D_x,\quad h:D_x\to S,\quad g\in A_{t-1}.
```

Over $`\mathbb Z`$ also saturate this span, including any element having a
nonzero integer multiple in it. The product-arrow laws with the other slots
held fixed give $`m(I_t)=0`$, also after integer saturation since $`\mathbb Z`$
is torsion-free. We have

```math
I_t\subseteq I_{t+1},\qquad I_t A_u\subseteq I_{t+u}
```

when the indices are in range. Since $`A_t/I_t`$ is finite free and
$`m(1)=1`$, there is a projection $`P_t`$ on $`A_t`$ with kernel
$`I_t`$ and $`P_t(1)=1`$. Indeed the class of $`1`$ splits off via $`m`$, so
take a basis including that class and lift it, using $`1`$ itself.
No compatibility among the projections for different $`t`$ is needed.

Extend $`m`$ linearly to $`S^\Omega`$ using the stated basis.
Reduce the functional, projections and modules to $`R`$ in the
integer case. We keep the same notation, using the images for $`I_t`$.
Since the projections split, they still have kernel $`I_t`$, and the
product rule persists.

## Words and ordinary shuffles

Use the free group on symbols $`g_\omega`$, $`\omega\in\Omega`$.
Its Magnus expansion maps $`g_\omega`$ to $`1+X_\omega`$ in
noncommuting formal power series. For a word $`W`$ write $`F_j`$ for its
degree-$`j`$ tensor evaluated on $`j`$ functions on $`\Omega`$. Thus

```math
F_j(f_1,\ldots,f_j)=\sum_{\omega_1,\ldots,\omega_j}
 [X_{\omega_1}\cdots X_{\omega_j}]\operatorname{Mag}(W)
 \prod_{i=1}^j f_i(\omega_i).
```

Read coefficients either integrally or after reduction to $`R`$.
The coproduct sending $`1+X`$ to $`(1+X)\otimes(1+X)`$ for each letter
makes every word group-like. Consequently the product of two
coefficients $`F_a,F_b`$ is a sum of terms evaluated on interleavings
of their argument lists. One can consume the next entry from either
list, or both simultaneously, the latter contributing their pointwise
product as one argument. This is the quasi-shuffle identity used below.
It follows by expanding the three terms of the coproduct on $`X`$.

For ordinary words (ordered lists of letters) write $`u\mathbin{\mathrm{sh}} v`$
for the sum
of all interleavings preserving order in each list, counted with
multiplicity. We need two elementary facts over $`\mathbb Z`$.

Take the free module on words in a finite alphabet, with this product.
In a prescribed multidegree $`\lambda`$ (one count for each letter), let
$`S_\lambda`$ denote the span of ordinary shuffles of two nonempty words.

1. On words with **distinct** letters, the relations between the
   generators $`u\mathbin{\mathrm{sh}} v`$ of this submodule are generated by
   bilinearity, swapping the factors and the associativity relations
   $`(u\mathbin{\mathrm{sh}} v)\mathbin{\mathrm{sh}} w=u\mathbin{\mathrm{sh}}(v\mathbin{\mathrm{sh}} w)`$.
2. For arbitrary counts, a homomorphism $`S_\lambda\to\mathbb Z`$
   extends to a functional on all words of multidegree $`\lambda`$
   provided its value on $`u^{\mathrm{sh}\,p}`$ is divisible by $`p`$ for
   every prime $`p`$ and every nonempty word $`u`$ of multidegree
   $`\lambda/p`$ when these counts are integral.

Here is a proof. On the ordinary tensor algebra on the dual alphabet
take the coproduct with primitive letters, dual to shuffle. Choose a
multihomogeneous integral basis $`(b_i)`$ of the Lie subring generated by
the letters. The ordered products $`\prod_i b_i^{a_i}`$ form an integral
basis of the tensor algebra. Indeed reordering by swapping adjacent
factors and adding their bracket gives spanning by induction on the
number of factors and then the inversions. For independence in a
relation with maximal number $`d`$ of factors, take the $`d`$-fold
coproduct and project to the part of positive degree in every slot.
Only the $`d`$-factor products contribute. Their images are distinct
symmetrizations of basis tensors, linearly independent over $`\mathbb Q`$
since the multisets differ. The degree-zero case is immediate.

Thus the dual shuffle algebra has basis $`z_a`$ with

```math
z_a\mathbin{\mathrm{sh}} z_b=\prod_i\binom{a_i+b_i}{a_i}\ z_{a+b}.
```

For distinct letters no Lie basis element can repeat in a product,
and every coefficient here is $`1`$. All bipartitions of a given set
of two or more factors are connected by swaps and associativity
moves. Indeed one can first separate out a chosen factor as a
singleton by one such move, swapping sides if needed. This proves 1.

In general $`S_\lambda`$ is diagonal in this basis, with a generator
$`z_a`$ whenever $`a`$ has at least two distinct indices in its support.
A single index with multiplicity $`k\ge2`$ gives instead the gcd of
$`\binom{k}{i}`$ for $`0<i<k`$. This gcd is $`1`$ except when $`k`$ is a
prime power $`p^h`$, when it is $`p`$. Indeed reduction of $`(1+X)^k`$
modulo $`p`$ via base-$`p`$ digits shows when all intermediate coefficients
vanish, and the coefficient at $`i=p^{h-1}`$ has valuation exactly one
by $`\binom{k}{i}=(k/i)\binom{k-1}{i-1}`$. At $`k=p^h`$, the $`p`$-fold
shuffle of the dual basis element of multiplicity $`p^{h-1}`$ at this one index
is the dual basis element of multiplicity $`p^h`$ times
$`(p^h)!/((p^{h-1})!)^p`$, of valuation one by counting factors of $`p`$.
The divisibility test on individual words also holds on any integral
linear combination of words of their common multidegree, by the
multinomial theorem, since mixed terms are $`p`$ times elements of the
shuffle submodule. Hence the functional takes a value divisible by
$`p`$ on $`p z_a`$ in each exceptional case. Extend freely on the
basis elements not involved. This proves 2.

The same proof works over the localization $`\mathcal O=\mathbb Z_{(p)}`$
with only the divisibility test for $`p`$, since every other prime is
a unit. We use this for constructing the change of coordinates.

**Leading terms of group words.** A tensor is primitive for the
ordinary coproduct with primitive letters precisely when it kills
shuffles of two nonempty lists. The same basis computation shows
that the homogeneous primitives over the integers are the Lie
elements. Each integral Lie element of degree $`j`$ is realized by a
group word in $`\gamma_j`$ with zero positive coefficients in lower
degrees and that degree-$`j`$ term. Indeed letters, products, inverses
and commutators realize generators, sums, negatives and brackets.
For commutators, the first possible term of
$`UVU^{-1}V^{-1}-1=(UV-VU)U^{-1}V^{-1}`$ in the expansion is the
bracket of the first terms. We use the usual lower central series
estimate $`[\gamma_a,\gamma_b]\subseteq\gamma_{a+b}`$.

Over $`R`$ the ordinary primitives additionally allow terms
$`p^{f-1}B^{p^a}`$ with $`a\ge1`$ and $`B`$ a single integral Lie basis
element, by the same gcd calculation on the dual basis. These too
are realized as leading terms modulo $`p^f`$. Start with a word $`V`$
realizing $`B`$ in its own degree and use $`V^{p^{a+f-1}}`$. In the
binomial expansion in $`V-1`$, coefficients at powers
$`1\le l<p^a`$ have valuation at least $`f`$, and the coefficient at
$`l=p^a`$ has valuation exactly $`f-1`$. Thus the first possible term
has the desired form up to a unit, which an integer power corrects.
This realizes any homogeneous primitive over $`R`$ by a word without
changing lower degrees modulo $`p^f`$.

## Uniform coordinates for the quasi-shuffle algebra

Work over $`\mathcal O`$ throughout this construction. For a finite nonempty set
$`X`$ of distinct positions, let $`T(X)`$ be
the free module on their orderings, and $`Q(X)`$ the free module on
ordered set partitions of $`X`$. Embed $`T(X)`$ as the singleton-block
words in $`Q(X)`$. Use the quasi-shuffle product $`*`$ on words on
disjoint sets. As in ordinary shuffling, order within each factor is
kept, but an entry from each may also be merged, contributing their
union. For any number of factors the terms are all ordered partitions
obtained by grouping entries from distinct factors while preserving
strict order within each factor. Each such grouping occurs once,
as is seen by deleting the last factor and all resulting empty
blocks. In particular the product is associative and commutative.

We construct equivariant linear maps

```math
H_X:T(X)\longrightarrow Q(X),
```

natural for bijections of $`X`$. They are the identity on the top
singleton word modulo words of fewer blocks. We write $`H_i`$ when
$`|X|=i`$. Evaluating $`H_i`$ on an ordered list of $`i`$ disjoint nonempty
blocks means using those blocks as letters and taking unions according
to the output partition.

Here and below use increasing order for the numerical block sizes.
For every ordered partition $`\pi`$ of $`X`$ with **nondecreasing**
block sizes, all powers of $`p`$ including $`1`$, and at least one
nonsingleton block, define $`B_\pi`$ as
follows. For each size $`s`$ present, apply $`H_{m_s}`$ to the ordered
sublist of its $`m_s`$ blocks of size $`s`$. Take the quasi-shuffle
product of the results over all sizes. All $`m_s<|X|`$, so these
elements have already been defined. Let $`B(X)`$ be their $`\mathcal O`$-linear
span. The coefficient of $`\pi`$ in $`B_\pi`$ is one. All other terms
of that length are unsorted, and all remaining terms are shorter.
Consequently, in the submodule of words shorter than $`|X|`$ we have
the direct sum

```math
Q_{<}(X)=B(X)\oplus U(X),
```

where $`U(X)`$ is the permutation module spanned by the other shorter words,
namely those with unsorted sizes or a size outside the powers of $`p`$.
Indeed solve by decreasing length for the allowed sorted words. The projection
$`\rho`$ to $`U(X)`$ is equivariant under all relabelings since the
ordering used only block sizes.

The property required of $`H_X`$ is that for any nonempty words $`u,v`$
on complementary sets of positions, with $`|X|=n`$, one has

```math
H_n(u\mathbin{\mathrm{sh}} v)-H_{|u|}(u)*H_{|v|}(v)\in B(X).                 \tag{1}
```

Set $`H_1`$ to the identity. Suppose $`n>1`$ and all smaller degrees have
been constructed.

First note the following consequence of the induction. Any
quasi-shuffle product of expressions $`H_i`$ on uniform lists (all
blocks in one list of equal size, a power of $`p`$), partitioning $`X`$ and
including at least one nonsingleton block, belongs to $`B(X)`$. If two lists
use the same block size $`s`$, combine them by (1) in the smaller
degree given by their total number of blocks. This degree is less
than $`n`$ because of the nonsingleton assumption. Substitution of the
actual size-$`s`$ blocks in (1) respects quasi-shuffles because unions
of blocks are used. The leading term replaces two lists by one.
The correction terms use fewer total blocks, with sizes still powers of $`p`$
since the sizes multiply. Iterate by induction on
the number of blocks and then the number of lists. At no stage can
the nonsingleton condition be lost. With distinct sizes we have
the defining elements of $`B(X)`$.

Temporarily write $`D_X`$ for the map in this step, unrelated to the
numeric degree $`D`$. For generators of the ordinary shuffle submodule in $`T(X)`$
prescribe

```math
D_X(u\mathbin{\mathrm{sh}} v)=\rho\big(H_{|u|}(u)*H_{|v|}(v)-u\mathbin{\mathrm{sh}} v\big).
                                                               \tag{2}
```

The difference lies in $`Q_{<}(X)`$ so the projection is defined.
This gives a well-defined equivariant homomorphism. Indeed by
ordinary shuffle fact 1 one need only check commutativity and
associativity. The former is immediate. For an associativity relation
on $`u,v,w`$, the two expressions both reduce modulo $`B(X)`$ to
$`H(u)*H(v)*H(w)`$ minus the same ordinary shuffle. Here (1) in
smaller degrees and the preceding paragraph absorb the corrections
when multiplied by the remaining factor. The same reasoning gives,
for any list of $`l\ge2`$ nonempty words on complementary positions,

```math
D_X(u_1\mathbin{\mathrm{sh}}\dots\mathbin{\mathrm{sh}} u_l)=
 \rho\left(H(u_1)*\dots*H(u_l)-u_1\mathbin{\mathrm{sh}}\dots\mathbin{\mathrm{sh}} u_l\right).
                                                               \tag{3}
```


It remains to extend $`D_X`$ equivariantly to all of $`T(X)`$. Each orbit
in $`U(X)`$ consists of ordered partitions with some fixed
size list $`\lambda=(\lambda_1,\ldots,\lambda_k)`$. Choose one such
partition $`P=(P_1,\ldots,P_k)`$ and color the positions of $`P_i`$
by the letter $`i`$. The coefficient at $`P`$ of $`D_X`$ defines a
functional on the ordinary shuffle submodule $`S_\lambda`$ of these
colored words. To see well-definedness, first extend $`D_X`$ over
$`\mathbb Q`$ equivariantly by averaging any rational extension over
the finite permutation group. The coefficient at $`P`$ is then
constant on orderings with the same color word, because its
stabilizer permutes precisely the positions within each $`P_i`$.
On each colored shuffle generator the resulting value belongs to $`\mathcal O`$.
Lift its two inputs to a disjoint pair of orderings of the actual
positions and apply (2).

Check the divisibility of ordinary shuffle fact 2. Suppose $`p`$ divides
every $`\lambda_i`$ and $`u`$ is a word of counts $`\lambda_i/p`$.
Lift $`p`$ copies of $`u`$ to disjoint words $`u_1,\dots,u_p`$ covering
$`X`$. Rotate these copies cyclically, matching letters at the same
position within each copy. This permutation fixes $`P`$ as an ordered
partition. In (3) the ordinary shuffle has no fixed terms because
its words are orderings of individual positions. In the quasi-shuffle
product of the $`H(u_i)`$, expand each factor into ordered partitions
and form all groupings as in the definition. Every nonfixed
configuration contributes an orbit sum. Each fixed configuration
uses the same pattern in all copies and merges corresponding blocks
across all copies. Indeed each output block is invariant under the
rotation, and two entries from a single copy cannot be merged.
Conversely each common pattern gives exactly one fixed grouping.
Its coefficient is the $`p`$-th power of the pattern coefficient.

Thus modulo $`p`$ the fixed part is precisely $`H_{n/p}`$ evaluated on
the $`n/p`$ orbit blocks, each of size $`p`$, by Fermat's congruence.
This is one of the elements $`B_\pi`$. It is annihilated by $`\rho`$.
The remaining terms are orbit sums. Since $`\rho`$ is equivariant, their
projected coefficient at the fixed partition $`P`$ is a multiple of
$`p`$. In using $`\rho`$, pair the singleton top terms of the two
products first, which cancel exactly. This proves the divisibility.

By fact 2 extend the colored functional over $`\mathcal O`$ to all words of
counts $`\lambda_i`$. Reading this value at $`P`$ and transporting it
equivariantly to every partition in the orbit defines the desired
extension in that orbit, since the colored functional is invariant
under the stabilizer. Combine all orbits to obtain
$`\widetilde D_X:T(X)\to U(X)`$. Set

```math
H_X(u)=u+\widetilde D_X(u).
```

Then (2) proves (1) and completes the induction. Carry these choices
from a standard $`n`$-element set to arbitrary position sets by
bijections. Equivariance makes the result independent of that choice.

## Application to Magnus words

Reduce $`H_j`$ from $`\mathcal O`$ to $`R`$. A block in an ordered set partition
denotes the pointwise product of the arguments in that block. Apply
$`F_i`$ to a list of $`i`$ such products. By the Magnus shuffle identity,
quasi-shuffle products of ordered partitions evaluate to ordinary
products of their evaluations. Let $`G_j(f_1,\dots,f_j)`$ be the
evaluation of $`H_j`$ on the ordered list of these arguments. Then
$`G_j-F_j`$ uses only lower tensors.

Start with a word whose $`F_1`$ modulo $`p^f`$ is the extended $`m`$.
Take its point coefficients as multiplicities using integer lifts.
We adjust the word in order of increasing $`j=2,\dots,D`$ to arrange

```math
G_j(f_1,\dots,f_j)=0
 \quad\text{when all }f_i\in A_{t_j}\text{ and some }f_i\in I_{t_j}.
                                                               \tag{4}
```

Degree one holds from the start. At step $`j`$ every shuffle of a
list as in (4) has $`G_j`$-evaluation zero. Indeed (1) expresses this
as a product of lower $`G`$ terms plus a sum of products described by
the $`B_\pi`$. In a factor $`G_i`$ on uniform blocks of size $`s`$ we
have $`i<j`$ and $`is\le j`$, hence

```math
s t_j\le [\lfloor D/i\rfloor]_p=t_i.
```

Indeed $`s t_j`$ is a power of $`p`$ and $`i s t_j\le D`$.
All arguments meet the required budget, and the factor containing
the original ideal argument has a block product in $`I_{t_i}`$.
So every product vanishes by induction.

Consequently the tensor over $`R`$

```math
G_j\circ P_{t_j}^{\otimes j}-G_j
```

on $`A_{t_j}`$ kills all ordinary shuffles. Split each argument into
image and kernel of the projection and apply the preceding paragraph.
Extend by a linear retraction onto $`A_{t_j}`$ in every slot. This
preserves the shuffle property, so the leading-term argument
realizes this tensor as the degree-$`j`$ term of a word with lower
positive coefficients zero in $`R`$. Prepending that word does
not change lower tensors in $`R`$ and corrects
$`G_j`$ by exactly the desired difference since $`G_j-F_j`$ uses lower
tensors. This proves (4).

Project the word to a vertex $`x`$ by replacing each $`g_\omega`$ by the letter
for $`\omega_x`$. For any arrow compare the projections to its two endpoints.
Evaluations of the $`G_j`$
on lists of single-vertex functions agree under that arrow by (4),
since changing one argument at a time gives differences in $`I_1`$.
The same holds for $`F_j`$ by triangularity and induction. Pointwise
products of functions on a single vertex are still functions there,
and commute with pullback. Thus the two projected words, as words
on the same alphabet after applying the arrow, have equal Magnus
expansions modulo $`p^f`$ through degree $`D`$.

## From congruent expansions to group identities

For a group word $`W`$ with coefficient $`w_v`$ at each
nonempty associative word $`v`$ in its Magnus expansion,
$`\binom{w_v}{k}`$, $`k\ge1`$, is an integral linear combination of the
$`w_z`$ with $`1\le |z|\le k|v|`$. For positive words, $`w_v`$ counts
subsequence occurrences of $`v`$. Group sets of $`k`$ distinct
occurrences by the union of their used positions. For each union
reading $`z`$ the multiplicity is a fixed integer depending only on
$`z,v,k`$. This proves the claim on positive words. On a fixed
ordered list of group letters with variable integer exponents both
sides are rational polynomials in those exponents by binomial
expansion. Equality on all nonnegative inputs therefore gives
equality on all integers.

Apply this to the quotient word of the two projected words. If its
positive coefficients through $`D`$ are zero modulo $`p^f`$ then for
$`|v|=i\le D`$

```math
v_p(w_v)\ge f+\lfloor\log_p(D/i)\rfloor.
```

Indeed test $`k=p^a`$ successively for $`a=1,\dots,\lfloor \log_p(D/i)\rfloor`$. The previous step ensures $`p^a\mid w_v`$.
The identity $`\binom{w_v}{p^a}=(w_v/p^a)\binom{w_v-1}{p^a-1}`$
has last factor a unit modulo $`p`$, seen by the binomial series
modulo $`p`$.

At degree $`i\le C`$, with lower positive degrees erased exactly, the
homogeneous tensor is an integral Lie tensor. Indeed the
quasi-shuffle identity now gives vanishing on ordinary shuffles.
This remains true after dividing by any common divisor, since the
integers are torsion-free. Divide it by
$`p^h`$, $`h=f+\lfloor\log_p(D/i)\rfloor\ge e_i`$, and realize the
result by a word in $`\gamma_i`$ using the leading-term argument.
Multiplying by the inverse $`p^h`$-th power erases this tensor without
affecting any evaluation in $`G`$. It preserves vanishing modulo $`p^f`$
through degree $`D`$. In the binomial expansion only powers
$`1\le l\le D/i`$ matter, and $`v_p\binom{p^h}{l}\ge h-v_p(l)\ge f`$.
Continue through degree $`C`$ and conclude by the
[integral Magnus–Witt theorem](../references.md#ce).
Indeed the resulting quotient word has no positive terms through
degree $`C`$ over the integers, so lies in the $`(C+1)`$-st lower central
subgroup of the free group. Its evaluation is trivial in each variable
group and in all products used for constraint vertices.

All projected words still have a common exponent sum congruent to
$`1`$ modulo $`p`$ by $`m(1)=1`$. Raise them to a common integer power
making that sum $`1`$ modulo $`\exp G`$. The arrow identities persist.

## Normalizing the anchor

At each vertex regard its alphabet elements $`g_i`$ as group elements
in the indicated coset, using a product group at a constraint vertex.
For its projected word $`W`$ use the self-map

```math
T(b)=b\,W((b^{-1}g_i)_i).
```

It preserves the coset because all $`b^{-1}g_i`$ are in the subgroup
when $`b`$ belongs to that coset. If $`b,b'`$ agree modulo the $`j`$-th
lower central subgroup, then $`T(b),T(b')`$ agree modulo the
$`(j+1)`$-st. In that quotient $`b'=bz`$ with $`z`$ central, so evaluating
the word after multiplying every input by $`z^{-1}`$ gives the
previous value times $`z^{-1}`$, by the exponent sum modulo $`\exp G`$. This
cancels the change of anchor.

It follows that the $`C`$-fold iterate is constant on the group, since
the first lower central subgroup is the whole group. Choose this
constant at each vertex. It belongs to the indicated coset and
commutes with every arrow. After projecting one step the word on
the tuple alphabet agrees with the word downstairs for all
substitutions, by the Magnus comparison. Iterate beginning with any
legal tuple anchor and its projection, and use independence of
the initial anchor. This is a global solution.

## Algorithmic consequence

For every fixed class bound $`c`$, the promised decision, search and
polymorphism algorithms in [Gkantzounis, Corollary X.4](../references.md#gk)
extend from class two. One needs only explicit relation tables, with
the promise that they are cosets for a common group on the domain
of class at most $`c`$. The group need not be supplied. Indeed the
length-$`c`$ tables and all their laws form an integer linear system of
polynomial size in the combined input. Integer linear feasibility is
polynomial time as used in that corollary. The proof above certifies
the test without requiring construction of its group words. For
search, pin one variable at a time to a value preserving feasibility.
Singletons are still cosets.

To construct a Mal'tsev polymorphism, use one variable for each
ordered triple of elements. For each relation and each triple of its
tuples impose the relation on the coordinatewise triple variables.
Pin all values required by the two Mal'tsev identities. This is a
polynomial-size instance under the same promise. It has a solution
since $`xy^{-1}z`$ preserves each coset. Search therefore gives the
operation. One may verify the output directly, so failure of this
procedure certifies violation of the promise.
