# Exact binary width of finite abelian group cosets

**Theorem.**
Fix a nontrivial finite abelian group $`A`$ and take all unary and binary
subgroup cosets as the template. Use the iterated pinned test with
coefficients in any nonzero associative unital ring $`R`$. For each $`p\mid |A|`$
write $`s_p`$ for the second largest cyclic exponent index in the invariant
factors of the Sylow $`p`$-subgroup, zero if it is cyclic. Equivalently $`s_p`$ is
the least $`s\ge0`$ for which $`p^s A_p`$ is cyclic. Use
$`a_p=\min\{a\ge0:p^aR=p^{a+1}R\}`$, with the empty minimum infinite, as in the
higher-arity result linked below.

If $`a_p=0<s_p`$ for some $`p`$, there is no finite sufficient width. Otherwise
the exact width is

```math
1+\max_{p\mid |A|}p^{\max(0,s_p-a_p)}.
```

In particular every cyclic group has binary width two over every such ring,
and all finite abelian groups have binary width two over the integers.

The [higher-arity proof](abelian-width.md) supplies the separating
character upper bound and the matching design. The extra step in
the binary lower bound uses
[completion on Mal'tsev relations](prime-facets.md#completing-facets-in-a-maltsev-relation).

## Upper bound

Take a greatest stable family at the stated width. It is closed under $`x-y+z`$
since these operations preserve every row. The usual product-of-witnesses
proof uses a fixed order of factors for noncommutative rings. Each support is
therefore a nonempty coset. In particular restrict to the unary supports and
use the surviving pair support on every edge. Solving this tightened system
suffices. Repetitions within a row are treated as unary pullbacks.

Project separately to each Sylow group, using the standard direct-product
splitting of subgroups and cosets. Pinned witnesses push forward by choosing
preimages. Translate each projected unary coset to a group $`H_i\le A_p`$. The
pair supports are subdirect cosets. Each is of the form

```math
f_i(u_i)=f_j(u_j)+c\quad\text{in a common group }Q,
```

for surjections from the two endpoint groups. Indeed, for the subgroup part,
factor out at either endpoint the entries that occur with zero at the other.
The remaining subdirect subgroup is the graph of an isomorphism, and
translation supplies $`c`$.

Write $`s=s_p`$. Since $`p^s H_i`$ and $`p^s Q`$ are cyclic, every $`H_i`$ of exponent
$`p^{t_i}>p^s`$ has the form $`C_{p^{t_i}}\oplus B_i`$, where
$`C_N=\mathbb Z/N\mathbb Z`$ and $`p^sB_i=0`$. Write its variables as $`(u_i,h_i)`$,
with $`u_i`$ the displayed cyclic coordinate. At every smaller group use
$`B_i=H_i`$ with just $`h_i`$. Call an edge high if $`Q`$ has exponent $`p^e`$ with
$`e>s`$. Its quotient is $`C_{p^e}\oplus B`$ with $`p^sB=0`$. The cyclic equation on
this edge has the form

```math
u_j=\alpha u_i+c+p^{e-s}g(h_i,h_j)\pmod{p^e},                \tag{1}
```

where $`t_i,t_j\ge e`$, $`\alpha`$ is a unit, and $`g`$ is a homomorphism into
$`C_{p^s}`$. Indeed the lower summands map into the subgroup $`p^{e-s}C_{p^e}`$,
so surjectivity forces unit coefficients on the cyclic coordinates. All
remaining equations, on these and other edges, involve only the $`h_i`$ and the
cyclic coordinates reduced modulo $`p^s`$.

Take a maximum-weight spanning forest of the high edges with weights $`e`$.
Every nonforest high edge has a forest path whose weights are all at least its
own, by the exchange property. Reparametrize each cyclic coordinate by a unit
affine change $`u_i=\gamma_i v_i+b_i`$ so that on every forest edge the unit and
constant in (1) become one and zero. Choose these changes successively from
the root outward, lifting a required unit and shift modulo $`p^e`$ arbitrarily
to the child cyclic group.

On any nonforest high edge the new unit and constant are still one and zero
modulo $`p^{e-s}`$. To see this, prescribe any label of the first vertex and
take its pinned witness. Along the forest path the marginal on
$`v\bmod p^{e-s}`$ is the same at both ends, by equality on each edge and
compatibility of the pair and singleton tables. Along the given edge it must
transform by the new affine permutation. Thus this permutation fixes the
prescribed residue, since distinct point masses are distinct over a nonzero
ring. Every residue occurs by full unary support. This argument uses only
width two and applies also for $`s=0`$.

Consequently with $`x_i=v_i\bmod p^s`$ all high equations have become

```math
v_j-v_i=p^{e-s}d_{ij}(x_i,h_i,h_j)\pmod{p^e},              \tag{2}
```

where $`d_{ij}`$ is affine into $`C_{p^s}`$. Reverse traversal negates its value.
All remaining equations are affine of exponent dividing $`p^s`$ in the
$`x_i,h_i`$.

For each large cyclic coordinate add the readings

```math
r_{i,l}=\left\lfloor v_i/p^{l-s}\right\rfloor\bmod p^s,
 \qquad s\le l\le t_i,\qquad r_{i,s}=x_i .
```

Use standard integer representatives, so these functions are well defined. For
each high edge impose the relaxed affine equations in $`C_{p^s}`$

```math
r_{j,l}-r_{i,l}=p^{e-l}d_{ij}(x_i,h_i,h_j)
 \qquad(s\le l\le e).                                      \tag{3}
```

These hold on every legal pair by (2), since the residues agree below
$`p^{e-s}`$, hence the discarded low digits are equal at both ends. Now forget
the $`v_i`$ entirely. We do not impose any other consistency among the readings.
Group each vertex's remaining coordinates into one variable block, keep all
lower-exponent equations and use (3) in place of (2). This is an affine coset
instance in abelian groups of exponent dividing $`p^s`$, with each row meeting
at most two blocks. The original tables push forward under these readings to
compatible mass-one locally legal tables. If $`s>0`$, the higher-arity upper
proof applies verbatim to variable-dependent groups of exponent dividing $`p^s`$
by counting a whole block as one variable. The separating character there may
take values in $`C_{p^s}`$, and all other steps are unchanged. Thus width
$`1+p^{\max(0,s-a_p)}`$ suffices. If $`s=0`$, the relaxed groups are trivial and
those equations are automatic.

Lift any relaxed solution to the original cyclic variables along the forest.
Choose a root value lifting $`x_i`$ and then lift the required child value of
(2) modulo its edge exponent arbitrarily. The equation (3) for $`l=s`$ ensures
the prescribed $`x_j`$ is respected. This also works for isolated large-group
vertices. For a nonforest high edge of exponent $`p^e`$, telescope (3) with
$`l=e`$ around its fundamental cycle. It says the signed sum of all terms
$`p^{e'-e}d`$ around that cycle vanishes modulo $`p^s`$, where $`e'`$ is the
individual edge index. Multiplying by $`p^{e-s}`$ gives exactly the consistency
of (2) modulo $`p^e`$ around the cycle. The forest equations already hold, so
the nonforest equation follows. Undo the coordinate changes and recombine the
primes.

## Lower bound

Width one misses two singleton pins violating a binary equality. For a larger
bound fix $`p`$ with $`0\le h=a_p<s=s_p`$. The group contains a subgroup
isomorphic to $`B^2`$ for $`B=C_{p^s}`$, so we may work in this subgroup by unary
membership, using the corresponding embedded cosets.

For $`h>0`$ put $`D=p^{s-h}`$, $`d=D-1`$, $`k=D`$. For $`h=0`$ choose any $`k\ge2`$ and
omit the design and modular part of the argument. Use the complete bipartite
star instance of the higher-arity proof with both sides sufficiently large,
charge difference $`p^{s-1}`$, and star values in $`B`$. Legal stars on any set of
at most $`2k`$ vertices satisfy their sums and agree on shared edges. They
extend surjectively between such sets using a fresh neighbor to correct each
added star. All these sets are nonempty affine cosets in products of copies of
$`B`$.

Encode each star by variables in $`B^2`$. For its ordered incident edges
$`e_1,\ldots,e_N`$, use a variable $`(s_{j-1},x_{e_j})`$ at each position. Require
the first prefix to start at zero, each next prefix to equal the sum of both
preceding entries, and the sum at the final position to equal the star charge.
Require the two occurrences of each edge label to agree. All rows are unary or
binary cosets, and every variable reads one old star. A solution is impossible
by the charge discrepancy.

Fix a pin on at most $`k`$ star vertices and its legal star values. The
conditional uniform system over $`\mathbb Z[1/p]`$ works exactly as in the
higher-arity proof by extending the pin to unions of at most $`2k`$ vertices.
For $`h>0`$ fix those stars and use the same matching design over
$`\mathbb Z/p^h\mathbb Z`$ on the residual complete bipartite graph, with sides
$`2d+p^{s-1},2d`$. The residual charge difference is unchanged. Choose the
deterministic edge labels to absorb everything except the base charges of one
on the design vertices and zero elsewhere. Through $`d`$ star vertices use the
matching tables there, covering each observed design vertex and taking all
matching edges to meet the observed set. This supplies compatible tables with
point masses on every visible subset of the pin. We need the following
consequence of the same matching expansion.

Fix any stem of at most $`k-2`$ star vertices and any two additional vertices
$`u,v`$. In the respective tables for the stem with $`u`$ and the stem with $`v`$,
fix the stem values. If $`u,v`$ are on opposite sides, the resulting weights
have identical marginals on their shared edge value. Indeed either table
computes the same matching expansion for that edge and all entries of the
stem. Each indicator of an entry is affine linear in one matching edge bit.
Inconsistent monomials vanish and each consistent one has size at most
$`k-1=d`$, since it meets the stem plus just one extra observed vertex on every
edge. Its total weight is the design weight of the specified matching,
independently of which endpoint of the shared edge is used. If $`u,v`$ are on
the same side, ordinary marginal compatibility gives equality of total weights
at the fixed stem.

Apply the two-facet criterion on every set
of $`k`$ star vertices. Over a fixed stem of $`k-2`$ vertices the graph of the two
additional stars is complete bipartite if they are on the same side, and a
union of complete bipartite graphs indexed by the shared edge value otherwise.
The preceding equality is exactly the necessary component condition. Thus the
tables extend to width $`k`$ over the same ring. When the whole pinned set is a
top context, use its prescribed point mass there, since its proper marginals
already
agree.

Push these witnesses to the binary encoding, lifting every pin to a choice of
its stars. The supports given by the star images are legal and restrict
surjectively. Combine the two coefficient systems using the additive maps of
the higher-arity proof, or just the uniform one when $`p`$ is a unit. This
proves false acceptance at the required width for every pin, as claimed.
