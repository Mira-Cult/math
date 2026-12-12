# Binary cosets on the cyclic wreath product over the prime field

This proves the level-one case of the [wreath product theorem](wreath.md).

**Theorem.** For an odd prime $`p`$, put $`W=C_p\wr C_p`$. Full saturated
affine level one over $`\mathbb F_p`$ suffices for cosets of arity at most
two on $`W`$. In particular

```math
\lambda_{\mathbb F_p}(W,2)=\lambda_{\mathbb Z}(W,2)=1.
```


We use only the level-one conditions of [the class bound](nilpotent.md#from-tables-to-a-functional). At each variable
we have weights in $`\mathbb F_p`$ of sum one. At each row we have weights
on its allowed tuples projecting onto the weights at each incident
variable. Reducing integer weights modulo $`p`$ gives this data too.

## Natural centres at exponent dividing p

A coset $`aH`$ is a torsor for $`H`$. An affine map of cosets in these
coordinates has the form $`ah\mapsto b\varphi(h)`$ for a homomorphism
$`\varphi`$ and $`b`$ the image of $`a`$. This description works for every
choice of origin. It includes inclusions and quotient maps.

We need a common rule for groups of exponent dividing $`p`$ and
nilpotence class less than $`p`$. To weights of mass one in $`\mathbb F_p`$
on each such coset we assign a point, called its centre. The rule
commutes with pushforward along all affine maps between these cosets.

For labels $`i`$ with weights $`m_i`$ use through degree $`p-1`$ the series
in noncommuting letters

```math
B_m=\exp\left(\sum_i m_i\log(1+X_i)\right).
```

All denominators are units through these degrees. This series is
group-like for the Magnus coproduct in total degrees less than $`p`$.
Indeed $`1+X_i`$ maps to the product of two commuting copies, so its
logarithm is primitive. These identities are reductions of the
rational formal identities in the indicated degrees.

Choose a group word with this Magnus expansion through degree $`p-1`$
over $`\mathbb F_p`$. By the [leading-term argument](nilpotent.md#words-and-ordinary-shuffles),
one can start with the empty word and correct successive degrees by
prepending words. At the first degree still to be corrected the
difference is primitive for the ordinary coproduct, since both
series are group-like and all lower degrees agree. The [evaluation argument](nilpotent.md#from-congruent-expansions-to-group-identities), with $`f=1`$, $`D=p-1`$ and all $`e_j\le1`$,
shows that the choices give the same operation in each of our groups.
Denote this operation by $`B_m`$ as well. This construction needs no
condition on the sum of the weights.

The defining series commutes with renamings and identifications of
letters, adding weights, and omits all zero-weight letters. Therefore
the operations respect these changes too. They commute with group
homomorphisms by word evaluation. The exponent of each letter $`i`$
equals $`m_i`$ modulo $`p`$. For mass one use the map on a coset

```math
b\longmapsto b B_m((b^{-1}g_i)_i),
```

where $`g_i`$ are the weighted points. As in the [anchor argument](nilpotent.md#normalizing-the-anchor), inputs agreeing modulo the $`j`$-th lower central subgroup
give outputs agreeing modulo the next subgroup, by the exponent sum.
After $`p-1`$ iterations the map gives a constant, its unique fixed point.
This is the centre, with the claimed naturality by the word identities
and independence of the anchor.

## Support cosets and their quotients

Write $`A=\mathbb F_p[T]/(T^p)`$ and $`W=A\rtimes\mathbb F_p`$, with $`s`$
acting by multiplication by

```math
E(sT)=\sum_{j=0}^{p-1}(sT)^j/j!.
```

Indeed $`E(T)-1`$ is $`T`$ times a unit, so the powers of $`E(T)-1`$
through degree $`p-1`$ are a basis. Hence the orbit of $`1`$ under
multiplication by $`E(T)`$ is a basis cyclically permuted by this
action. Let $`Z=T^{p-1}A`$, central of order $`p`$. The formula

```math
(a,s)^p=(a(0)s^{p-1}T^{p-1},0)
```

follows by summing the $`p`$ actions, using
$`\sum_{i=0}^{p-1}X^i=(X-1)^{p-1}`$ over $`\mathbb F_p`$.
In particular $`W`$ has exponent $`p^2`$.

Use a variable's **support coset**, the smallest coset containing all
labels of nonzero weight. It exists by taking one support label as
origin and generating a subgroup by all differences. Write the coset
as $`aH`$. Every proper section of $`W`$ has order at most $`p^p`$ and
therefore class less than $`p`$. Indeed a nonabelian finite $`p`$-group
has noncyclic abelianization and its lower central series descends
strictly until trivial.

If $`H`$ has exponent dividing $`p`$, use the natural centre just
constructed. Otherwise choose $`g\in H`$ of order $`p^2`$. Its slope is
nonzero, so $`C_W(g)\cap A=Z`$, by multiplication by $`E(sT)-1`$.
Thus $`C_W(g)`$ has size at most $`p^2`$, and equals $`\langle g\rangle`$.
In particular $`Z(H)`$ is cyclic with unique subgroup of order $`p`$
equal to $`Z=\langle g^p\rangle`$. Every nontrivial normal subgroup
of $`H`$ intersects $`Z(H)`$ nontrivially by the class equation. Thus
every proper quotient factors through $`H/Z`$, which has exponent
dividing $`p`$. Moreover all isomorphisms between these exponent-$`p^2`$
subgroups carry $`Z`$ to $`Z`$.

In this second case prescribe the image of our point in $`aH/Z`$ to be
the natural centre of the projected weights. We next show the point
can be chosen equivariantly under all affine isomorphisms of the
weighted support cosets. In either case the image of our point under
any affine map onto a coset of exponent dividing $`p`$ is then the
natural centre of the pushed weights there. Such image groups are all
proper sections of $`W`$.

## Logarithms

For $`\bar W=W/Z`$ put $`\bar A=A/Z`$. Represent $`(b,s)\in\bar W`$ by the
affine matrix

```math
\begin{pmatrix} E(sT)& b\\ 0&1\end{pmatrix},
```

where the upper left block acts by multiplication on $`\bar A`$.
In a basis of descending powers of $`T`$ followed by the last coordinate
these matrices are upper unitriangular of size $`p`$. This is faithful
since $`p>2`$. Their logarithms form the $`p`$-dimensional vector space

```math
L=\left\{\begin{pmatrix}sT&v\\0&0\end{pmatrix}
       :s\in\mathbb F_p,\ v\in\bar A\right\}.
```

Indeed exponentiating gives upper left entry $`E(sT)`$ and upper right
entry $`K(sT)v`$, where
$`K(sT)=\sum_{j=0}^{p-2}(sT)^j/(j+1)!`$ is a unit on $`\bar A`$.
Products of $`p`$ strictly upper triangular matrices vanish. Hence
the defining Magnus identity gives

```math
\log B_m((\bar g_i)_i)=\sum_i m_i\log\bar g_i .
```

In particular the word for weights $`(1,1)`$ realizes addition of
logarithms. It follows that for each subgroup $`\bar H=H/Z\le\bar W`$
the logarithms form a vector subspace and every automorphism of
$`\bar H`$ acts linearly on it. For mass-one weights on $`\bar H`$ the
condition for $`\bar b`$ to be their centre is exactly

```math
\sum_i m_i \log(\bar b^{-1}\bar g_i)=0.                     \tag{1}
```


## Equivariant lift

Take a Sylow $`p`$-subgroup $`P`$ of the affine stabilizer of the weights
on $`aH`$ of exponent $`p^2`$. A support point is fixed by $`P`$ since
the weights are constant on each orbit and have mass one modulo $`p`$.
Take it as origin so $`P`$ acts by automorphisms of $`H`$. The prescribed
centre transforms by the same translation in the quotient.

For every $`h\in P`$ the action on $`\log(H/Z)`$ satisfies

```math
(h-1)^{p-1}=0.
```

If $`H`$ is proper the dimension is at most $`p-1`$, and $`h`$ is unipotent
because it has $`p`$-power order. For $`H=W`$, observe that $`[W,W]=TA`$
and the images of elements of order dividing $`p`$ in $`W/TA`$ are
exactly the union of the two coordinate axes, by the power formula.
The odd $`p`$-group cannot interchange them, and acts trivially on each
by order. Thus $`P`$ acts trivially on $`W/TA`$. Use the filtration
$`L_1=L`$, $`L_j=T^{j-1}A/Z`$ in the module part for $`2\le j\le p`$.
These are logarithms of the lower central groups of $`\bar W`$, since
commutation with a generator of the acting group multiplies module
elements by $`T`$ times a unit. The action on $`L_1/L_2`$ is the one
just computed, and the remaining nonzero layers are one-dimensional.
Each $`h-1`$ therefore lowers this filtration.

Put $`K=\operatorname{Fix}_H(P)`$ and let $`\pi:H\to H/Z`$. Restrict the
weights to $`K`$. Their mass is still one, by counting orbits modulo
$`p`$. Take the natural centre of their pushforward on $`\pi(K)`$, and
choose any preimage $`b\in K`$. By naturality under inclusion, (1) holds
at $`\bar b=\pi(b)`$ for these projected weights. It also holds for the
full weights.

Indeed on each nonsingleton orbit the image of $`P`$ is a nontrivial
transitive $`p`$-group. A central element of order $`p`$ in this image
has no fixed point there by transitivity, so partitions the orbit
into $`p`$-cycles. Lift this element to $`h\in P`$. As $`b`$ is fixed,
on each cycle the sum of $`\log(\bar b^{-1}\bar g)`$ is

```math
(1+h+\cdots+h^{p-1})\log(\bar b^{-1}\bar g)
       =(h-1)^{p-1}\log(\bar b^{-1}\bar g)=0 .
```

The weights are constant on the orbit. Thus each omitted orbit
contributes zero to (1), proving that $`b`$ is the desired $`P`$-fixed
lift by uniqueness in (1).

Undo the translation. The entire affine stabilizer preserves the
prescribed fiber by naturality in the quotient. It acts on this
fiber by affine maps over $`Z\cong\mathbb F_p`$. The orbit of the
lift has size prime to $`p`$ because its stabilizer contains $`P`$.
Its affine average is therefore defined and fixed by the entire
stabilizer. Choose such a lift for one representative of each
isomorphism class of weighted support cosets and transport it by
affine isomorphisms. This is well-defined and equivariant.

## Binary rows

Every support coset lies in every incident projection coset by the
marginal laws. This proves the unary rows. A binary coset imposes
equality in a common quotient of the two projection cosets via affine
surjections. Indeed translate a tuple to the identity, obtaining a
subgroup of the product of its projection groups $`U,V`$. Quotient $`U`$
by $`\{u:(u,1)\text{ belongs to the subgroup}\}`$ and likewise for
$`V`$. The induced relation is the graph of a group isomorphism.

Restrict the maps to the two support cosets. The two pushed weight
systems agree by the tuple marginal laws. Write $`D`$ for their common
support coset in the quotient. It is contained in both image cosets.

If either image has exponent $`p^2`$, the corresponding map from the
support coset is injective, by the proper-quotient observation.
Its image must therefore be $`D`$, since no support weights cancel.
The other image contains $`D`$ and thus has exponent $`p^2`$ as well.
Hence both restrictions are affine isomorphisms onto $`D`$, identifying
the weights. Equivariance gives equality of our chosen images.

Otherwise both image groups have exponent dividing $`p`$. Their centres
are the images of our chosen points, by construction. Both equal the
centre on $`D`$ by naturality under its two inclusions, even when
pushing weights caused cancellations. Thus every binary row holds,
including any with repeated variables. This proves the theorem.

## The group of order eight

Let $`D_8`$ be generated by involutions $`x,y`$ with $`xy`$ of order
four. Let $`Z=\langle(xy)^2\rangle`$ and let $`V=\langle x,Z\rangle`$
be its Klein four subgroup. Use the quotient map
$`\pi:D_8\to D_8/Z`$ followed by any isomorphism to $`V`$, writing
$`0,X,Y,C`$ for the images of $`1,x,y,xy`$.
Let $`\phi`$ be the automorphism interchanging $`x,y`$. On $`V`$ use the
affine permutation $`\psi`$ cycling $`0,X,Y`$ and fixing $`C`$. It is
affine since $`\psi(0)=X`$ and its linear part sends $`X`$ to $`C`$ and
$`Y`$ to $`X`$, an invertible linear map.

Use four variables $`u,u',v,v'`$ and impose the five binary constraints

```math
u'=\phi(u),\qquad u'=u,\qquad v=\pi(u),\qquad
 v'=\psi(v),\qquad v'=v .
```

The graph of $`\psi`$ is taken on $`V`$, a coset of the graph of the
linear part. All the other graphs are subgroups. These constraints
force $`v=C`$, while $`\phi`$ swaps the two elements of
$`\pi^{-1}(C)=\{xy,yx\}`$, so there is no solution.

On each of $`u,u'`$ take the integer weight

```math
M=3(\delta_1+\delta_x+\delta_y)-\sum_{g\in D_8}\delta_g .
```

It has mass one and is $`\phi`$-invariant. On $`v,v'`$ use
$`\pi_*M=(1,1,1,-2)`$, invariant under $`\psi`$. Each constraint tuple
table is the pushforward of the source table into its graph, using
the identity graph for the equalities. Thus this is a saturated
level-one witness. The class bound gives
$`\lambda_{\mathbb Z}(D_8,2)=2`$. The group $`C_2\wr C_2`$ is $`D_8`$,
for example by taking one base generator and the interchange
involution as $`x,y`$.

## Stable binary width on the group of order eight

The preceding level-one obstruction uses integer weights, so it works
over every nonzero unital ring. Nevertheless width two in the
[iterated test](fixed-point.md) suffices for $`D_8`$ whenever $`2`$ is a
nonunit. Reduce the witnesses to $`\mathbb F_2`$ by
[the additive reduction](abelian-width.md#upper-bound). Take the greatest
stable family and replace the unary and binary constraints by its
supports, treating a repeated argument as unary. These are cosets,
since the operation $`xy^{-1}z`$ preserves each support by taking
products of witnesses in a fixed order. Finding a solution of these
tightened constraints suffices.

Translate the unary supports to subgroups $`H_i\le D_8`$. Each pair
coset projects onto both groups, so gives affine surjections to a
common quotient as in the binary row argument. Every subgroup of
exponent four is cyclic of order four or $`D_8`$ itself. In either case
its nontrivial normal subgroups all contain the subgroup of squares,
of order two. A common quotient of exponent four therefore means
that the relation is the graph of an affine isomorphism. Call these
edges high. Every closed walk on high edges induces the identity.
For each proposed starting point take its pinned witness. The point
mass is propagated by the graphs in either direction and must return
to itself.

At a vertex project to $`H_i/H_i^2`$ where $`H_i^2`$ is the subgroup
generated by squares. This quotient is an elementary abelian
$`2`$-group. Take there the mean of the projected unary table of an
empty-pin witness. Along high edges the means transform by the same
affine isomorphisms on the quotients, by the marginal laws. In each
high-edge component choose a lift of the mean at one vertex and
propagate it through the component. The walk property makes this
well defined. This also deals with isolated vertices. All remaining
edges have common quotient of exponent dividing two, hence their
maps factor through the displayed quotients. The two images of the
means agree, again by the pair tables of the empty-pin witness.
Thus the chosen lifts solve every row.
