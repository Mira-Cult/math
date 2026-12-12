# Integer width for central extensions of finite abelian groups

For each sort take two arbitrary finite abelian groups $`V,W`$
and the operation on $`V\times W`$

```math
m((x,u),(y,v),(z,w))=(x-y+z,u-v+w+f(x,y,z)),
```

where $`f(x,x,z)=f(x,y,y)=0`$. Call $`V`$ the top and $`W`$ the
bottom. Include all singleton relations. Each relation designates
one sort per position and is preserved by the corresponding
operations. As for [vector spaces](vector-growth.md), these give
Taylor templates on the disjoint union by completing the Mal'tsev
identities on mixed inputs.

**Theorem.** For size at most $`n\ge2`$ and maximum arity bound $`r`$,
the largest integer [cohomological width](fixed-point.md) in
this class is

```math
\Theta(r+n^{1/3})\quad(r\ge3),\qquad
 \Theta(n^{1/5})\quad(r=2),
```

with absolute constants. The same lower bounds hold at size exactly
$`n`$. In this model there is no requirement on how the prime
divisors of the top and bottom orders overlap.

Here are the ingredients for the upper bounds.

* [Saturated integer affine level](nilpotent.md#from-tables-to-a-functional)
  $`\max(\{1\}\cup\mathcal P)`$ suffices, where $`\mathcal P`$ consists
  of the primes dividing **both** orders in at least one sort.
* At one prime $`p`$, maximum arity $`r`$ suffices on original variables
  if every sort has order at most $`p^2`$. At arity two, width two
  suffices even if every sort has order at most $`p^4`$.
* For larger sorts use the [cyclic tensor argument](central-affine.md)
  and its [refinement with two lattices](two-lattices.md). The
  latter prevents a multiplicative loss in the arity.

All upper bounds use only the indicated group laws and the
preservation hypothesis. The binary small-order case uses a
pinned witness at each unary label of a stable family. It need
not be the same witness as the one giving the means.

## Projecting to a prime

An empty row rejects, true nullaries are immaterial, and isolated
variables can be assigned arbitrarily. All positions of any
variable must prescribe the same sort by the common unary table
of mass one. Use this sort at the variable. The
[row structure argument](vector-growth.md#row-structure)
gives an affine top projection and a common bottom direction
subgroup on each row. We do not assume that the row itself is
a product across primes.

Take the unary means of one compatible system of integer tables,
using the empty pin in the iterated test. Translate just the top
coordinates to have mean zero, translating the $`f_i`$ accordingly.
On every row $`C`$, its top projection now contains zero by the
integral row mean, so it is a subgroup $`R_C`$. Let $`B_C`$ be the
common bottom direction subgroup in the product of the bottoms.
The fiber over $`x\in R_C`$ has a label $`g_C(x)`$ in the quotient by
$`B_C`$. Writing $`f_C`$ for the coordinatewise corrections, compatibility
gives

```math
g_C(x-y+z)=g_C(x)-g_C(y)+g_C(z)+[f_C(x,y,z)] .
```


Fix $`p`$ and choose $`m_0>0`$ acting by multiplication as identity
on all $`p`$-components and zero on all other components of the
groups involved, by the Chinese remainder theorem. Use the $`p`$-part
$`R_{C,p}`$ of $`R_C`$ as new row top, and over it use the projection
of the **original** bottom fiber to its $`p`$-part. This row is
preserved with the original corrections restricted to $`p`$-inputs
and projected to $`p`$-outputs. It admits the following coordinate
map from the original row, where $`\pi_p`$ projects to the $`p`$-part,

```math
(x,u)\longmapsto
 \left(m_0x,\ \pi_p\left(m_0u+
            \sum_{j=1}^{m_0-1} f_i(jx,0,x)\right)\right) .
```

Indeed summing the displayed compatibility identity gives
$`g_C(m_0x)=m_0g_C(x)-(m_0-1)g_C(0)+ [\sum_j f_C(jx,0,x)]`$. The middle term vanishes on projection.
Thus the map works simultaneously on all rows, including for
repeated arguments.

Push all tables forward by these maps. In the saturated setting
use the coordinatewise map also on tuple vertices. In the iterated
test take the image family and lift any pin to a preimage to get
its witness. Every resulting top still has mean zero in the
chosen system. We seek solutions at **this same top zero** for
each prime. The projected bottom conditions then recombine, since
the fiber over zero is a coset of $`B_C`$ and hence the product of
its primary projections.

If no sort has both layers nontrivial at $`p`$, its projected
corrections are all zero. Taking means in that component suffices.
Otherwise the [saturated cyclic argument](central-affine.md#bottom-cancellation)
gives a solution at the indicated top zero at level $`p`$. This proves
the saturated assertion. The same centering applies to its integer results
on original variables. The next two small-order arguments likewise
give solutions at top zero.

## Coboundaries and defects

We prove the small-order assertions independently. Work over one
prime $`p`$ and write $`J=\mathbb Q/\mathbb Z`$. All top groups are
written additively and carry integer signed distributions of mass one
with mean zero, after translation by their means. We write
$`\delta g(x,y,z)=g(x-y+z)-g(x)+g(y)-g(z)`$. On the additive group
of $`J`$-valued functions $`q`$ on $`V^3`$ vanishing on $`x=y`$ and $`y=z`$
we seek additive functionals $`D`$ with values in $`J`$ and prescribed
values

```math
D(\delta g)=\mathbb E g-g(0).                      \tag{1}
```

This prescription is well-defined because the kernel of $`\delta`$
consists of affine functions. Any consistent additive prescription on
a subgroup extends over the whole group. This is divisibility of $`J`$,
or one may adjoin one generator at a time, taking an appropriate root
to respect the first multiple in the preceding subgroup. For an arbitrary extension take a maximal such partial homomorphism
by the union-of-chains argument.

Put $`b_q(x,y)=q(x,0,y)`$. Use the three defects

```math
\begin{split}
 q(x,y,z)-b_q(x-y,z)+b_q(x-y,y),\\
 b_q(x,y)-b_q(y,x),\\
 b_q(x,y)+b_q(x+y,z)-b_q(y,z)-b_q(x,y+z).
\end{split}                                                     \tag{2}
```

Their tuple is denoted $`A(q)`$. It vanishes exactly when $`q=\delta g`$
for a $`J`$-valued $`g`$. Necessity follows by substitution. Conversely
the last two identities make
$`(x,s)+(y,t)=(x+y,s+t+b_q(x,y))`$ an abelian group law on $`V\times J`$
with identity $`(0,0)`$. The copy of $`J`$ splits off because its identity
homomorphism extends to a retraction by divisibility. A homomorphic
section $`(x,g(x))`$ of the projection gives
$`b_q(x,y)=g(x+y)-g(x)-g(y)`$, and the first defect gives the claim.

Write $`K(q)`$ for the subgroup of elements of $`V`$ that are periods
in every slot of every defect. Thus $`V/K(q)`$ is the smallest quotient
through which all three defects factor. Call $`q`$ exact, low or high
according as the order of this quotient is $`1,p`$ or at least $`p^2`$.
For a surjective homomorphism $`s:U\to V`$,

```math
K(q\circ s)=s^{-1}K(q),                      \tag{3}
```

where pullbacks on triples are implicit. In particular the three cases
are unchanged. We never require any section of $`s`$.

Here is a useful comparison. Suppose $`V_1,V_2`$ surject onto $`C`$ with
the same pushed distribution, and the defects of $`q_1,q_2`$ come from
the same functions on $`C`$. On the fiber product $`P=V_1\times_C V_2`$
their difference is a coboundary $`\delta g`$ by (2). Its value (1)
is independent of the signed coupling on $`P`$ with the given marginals.
Indeed for $`x,x'\in V_1`$, $`y,y'\in V_2`$ above one $`c\in C`$, use
$`\delta g`$ at the first and last inputs $`(x,y),(x',y')`$ with middle
input zero. Interchanging $`y,y'`$ does not change the right side,
because the second defect of $`q_2`$ factors through $`C`$ and vanishes
on $`(c,c)`$. Hence

```math
g(x,y)+g(x',y')=g(x,y')+g(x',y).
```

Within each fiber $`g`$ is a sum of separate functions of the two
coordinates, proving independence. This comparison also works on a
subgroup $`R\le P`$ supporting the given coupling. If $`\delta h`$ there
is the same difference, $`h-g|_R`$ is affine, so (1) agrees. When
there are many covers of $`C`$, an integer signed coupling on their full
fiber product always exists. In each fiber choose basepoints, put the
common total at the tuple of basepoints and add the desired zero-mass
marginal corrections one coordinate at a time with the others fixed.
Its mean is zero by its marginals, and projections from the fiber
product to all factors are surjective.

## Low functions over an elementary top

Use $`F=\mathbb F_p`$ embedded additively as $`J[p]`$ via $`x\mapsto x/p`$.
For an $`F`$-valued correction $`h`$ on $`F^3`$ and a centered distribution
on $`F`$, write

```math
(\partial_1 h)(0,0,t)=H'(t)+c t^{p-1},\qquad H(0)=0,\quad\deg H\lt p
```

in reduced polynomial coordinates, and set

```math
d(h)=\mathbb E H(t)+ c\frac{\mathbb E\widetilde t^{\,p}}p
        \quad\text{in }F\subset J .
```

Use integer lifts of $`t`$ in the fraction. This prescription is
invariant under linear changes of the scalar coordinate together with
the distribution, by substitution and the lift identity
$`\widetilde{at}^{\,p}\equiv\widetilde a^{\,p}\widetilde t^{\,p}\bmod p^2`$.

On any elementary top $`V`$, the prescriptions (1) and
$`D(h\circ l)=d(h)`$ with $`l:V\twoheadrightarrow F`$ and the corresponding
pushed distribution are jointly consistent for all such $`h,l`$.
For $`F`$-valued $`g`$ this is exactly the
[scalar calculation](vector-growth.md#an-integer-correction-on-scalar-projections). To allow $`J`$-valued $`g`$ in a relation
$`\delta g=\sum h_i\circ l_i`$, normalize $`g(0)=0`$. Then $`pg`$ is a
homomorphism to $`J[p]`$, so in linear coordinates $`x_j`$ on $`V`$, $`g`$
is a sum of an $`F`$-valued function and terms
$`c_j\widetilde x_j^{\,p}/p^2`$ in $`J`$ with integer $`c_j`$. The
coboundary of $`\widetilde t^{\,p}/p^2`$ corresponds in $`F`$ to

```math
Q(x,y,z)=\frac{(x-y+z)^p-x^p+y^p-z^p}p \bmod p .
```

The reduced polynomial has derivative $`t^{p-1}`$ at $`(0,0,t)`$ in
the first input, so $`d(Q)`$ has exactly the required value (1).
Subtract these terms and apply the $`F`$-valued calculation.

Consequently, if $`q`$ on an elementary top is $`F`$-valued and low
with quotient $`l:V\to F`$, there is a prescribed value for it
compatible with all other such functions and (1). Indeed a linear
section $`s`$ of $`l`$ gives $`h=q\circ s`$ and
$`q-h\circ l=\delta g`$ by (2). Use $`d(h)+\mathbb E g-g(0)`$.

## The order-$`p^2`$ case at arbitrary arity

In any row use the affine top projection translated to its mean as a
subgroup $`R`$. Each character of the product of the bottoms vanishing
on the common bottom direction gives an equation

```math
\sum_i \lambda_i u_i=g((x_i)_i),\qquad
   \delta g=\sum_i (\lambda_i f_i)\circ r_i,
```

where $`r_i`$ is projection from $`R`$. The second identity is compatibility.
Characters here are homomorphisms to $`J`$, and all equations together
characterize the bottom coset over each point of $`R`$.

Only sorts with both groups of order $`p`$ can contribute a nonzero
correction. Project $`R`$ to their tops to obtain an elementary group
$`E`$. The sum on the right is pulled from $`E`$ and has vanishing defects
on $`E`$ by surjectivity. It is therefore a coboundary there. Apply the
elementary calculation on $`E`$. A coboundary primitive pulled back
from $`E`$ differs from $`g`$ on $`R`$ by an affine function. Consequently
$`\mathbb E g-g(0)=\sum_i d(\lambda_i f_i)`$ with zero contributions
from purely affine sorts. Choosing top zero and the mean bottom
minus these character corrections solves every row. More precisely,
$`\lambda\mapsto d(\lambda f_i)`$ is additive on $`\widehat W_i`$, so
is evaluation at a bottom element by finite abelian duality. Subtract
that element. This uses only the row tables and their unary marginals.

## Binary rows of small order

Assume $`|V_i||W_i|\le p^4`$ at every variable.

Take the greatest stable family at width two, keeping our chosen
empty-pin tables supported there. Such a family is closed under the
given operations by pushing products of witnesses through them.
Use its unary supports as domains and its pair supports for the
binary rows, pulling repetitions back to unary rows first. Solving
the restricted system suffices. Every domain retains the required form. Indeed pick
additive coordinates on the affine top and subtract a section of
bottom origins in the common bottom cosets. The correction changes
by a function of the tops, and the two group orders can only decrease.
Every binary row projects onto both new unary domains. The retained
top groups still contain zero by the chosen means, so take their
origins at that same zero. Write $`\mu_i`$ for these signed
top marginals.

Call $`\lambda f_i`$ a scalarization, where $`\lambda:W_i\to J`$
is a character. For each character equation of a binary row above,
$`q_i=\lambda_i f_i`$ and $`q_j=-\lambda_j f_j`$ have equal defects
on the row top $`R`$. By (3) they are both exact, both low, or both
high. In the last two cases the quotients by their respective $`K`$
are identified by a unique isomorphism on $`R`$, since the composed
maps out of $`R`$ are onto with the same kernel.

Whenever top quotients are identified on rows, use the induced
identifications along paths. They are consistent, since pinning a
unary label gives a point mass on its quotient. The point mass
propagates along the path by the pair tables with that pin, even
over signed coefficients. On a closed path it must return unchanged,
and every unary label is pinnable. Also the empty-pin distributions
push to the same distribution on identified quotients.

### Assigning values on all low functions

Make nodes for **all** index-$`p`$ quotient maps at each variable, one
per kernel. Identify them when a binary row identifies the quotients
by an isomorphism, even when this row has no low equation. Each
component has a common group $`C`$ of order $`p`$ and a common signed
distribution. Form the fiber product of its node groups $`V_i`$ over
$`C`$, allowing separate copies of one group at distinct nodes. Use
any centered integer coupling of the prescribed marginals. Choose
a functional on its functions of triples satisfying (1) and also taking $`d(h)`$
on every $`F`$-valued $`h`$ pulled from $`C`$. This is consistent, since
if the pullback is a coboundary then $`h`$ has vanishing defects on
$`C`$ and is a coboundary there, where the elementary calculation applies.

Assign $`d_i(\lambda)`$ for $`q=\lambda f_i`$ exact by (1) on $`V_i`$,
and for $`q`$ low by applying this component functional to its pullback
from the node with kernel $`K(q)`$. By the comparison above, every
exact or low binary equation now has

```math
d_i(\lambda_i)+d_j(\lambda_j)
                       =\mathbb E g-g(0).                      \tag{4}
```

For an elementary $`V_i`$ and $`F`$-valued low function this assignment
is exactly the elementary prescription, by its decomposition using
a section. At a variable with only one possible low quotient kernel,
these assignments are additive whenever all the characters are
exact or low. The same holds if there are several kernels and all
characters are exact or low. Indeed multiple kernels require
$`|V_i|\ge p^2`$ and noncyclic $`V_i`$. If $`W_i`$ is cyclic, the kernels
of scalarizations are nested by multiplication by $`p`$, so distinct
index-$`p`$ kernels are impossible. The remaining case is
$`V_i=W_i=F^2`$ where the elementary calculation gives additivity.

### Extending to high functions

At a variable admitting a high scalarization, every high scalarization
has the same kernel $`K_i`$. For $`|W_i|=p`$ all nonzero scalarizations
differ by units, and for $`|W_i|\ge p^2`$ every high scalarization
requires $`|V_i|=p^2`$ and $`K_i=0`$. Join variables by high equations
and include isolated variables admitting a high scalarization.
Each component has a common quotient $`C`$ of order $`p^2`$ or $`p^3`$,
coming from $`V_i/K_i`$, with a common signed distribution.
Take the fiber product over $`C`$ with a centered signed coupling as
before. We choose a functional satisfying (1) on this fiber product
and the previously assigned values on every pulled back exact or
low scalarization of the component.

To see joint consistency, exact functions already satisfy (1).
Any nonzero low scalarization at a high variable requires
$`|V_i|=|W_i|=p^2`$, with $`V_i=C`$ under the identification. Also
such a scalarization is $`F`$-valued. Indeed if $`W_i`$ is cyclic then
a generator of the character group is high and a low character must
be a multiple of $`p`$. If $`C`$ is elementary, the result follows by
the elementary calculation on $`C`$ and descent of any coboundary
identity from the fiber product to $`C`$ by (2).

If $`C`$ is cyclic of order $`p^2`$, its unique order-$`p`$ quotient is
identified all along the high component, since every such
identification descends along the corresponding row, using our nodes
for all index-$`p`$ kernels. Thus the low functions in question have all
used the same low-component functional. Take one of their nodes as
representative, whose group is $`C`$. For each low function on another
such node, transferring it to the representative by the high
isomorphism gives the same value under the low-component functional.
Indeed their difference on the low fiber product is a coboundary by
(2), and its value (1) is zero by the comparison lemma applied to
the coupling on the graph of the high isomorphism. Now all low values
come from one functional on $`C`$ satisfying (1). Again any coboundary
identity descends from the high fiber product by (2), proving the
needed consistency. If there are no low functions there is nothing
extra to prescribe.

Choose this extension on each high component. For each member $`i`$,
let $`d_i(\lambda)`$ be its value on the pullback of $`\lambda f_i`$.
This is additive in $`\lambda`$ and preserves all earlier assignments.
By comparison on each high equation it satisfies (4) there also.

Finally take all tops zero. Subtract from each mean bottom the element
representing the additive functional $`d_i`$ on its character group.
Equation (4) gives every character equation at zero, so the tuple
solves all rows.

## Growth

For $`r\ge3`$ take one prime at a time. If the largest projected
sort has order below $`p^3`$, the small-order argument gives width
$`r`$. Otherwise $`p\le n^{1/3}`$. With $`e`$ the smallest nonnegative
integer for which $`p^e`$ annihilates all projected bottoms, use
width $`r`$ for $`e=0`$ by taking top means. For $`e\ge1`$,
[the raw bound](central-affine.md#raw-splitting-with-only-t-full-rows)
$`p+\min(e,p)(r-1)`$ is $`O(r+n^{1/3})`$ when $`e<24`$ or $`p<7`$.
For $`e\ge24`$ and $`p\ge7`$ use the
[two-lattice refinement](two-lattices.md), giving the same order
with an absolute constant. For $`r=2`$ use the binary argument at
orders below $`p^5`$, and otherwise $`p\le n^{1/5}`$ so saturated level
$`p`$ costs at most $`2n^{1/5}`$ original variables. These bounds are
uniform in the prime, so they hold after recombination.

The matching lower bounds, including the choice of primes and
padding to a prescribed size, already hold in the
[vector space subclass](vector-growth.md#growth).
