# Gluing at a common block and restricting by terms

Use [stable families on blocks](taylor-bound.md#setup-and-operations-on-families)
as in the Taylor bound. Use the same
width $`k\ge1`$ and list of coefficient rings throughout. The rings here are commutative and the list may be empty. Terms have a common signature and no parameters.

## Gluing

Suppose two instances share precisely the variables in $`H`$ and in
each instance $`H`$ lies in one block. Identify those two blocks and
keep all other blocks distinct. Suppose the two instances have stable
families $`S_1,S_2`$ with the same set $`D`$ of surviving assignments on
$`H`$. Then their union has a stable family restricting to the original
families, at the same width.

On a context contained in one instance use that instance's set. For
a mixed context $`U`$, which uses a private variable of each instance,
write $`U_i`$ for its part in instance $`i`$. Then $`U_i\cup H`$ is still
a context there. Indeed if $`U`$ misses the identified block, the other
side uses at least one block of its own. Use all compatible unions
of members of $`S_i(U_i\cup H)`$ agreeing on $`H`$, restricted back to
$`U`$. Restriction and extension follow by retaining the same assignment
on $`H`$ when extending mixed tuples. To extend from just one side into
a mixed context, first extend on that side including $`H`$, then extend
the chosen assignment of $`H`$ on the other side. All visible rows are
legal.

Here are the witnesses, for each ring separately. Write
$`\mu_i(U_i,h)`$ for the table on $`U_i\cup H`$ of a witness on side $`i`$,
restricted to entries with $`H=h`$. In a tensor product of the two
restricted tables at the same $`h`$, take compatible unions and project
onto $`U`$. Marginalization between mixed contexts commutes with this
product at fixed $`h`$.

Given witnesses $`\mu_i`$ on their respective sides with the same
marginal $`a_h=\mu_i(H)(h)`$, choose witnesses $`\nu_i^h`$ on each
side pinned at $`h`$ on $`H`$. On each side use $`\mu_i`$ and on mixed
contexts use

```math
\sum_{h\in D}\bigl(
      \mu_1(U_1,h)\otimes \nu_2^h(U_2,h)
     +\nu_1^h(U_1,h)\otimes \mu_2(U_2,h)
     -a_h \nu_1^h(U_1,h)\otimes\nu_2^h(U_2,h)
                \bigr).
```

On projecting to the first side the first term gives the required
table since $`\nu_2^h`$ has mass one at $`h`$ on $`H`$. The second and
third cancel since $`\mu_2`$ has mass $`a_h`$ there. Projection to the
other side is symmetric. The correction terms allow arbitrary signed
entries above a zero marginal.

For a pin on side 1 take $`\mu_1`$ at that pin and use
$`\mu_2=\sum_h a_h\nu_2^h`$. These agree on $`H`$ and its subsets and
the pin holds on side 1. Interchange the sides for a pin on side 2.

For a mixed pin on $`V`$ choose an extension in its defining product
with common value $`b`$ on $`H`$. Take witnesses $`\mu_i`$ at the resulting
pins on $`V_i\cup H`$, so $`a_h=[h=b]`$, and choose $`\nu_i^b=\mu_i`$.
At $`V`$ the summands with $`h\ne b`$ are zero by the joint pins on
$`V_i\cup H`$, and the remaining summand gives the required point
mass. This proves gluing.

## A finite combinatorial fact

For every finite nonempty alphabet $`A`$, number of colors $`c\ge1`$
and dimension $`d\ge1`$, every $`c`$-coloring of $`A^N`$ for sufficiently
large $`N`$ has a monochromatic combinatorial subspace of dimension
$`d`$. Such a subspace is specified by fixed letters at some positions
and a partition of all other positions into $`d`$ nonempty parts.
Fill each part by one freely chosen letter, the same at all its
positions.

Here is a proof of this finite Hales–Jewett statement. The case of
one letter is immediate. For distinct letters $`a,b`$, first obtain
a subspace of any desired dimension $`m`$ on which exchanging $`a`$ and
$`b`$ in any one free variable does not change the color, at arbitrary
settings of the other variables. Split the word, fixing surplus
positions, into $`m`$ intervals of lengths

```math
N_j=c^{|A|^{N_1+\dots+N_{j-1}+m-j}} .
```

Treat them in order $`j=m,m-1,\ldots,1`$. For each of the $`N_j+1`$
words $`a^u b^{N_j-u}`$ record the colors simultaneously at all
assignments to earlier positions and later free variables.
Two records agree by the length choice. Keep their common letters
and make their differing interval the $`j`$-th free variable.
This gives the asserted insensitivity. Now take $`m`$ large enough
for dimension $`d`$ on $`A\setminus\{b\}`$ by induction. The resulting
monochromatic subspace stays monochromatic on restoring $`b`$ by
insensitivity. Composing subspace specifications gives a subspace
specification.

## Restriction by a common term

Let $`S`$ be a stable family closed under the operations. For each of
finitely many designated contexts $`H`$ choose $`Y_H\subseteq S(H)`$.
Suppose for arbitrarily large $`N`$ there is a common $`N`$-ary term $`t`$
such that for every designated $`H`$,

```math
t(a_1,\ldots,a_N)\in Y_H
        \qquad\text{whenever }\{a_1,\ldots,a_N\}=S(H).
```

Terms act coordinatewise on each context. Then there exists a stable
subfamily at the same width with all designated sets contained in
$`Y_H`$. No closure property of this subfamily is required.

For a fixed $`N,t`$ and positive $`d`$ let $`S_d(U)`$ consist of all
values in $`S(U)`$ at which $`t`$ is constant on some $`d`$-dimensional
combinatorial subspace of $`S(U)^N`$. Restriction preserves this
property since $`S(U)\to S(V)`$ is onto when $`V\subseteq U`$. Also
$`S_d(U)`$ decreases with $`d`$. When $`d\ge |S(H)|`$ we have
$`S_d(H)\subseteq Y_H`$ by filling the free variables surjectively.

For every $`d`$ we give a finite $`D(d)>d`$, independent of $`N,t`$, with
two properties.

* Every element of $`S_{D(d)}(V)`$ extends into $`S_d(U)`$ for
  $`V\subseteq U`$.
* For each such pin on $`V`$ there are compatible mass-one tables
  supported on $`S_d`$ and pinned at the given value.

For extension, take the witnessing subspace at $`V`$. Lift each fixed
letter to $`S(U)`$, and let the $`D(d)`$ free variables range over
$`S(U)`$. Color this cube by the output of $`t`$. For sufficiently large
$`D(d)`$ the combinatorial fact gives a monochromatic subspace of
dimension $`d`$. Its output still projects to the original pin.

For the tables let $`A`$ be the disjoint union of all $`S(W)`$, with
letters $`(W,b)`$ tagged by the context. Start with the same witnessing
subspace at $`V`$ and its $`D(d)`$ free variables. Color $`A^{D(d)}`$ by
a finite vector of outputs of $`t`$. Include a coordinate for each
context $`U`$ and every pair of maps

```math
\phi:S(V)\to S(U),\qquad
       \psi:A\to S(U),\qquad \psi(U,b)=b\quad(b\in S(U)).
```

In this coordinate replace each fixed letter $`a`$ by $`\phi(a)`$, and
use $`\psi`$ on the letters filling the free variables. The number of
colors is bounded independently of $`N,t,D(d)`$ since the index set of
maps and all output alphabets are fixed. Take $`D(d)`$ large enough
for a monochromatic subspace of dimension $`d`$ in this coloring.
Use any one word in that subspace.

For each $`a\in S(V)`$ take one original witness pinned at $`a`$ on $`V`$,
and independently for each tagged letter $`(W,b)`$ take one original
witness pinned at $`b`$ on $`W`$. Push the product through $`t`$ using
the chosen word on the free variables and the indicated fixed
letters on the other positions. Reuse the same input everywhere the
same fixed letter occurs, and likewise everywhere the same tagged
letter occurs. This gives compatible tables of mass one. At $`V`$
the fixed letters have the required values, and the free variables
can take any values without changing the output, so the pin is met.

At $`U`$ each contributing choice specifies maps $`\phi,\psi`$ as above.
Indeed the tagged witnesses for $`U`$ give their prescribed letters
there. The corresponding output is constant on the monochromatic
subspace, and $`\psi`$ is onto. Varying its $`d`$ free letters therefore
shows that this output lies in $`S_d(U)`$. This proves both properties,
taking one bound for the finitely many choices of contexts.

Finally start with $`d_0\ge\max_U|S(U)|`$ and iterate
$`d_{j+1}=D(d_j)`$ for more than $`\sum_U|S(U)|`$ steps. Take $`N`$ so
large that even the last sets are nonempty by the combinatorial
fact applied to the output coloring on each $`S(U)^N`$. Some consecutive
levels agree on every context by monotonicity. Their common sets
are the required stable subfamily by the two properties.

## The alternative of a subdirect relation

If the term for a fixed sufficiently large $`N`$ does not exist, there
is a compatible relation $`L`$ on copies of the designated contexts,
subdirect onto each copy of $`S(H)`$, that avoids the product of the
corresponding $`Y_H`$. Indeed take one copy for every $`H`$ and every
surjective word of length $`N`$ on $`S(H)`$. Use those words as rows of
a matrix, and generate $`L`$ by its $`N`$ columns. Each projection is
onto by surjectivity of the word. Each element of $`L`$ is the
evaluation of a single term on the columns, proving avoidance.

Suppose each designated $`H`$ is contained in one block. Use fresh
copies of all the variables of these contexts in one root block and
impose $`L`$ there as a single row, with its set of projections and
point-mass witnesses. At each copy of $`H`$, attach a fresh instance
with stable family having restriction exactly $`S(H)`$ and all
solutions projecting into $`Y_H`$. Each attachment is possible by
gluing. The resulting instance has a stable family at the same
width, and has no solution. All old arity bounds counted in blocks
are retained. In particular one can attach copies of a weakening
with the inherited stable family when its solution projections
are the designated targets.

## Simultaneous least ideals in congruence classes

Fix a common WNU operation $`w`$ of arity $`s\ge3`$. A nonempty set $`I\subseteq A`$
is a $`w`$-ideal if an input in $`I`$ forces the output of $`w`$ into $`I`$,
independently of the other entries.

On any nonempty finite $`A`$ let $`J(A)`$ consist of the values of constant unary
polynomials of $`w`$ with parameters in $`A`$ admitting an expression in which the
argument $`x`$ occurs syntactically. This is nonempty. Among unary polynomials
with such an expression minimize the image size. An idempotent positive power
$`e`$ of a minimizer is again such a minimizer. On $`K=e(A)`$ the operation
$`u=e\circ w`$ is an idempotent WNU. Every one-place translation of $`u`$ on $`K`$
is bijective. Indeed precomposing that place with $`e`$ and fixing the others at
parameters in $`K`$ gives an eligible unary polynomial with image contained in
$`K`$, so the image is $`K`$.

Fix $`b\in K`$. In the expression $`g_0(x)=b`$,
$`g_{i+1}(x)=u(g_i(x),e(x),\ldots,e(x))`$ the first argument is iterated under
the same permutation of $`K`$ for each fixed $`x`$. Consequently $`g_{|K|!}(x)=b`$
for every $`x\in A`$, and the expanded polynomial has an occurrence of $`x`$. This
gives the desired constant.

Substitution into any one position proves that $`J(A)`$ is a $`w`$-ideal. Every
nonempty $`w`$-ideal contains it, by evaluating $`x`$ in that ideal and following
an occurrence up the expression. A surjection of algebras maps the least ideal
onto the least ideal, since images and inverse images under a surjection
preserve the ideal condition.

Every point in the least ideal is accessible from any starting
point by a chain of one-place translations with parameters. The
accessible set is a nonempty ideal since we may put any accessible
element in the moving place.

**Lemma.** For any finite nonempty algebra $`A`$ with this signature
and any list of congruences $`\theta_i`$ on it, some $`a\in A`$ belongs
to $`J([a]_{\theta_i})`$ for every $`i`$.

We use [Barto and Kozik's absorption theorem](../references.md#bk12),
Theorem 2.3 in version 3. A subalgebra
absorbs the algebra if some term takes values in the subalgebra when
all but at most one of its inputs belong there. A finite algebra with
no proper nonempty absorbing subalgebra is called absorption-free.
A linked subdirect relation between two finite absorption-free
algebras in the same idempotent locally finite Taylor variety is their
full product. Here linked means that the bipartite graph of the
relation is connected.

Induct on $`|A|`$, the singleton case being immediate. It suffices to
find a proper nonempty subalgebra $`B`$ meeting $`J(K)`$ for every
$`\theta_i`$-class $`K`$ it meets. Indeed $`J(K)\cap B`$ is then a nonempty
ideal of $`K\cap B`$, giving $`J(K\cap B)\subseteq J(K)`$. Apply induction
to the restricted congruences on $`B`$.

If $`A`$ has a proper nonempty absorbing subalgebra $`B`$, take it.
For a class $`K`$ meeting it, evaluate a witnessing term with one
input in $`J(K)`$ in a position that occurs in the term, and all
others in $`K\cap B`$. The output lies in $`B`$ by absorption and in
$`J(K)`$ by following that occurrence in the term.

Otherwise choose a maximal proper congruence $`\sigma`$ on $`A`$ and
take any $`\sigma`$-class for $`B`$. For $`\theta_i\le \sigma`$ every
class meeting $`B`$ is contained in $`B`$. For $`\theta_i\not\le\sigma`$
we have $`\theta_i\vee\sigma=1`$. Hence the image

```math
A\longrightarrow A/\theta_i\times A/\sigma
```

is linked and subdirect. Chains of $`\theta_i`$- and $`\sigma`$-steps
connect any elements of $`A`$, giving walks between their edges in
the bipartite graph. Both quotients are absorption-free since inverse
images of absorbing subalgebras absorb. They lie in the idempotent
Taylor variety generated by $`A`$, locally finite because there are
only finitely many term functions of each fixed arity on $`A`$. The
absorption theorem gives the full product. Thus any $`\theta_i`$-class
$`K`$ maps onto $`A/\sigma`$. Its least ideal maps onto the least ideal
of $`A/\sigma`$, which is the whole quotient by absorption-freeness.
In particular $`J(K)`$ meets $`B`$. This proves the lemma.

For a subdirect relation $`L\le\prod_i D_i`$ compatible with $`w`$ and
congruences $`\tau_i`$ on the sorts, apply the lemma to $`L`$ with the
pullbacks of $`\tau_i`$. Each class for the $`i`$-th pullback projects
onto the corresponding $`\tau_i`$-class. Therefore some $`b\in L`$
satisfies

```math
b_i\in J([b_i]_{\tau_i})
                        \qquad\text{for every }i .
```

In particular, if each $`Y_i\subseteq D_i`$ contains the least ideals
of all classes of its $`\tau_i`$, no subdirect relation on copies of
these domains can avoid the product of these targets. Taking the
generated relation of the preceding alternative gives the terms
required by the common-term restriction.
