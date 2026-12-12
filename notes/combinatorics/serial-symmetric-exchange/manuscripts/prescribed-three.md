# Serial symmetric exchange of a prescribed triple

**Theorem.** Let $`A,B`$ be bases of any finite matroid and let
$`X\subseteq A`$ have size three. One can exchange the three members of
$`X`$, in some order, for three distinct members of $`B`$, maintaining
both bases after each swap.

This proves the size-three case of
[Kotlar and Ziv, Conjecture 3.2](../references.md#prescribed-and-composite-exchanges).
Their Theorem 3.3 treats a prescribed pair. Three exchanges with the
first triple chosen as part of the solution were obtained for disjoint
bases in
[Kotlar, Theorem 3.4](../references.md#prescribed-and-composite-exchanges).
[McGuinness, Theorem 3.1](../references.md#prescribed-and-composite-exchanges)
treats a prescribed triple in binary matroids. Our assertion concerns
the prescribed prefix for arbitrary matroids. Extending it to the full
length required by [Gabow's conjecture](../README.md#the-open-problem)
remains open.

## Two matroids of rank three

Use the [projection to two matroids](finite-test.md#projection-to-two-matroids)
with $`k=3`$. In the occurrence restriction $`M`$ to $`A\sqcup B`$, set
```math
 P=M/(A-X),\qquad Q=M^*/(A-X).
```
Both have rank three on $`X\sqcup B`$ and $`X`$ is a basis of both.
A triple $`T`$ is a common basis exactly when $`(A-X)\cup T`$ and its
complement are bases of $`M`$. We seek a chain from $`X`$ to a common
basis in $`B`$, at each step replacing an element of $`X`$ by one of $`B`$.
There is at least one common basis in $`B`$ by
[Kotlar and Ziv, Lemma 3.1](../references.md#prescribed-and-composite-exchanges)
(or take $`B`$ itself in rank three).

A line in either rank-three matroid means a rank-two flat. We use
orthogonality in the following form.

> The complement of a $`P`$-line and the complement of a $`Q`$-line
> cannot meet in exactly one point.

For $`b\in B`$ its $`P`$-support is
the set of $`x\in X`$ such that $`X-x+b`$ is a $`P`$-basis, and likewise
for $`Q`$. It is the smallest subset of $`X`$ spanning $`b`$ in the
respective matroid, by the fundamental circuit. Call $`b`$ *visible* if
its two supports meet, and *active* if it belongs to a common basis
contained in $`B`$.

## A possible first element

There exists an active visible element. Orthogonality applied to the
two lines spanned by $`X-x`$ for any $`x\in X`$ gives a visible $`e\in B`$.
Suppose $`e`$ is inactive. In $`P/e,Q/e`$ on $`B-e`$ there is no common
independent pair. The simultaneous nonloops then have
rank at most one in one matroid. Indeed if two are independent in one
matroid, they are parallel in the other. Any further simultaneous
nonloop is independent of at least one of them in the first matroid
and so is parallel to both in the other.

Interchanging $`P,Q`$ if needed, let $`U=B\cap\operatorname{cl}_P(e)`$
and $`V=B-U`$, with $`r_Q(V+e)\le2`$. This last bound holds since every
element of $`V`$ is a nonloop in $`P/e`$, and among these all nonloops in
$`Q/e`$ lie in one parallel class. A common basis in $`B`$ contains one
member $`y`$ of $`U`$ and two of $`V`$, since $`r_P(U)=1`$ and $`r_Q(V)\le2`$.
Thus $`V`$ spans a $`Q`$-line $`F`$ excluding $`y`$. Some $`x\in X-F`$ is in
the $`Q`$-support of $`y`$, since $`X\cap F`$ cannot span $`y`$. Orthogonality
of the $`P`$-line spanned by $`X-x`$ with $`F`$ now requires an element of
$`U`$ outside that $`P`$-line. Every nonloop in $`U`$ is parallel in $`P`$ to
$`y`$, so $`x`$ lies in the $`P`$-support of $`y`$ as well.

## What a failure forces at every active visible element

Suppose there is no chain. Let $`b`$ be any active visible element, take
$`x`$ in both supports, and write $`X=\{x,i,j\}`$. The pair $`i,j`$ is a
basis in both $`P/b,Q/b`$. For nonloops in both contractions write
$`(i,j)`$ for the type parallel to $`i`$ in $`P/b`$ and to $`j`$ in $`Q/b`$,
and similarly for the other three ordered pairs of these two letters.

If $`b,u,v`$ is a common basis in $`B`$, then $`u,v`$ must have types
$`(i,j),(j,i)`$ in some order. Indeed neither $`u`$ nor $`v`$ can exchange
for the same one of $`i,j`$ in both contractions. Otherwise we could
start with $`x`$ for $`b`$, make that exchange, and finish at the given
triple. Each of $`u,v`$ therefore has disjoint nonempty supports on the
two-element basis $`i,j`$ in the contractions, forcing opposite types
by independence. In particular both types occur.

Any $`c\in B-b`$ that is a nonloop in both contractions and cannot
complete with $`b`$ to a common basis in $`B`$ must have type $`(i,i)`$
or $`(j,j)`$. Indeed it fails to form a common independent pair with
each of $`u,v`$ and hence is parallel to each of them in at least one
contraction. The two parallelisms must be in different contractions.
Both diagonal types cannot occur, since they would form a common
independent pair with each other.

Relabel $`i,j`$ so that $`(i,i)`$ is absent. Apply orthogonality to the two
lines spanned by $`b,j`$. Their complements both contain $`i`$. No element
of $`B`$ can lie outside both lines, by the type classification. Thus $`x`$
lies outside both. In particular $`X-i+b`$ is also a common basis.

Take $`u`$ of type $`(i,j)`$ and $`v`$ of type $`(j,i)`$ with $`b,u,v`$ a common
basis. The triple $`x,b,u`$ must fail in at least one matroid, or we
could start by replacing $`i`$ with $`b`$, then $`j`$ with $`u`$, and finish
at $`b,u,v`$. It succeeds in $`Q`$, since $`x`$ is outside the $`Q`$-line of
$`b,j`$. Thus $`x`$ is parallel to $`i`$ in $`P/b`$. Using $`v`$ in the same way
gives parallelism to $`i`$ in $`Q/b`$. We conclude that

* the two supports of $`b`$ coincide and are exactly $`\{x,i\}`$,
* some $`d\in B-b`$ has type $`(j,j)`$, by orthogonality of the lines
  spanned by $`b,i`$, whose complements now contain $`j`$ but exclude $`x`$.

The support conclusion holds for **every** active visible element,
with its own two indices.

## A contradiction from two further lines

Fix $`b,x,i,j,d`$ as above. Every $`u`$ of type $`(i,j)`$ is parallel to
$`j`$ in $`Q`$ itself. To see this, $`u`$ is active, since it completes with
$`b`$ and any element of type $`(j,i)`$. In $`P`$ it lies on the line of
$`x,i`$ and has nonempty support there. In $`Q`$ it lies on the line of
$`b,j`$ and is not parallel to $`b`$. Unless it is parallel to $`j`$,
its $`Q`$-support is all of $`X`$. Indeed that line meets the lines of
$`x,j`$ and $`i,j`$ only in the parallel class of $`j`$ up to loops, and it
meets the line of $`x,i`$ only in the class of $`b`$ up to loops. This
would make $`u`$ active and visible with unequal supports. Likewise every
element of type $`(j,i)`$ is parallel to $`j`$ in $`P`$.

Now apply orthogonality to the $`P`$-line of $`b,j`$ and the $`Q`$-line
of $`x,j`$. The only element of $`X`$ outside both is $`i`$, so there is
$`f\in B`$ outside both. It is a nonloop in $`P/b`$. If also a nonloop
in $`Q/b`$, the classification forces type $`(i,j)`$, already shown to
be parallel to $`j`$ in $`Q`$. Hence $`f`$ is parallel to $`b`$ in $`Q`$.
Interchanging $`P,Q`$ gives $`g\in B`$ outside the $`Q`$-line of $`b,j`$ and
parallel to $`b`$ in $`P`$.

But $`d,f,g`$ is now a common basis. In $`P`$, $`d,g`$ span the line of
$`b,j`$ and $`f`$ lies outside. In $`Q`$, $`d,f`$ span that line and $`g`$ lies
outside. The element $`d`$ is active and its support in each matroid
is either $`\{j\}`$ or $`X`$, by the same line calculation. It is visible
and neither support has size two. This is the desired contradiction.
