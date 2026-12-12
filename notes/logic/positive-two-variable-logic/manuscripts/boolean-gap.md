# A monotone Boolean combination with no positive definition

For [positive-fragment membership](../README.md#positive-fragment-membership) let $`\mathcal C`$ be the
predicate-positive two-variable fragment with order, successor
and their structural complements, and $`\mathcal B`$ its Boolean
closure.

**Theorem.** A monotone language over a single predicate can
belong to $`\mathcal B`$ without belonging to $`\mathcal C`$.
It can also have a positive definition with three variables.

In particular, even for disjoint upward and downward closed
ordinary two-variable inputs, Boolean separation can hold when
positive separation fails. Use the language and its complement.
The [positive separation algorithm](simultaneous.md) under
these promises does not by itself decide Boolean separation.

## Three predicates

Use predicates $`p,q,r`$. A **clash** is a position with $`r`$
and at least one of $`p,q`$. Accept if a clash occurs. Otherwise
reject if any letter is empty. The remaining alphabet is

```math
A=\{p\},\qquad B=\{q\},\qquad
                V=\{p,q\},\qquad R=\{r\}.
```

Accept if there is a scattered sequence $`V,R,V`$. Otherwise
accept precisely when each maximal run without $`R`$ has a bit
common to all its positions, either $`p`$ or $`q`$. Call the
language $`L`$.

The language is monotone. After the first two tests, the only
possible strict increases avoiding a clash change $`A`$ or $`B`$
to $`V`$. These preserve both ways to accept. In fact $`L`$ is
positive with three variables even with order alone. The clash
test, universal nonemptiness test and scattered-sequence test
are positive. In the last test it suffices to require at every
$`x<y`$ the disjunction of

```math
\begin{aligned}
 &r(x),\quad r(y),\quad \exists z\,(x\lt z\land z\lt y\land r(z)),\\
 &p(x)\land p(y),\qquad q(x)\land q(y).
\end{aligned}
```

Indeed a run fails exactly when it contains both $`A`$ and $`B`$.

## A Boolean combination of positive two-variable tests

The first three tests are already in $`\mathcal C`$, using
$`p(x)\land q(x)`$ for $`V(x)`$ and alternating variable names
in the scattered test. Assume they have not settled the answer.
Use the positive unary test

```math
T(x)=\exists y\big(\mathrm{succ}(x,y)\land
 ((p(x)\land q(y))\lor(q(x)\land p(y)))\big).
```

In a run with no $`V`$, a change between $`A`$ and $`B`$ is
detected by this test. If $`V`$ never occurs, accept exactly
when $`\exists x\,T(x)`$ is false.

Otherwise all occurrences of $`V`$ are in a single run, since
$`V,R,V`$ is absent. Outside that run use the positive test

```math
\begin{aligned}
 E(x)={}&r(x)\\
 &{}\lor\exists y\,(x\lt y\land r(y)\land
                  \exists x\,(y\lt x\land V(x)))\\
 &{}\lor\exists y\,(y\lt x\land r(y)\land
                  \exists x\,(x\lt y\land V(x))).
\end{aligned}
```

It holds exactly at the positions outside the run containing
$`V`$. Accept if $`\exists x\,(T(x)\land E(x))`$ is false and
at least one of the following two positive tests holds.

```math
\forall x\,(E(x)\lor p(x)),\qquad
             \forall x\,(E(x)\lor q(x)).
```

The first requirement excludes changes in every other run,
and the displayed alternatives decide the remaining one.
Thus $`L\in\mathcal B`$.

## No positive two-variable definition

Fix any [window radius](successor-membership.md#window-encoding)
$`h\ge1`$ and order-only rank $`k\ge1`$. Take $`M>2h+2`$ and
$`N\ge k+2`$. Write

```math
W=A^M R^M B^M R^M,\qquad Z=A^M V^M B^M R^M .
```

Then $`x=W^{2N}`$ belongs to $`L`$ whereas $`y=W^N Z W^N`$ does not.

The window word $`D_h(y)`$ is obtained from $`D_h(x)`$ by an
insertion at its middle cut, since $`Z`$ has the same long
prefix and suffix as $`W`$. Every inserted label is above some
window of the periodic repetition of $`W`$. Near the new $`A,V`$
boundary use the constant $`A`$ window, near $`V,B`$ use the
constant $`B`$ window, and within $`V`$ either suffices. All other
windows already occur in the periodic word.

The middle cut of $`D_h(x)`$ has at least $`k`$ complete passes
over that periodic window alphabet on either side. Inserting
the indicated lower labels therefore preserves ordinary
two-variable rank $`k`$ by the
[middle-factor lemma](separation.md#approximating-ordinary-rank-equivalence).
This gives a formal representative of $`D_h(x)`$ below $`D_h(y)`$,
so every positive order-only test at rank $`k`$ transfers. Since
$`h,k`$ were arbitrary, the window translation gives $`L\notin\mathcal C`$.

## One predicate

Use the [binary block code](graph-hardness.md#a-binary-code-and-arbitrary-directed-graphs)
and the two [validity conditions](graph-promises.md#keeping-the-promises-in-the-binary-reduction).
Recall that for block length $`\ell`$ the code is
$`1110\,b_1 0\,b_2 0\,b_3 0`$ and a start begins three ones.
Condition 1 requires every position to have a start at it or
within the preceding $`\ell-1`$ positions, and the last position
if present to have a start exactly $`\ell-1`$ positions earlier.
Condition 2 forbids distinct starts at distance below $`\ell`$
and ones at mandatory zero offsets from a start. Together
these characterize valid encodings. Condition 1 and the
failure of condition 2 are both positive two-variable tests.

Require condition 1 and either failure of condition 2 or
membership of the decoded word in $`L`$. This is monotone,
since between valid encodings bitwise increase can only
increase the data bits. It belongs to $`\mathcal B`$ since
on valid encodings all the positive tests translate positively
by restricting to block starts and using fixed offsets for
letters and the next block. A nonstart is recognized positively
by a start at one of the preceding $`\ell-1`$ offsets. The same
translation of the three-variable order-only test gives a
positive three-variable definition.

Conversely a positive two-variable definition on the binary
words would pull back positively through the code. Represent
each variable by its original position and a fixed offset.
Split a quantifier into the finitely many cases of this offset.
Order is lexicographic, and successor and its complement are
tested by the offsets and the original equality, successor
and their complements. A bit is a constant or a predicate
of the original letter. The pullback would define $`L`$ in
$`\mathcal C`$, which is impossible.
