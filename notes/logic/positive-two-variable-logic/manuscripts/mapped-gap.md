# Reducing separation by positive maps on words

For [positive-fragment membership](../README.md#positive-fragment-membership), write $`\mathcal C`$ for the
predicate-positive two-variable languages with order, successor
and their structural complements. Let $`X,Y\subseteq\Sigma^*`$ be
disjoint regular languages, $`\Sigma=2^P`$ for $`P`$ finite, and put
$`W=\Sigma^*\setminus(X\cup Y)`$. We seek $`S\in\mathcal C`$ containing
$`X`$ and disjoint from $`Y`$. Write $`u\preceq v`$ for letterwise inclusion
at equal length.

Here is a sufficient condition for **decidability**. Some examples
have exponential growth on all three parts $`X,Y,W`$. A failed
condition makes no prediction about separability.

## One map

A map $`f`$ is specified by one positive two-variable formula per
output bit, evaluated at the same position in the input with the
signature above. In particular $`f`$ preserves length. By substitution
$`f^{-1}(S)`$ lies in $`\mathcal C`$ whenever $`S`$ does. The other
variable name may be bound locally within the substituted test.
The synchronous graph of $`f`$ is effectively regular by checking the
formulas against the output bits, using ordinary negation in the
automaton construction.

Suppose $`f(X)\subseteq X`$, $`f(Y)\subseteq Y`$, and
$`W\cap\operatorname{im}(f)`$ is **bounded**, meaning contained in
some fixed expression $`v_1^*\cdots v_l^*`$. Then separation is decidable.
Indeed apply the [recursion on bounded expressions](bounded-gap.md#covering-the-unclassified-words)
to such an expression $`D`$ with the original $`X,Y`$. At any stage
its negative certificate excludes every separator by stabilization,
whether or not $`D`$ covers $`W`$. Otherwise we obtain $`A,C\in\mathcal C`$
satisfying

```math
A\cap Y=\varnothing,\qquad X\subseteq C,\qquad
                          D\cap C\subseteq A .                \tag{1}
```

Test the regular language

```math
f^{-1}(A\cup(C\cap X))
```

for [membership in $`\mathcal C`$](successor-membership.md).
It separates the inputs as sets. If a separator $`S\in\mathcal C`$
exists, replacing $`X`$ inside the expression by $`S`$ gives the
same language. Indeed agreement holds throughout the image of
$`f`$, using (1) on the unclassified words. This proves necessity
as well as sufficiency of the test.

For example take binary words. Keep a one just when it has a
neighboring one and turn every other position into zero. This
positive map is idempotent since it retains precisely the runs of
ones of length at least two. Let $`Y`$ consist of words with output
in $`0^*`$ and $`X`$ of those with some output one beyond position
two. Then $`Y`$ is downward closed, $`X`$ upward closed and
$`W\cap\operatorname{im}(f)=11\,0^*`$. Yet $`W`$ contains
$`110(00+10)^*`$ where $`+`$ denotes union. The first input contains
$`111\Sigma^*`$ and the second contains $`(00+10)^*`$. No monotone
letter substitution works here, since the identity has unbounded
gap in its image and neither constant preserves both inputs.

## A decidable condition for a finite family

Fix $`r\ge0`$ and maps $`f_1,\ldots,f_t`$ of the indicated form, $`t\ge1`$.
A map may preserve only one input, or neither. Compute the index sets

```math
J=\{j:f_j(X)\subseteq X\},\qquad
        I=\{i:f_i(Y)\subseteq Y\}.
```

Write

```math
a_i(w)=[f_i(w)\in X],\qquad b_i(w)=[f_i(w)\notin Y].
```

Thus $`a(w)\le b(w)`$ in the Boolean cube.

**Condition.** There are a bounded expression $`D`$ and languages
$`K_u\in\mathcal C_r`$ for $`u\in\{0,1\}^t`$, that is, positive
two-variable order tests on [windows of radius $`r`$](horn.md),
with the following properties.

1. $`K_u\subseteq K_v`$ for $`u\le v`$.
2. Each $`w\in X`$ lies in $`K_{a(w)}`$, and each $`w\in Y`$ lies
   outside $`K_{b(w)}`$.
3. For every $`w\in W`$ either

```math
[w\in K_{a(w)}]=[w\in K_{b(w)}]
```

   or for some $`j\in J`$, $`i\in I`$ and $`z\in D`$ we have

```math
f_j(w)\preceq z\preceq f_i(w).         \tag{2}
```


**Theorem.** For the given maps and radius the condition is
decidable. If it holds, separation of $`X`$ from $`Y`$ in the **full**
class $`\mathcal C`$ is decidable and positive answers are constructive.
The radius limits only the auxiliary tests. One can also enumerate
families and radii under the promise some choice works.

Indeed the first two requirements are [Horn rules](horn.md)
using the regular classes of $`a,b`$ and input membership.
For the third, split $`W`$ by $`a,b`$ and on each part impose
$`K_b\subseteq K_a`$ except when (2) holds. The possible $`z`$ for
one pair $`j,i`$ are exactly the spellings of the sequence of
letter intervals between the two outputs. An incompatible pair
of letters gives the empty subset. These sequences are computed
synchronously since the maps have regular graphs. Apply the
[bounded exception corollary](escape.md#horn-systems-with-a-bounded-exception)
to decide the condition and recover witnesses. This includes the
case of no pairs.

Now apply the same recursion to $`D`$ as for one map. On success use
$`A,C`$ from (1) and put

```math
A'=\bigcup_{i\in I} f_i^{-1}(A),\qquad
       C'=\bigcap_{j\in J} f_j^{-1}(C).
```

The empty union is $`\varnothing`$ and the empty intersection is
$`\Sigma^*`$. We have $`A'\cap Y=\varnothing`$ and $`X\subseteq C'`$.
Moreover any $`w`$ satisfying (2) belongs to $`A'`$ or lies outside
$`C'`$. For if $`w\in C'`$, monotonicity gives $`z\in C`$, then (1)
gives $`z\in A`$, then monotonicity gives $`f_i(w)\in A`$.

The regular candidate is

```math
L=A'\cup\big(C'\cap\{w:w\in K_{a(w)}\}\big).         \tag{3}
```

Requirements 1 and 2 show that it separates $`X,Y`$ as sets.
If $`S\in\mathcal C`$ is any separator, set
$`s_i(w)=[f_i(w)\in S]`$. Since $`a\le s\le b`$, substituting $`s`$
for $`a`$ in (3) preserves the answer by the three requirements
and the preceding observation. But

```math
\{w:w\in K_{s(w)}\}
      =\bigcup_{u\in\{0,1\}^t}
           \left(K_u\cap\bigcap_{i:u_i=1} f_i^{-1}(S)\right)
```

lies in $`\mathcal C`$ by positivity and substitution. Hence
membership of (3) in $`\mathcal C`$ is necessary and sufficient.
This proves the theorem. $`\square`$

## Special cases

For one map preserving both inputs take $`K_0=\varnothing`$ and
$`K_1=\Sigma^*`$. Then the only exception needed is for
$`f(w)\in W`$. In fact the hypothesis of the one-map argument can
itself be tested by the [path theorem](escape.md).
Use an automaton for $`W\cap\operatorname{im}(f)`$ with a single tape
emitting singleton sets of its letters and no counters. The failure
of universal avoidance means precisely boundedness.

More generally one may take $`[w\in K_u]=T(u)`$ for a monotone
Boolean function $`T`$ with $`T(0)=0,T(1)=1`$. If all maps preserve
both inputs, only words with $`T(a)\ne T(b)`$ in $`W`$ need attention.
An output in $`D`$ at any one coordinate suffices by using $`j=i`$ in
(2). Two different coordinates can work even if all individual
projections have exponential growth.

For the latter observation use predicates $`p,q,u,v`$. Let $`X`$ consist
of the nonempty words with $`p,q`$ everywhere and let $`Y`$ consist
of words with $`p`$ nowhere. In both maps put $`p`$ everywhere just
when some input position has $`p`$, and put $`q`$ everywhere just
when all input positions have both $`p,q`$. Map 1 preserves $`u`$
and erases $`v`$. Map 2 sets $`u`$ everywhere and preserves $`v`$.
The maps preserve both inputs and send $`W`$ into $`W`$. On $`W`$
both outputs have $`p`$ everywhere and $`q`$ nowhere. Each image of
$`W`$ has at least $`2^n`$ words of each length $`n\ge1`$, by varying
the retained predicate. A product of fixed stars contains only
polynomially many words at each length by counting exponent tuples.
Yet for the single letter $`c=\{p,u\}`$,
$`f_1(w)\preceq c^{|w|}\preceq f_2(w)`$ throughout $`W`$.
Thus $`D=c^*`$ works for (2).
