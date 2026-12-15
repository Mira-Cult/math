# Quantifier rank can grow under positive preservation

The [order-only theorem](order.md) provides a polynomial rank bound for
each fixed alphabet in [order-only preservation](../README.md#order-only-preservation). Already on a
binary alphabet no linear bound can work.

**Theorem.** Fix $`p\ge 1`$ unary predicates $`P`$ and put $`s=2^p`$. For
every $`q\ge 2`$ there is a monotone language of ordinary two-variable
rank at most $`q`$ for which every predicate-positive two-variable
definition has rank strictly greater than


```math
\left\lceil\frac12\binom{q+s-2}{s}\right\rceil.
```


In particular the worst required rank is $`\Omega_s(q^s)`$ for each fixed
$`s`$. At fixed $`q\ge 3`$ the lower bound grows at least exponentially in
the number of predicates.

## Words with short comparison formulas

Order the letters $`c_0,\ldots,c_{s-1}`$ by a linear extension of inclusion.
Thus $`c_0=\varnothing`$ and $`c_{s-1}=P`$. Compare words lexicographically,
treating the end as larger than all letters. For $`1\le b\le s`$ put


```math
W(1,b)=\epsilon,\qquad
W(t,b)=c_0 W(t-1,1)\;c_1 W(t-1,2)\cdots c_{b-1}W(t-1,b)
\quad(t\ge 2).
```


Over the first $`b`$ letters all three comparisons with $`W(t,b)`$ have
ordinary two-variable definitions of rank at most $`t`$. For $`t=1`$ test
emptiness. For $`t\ge2`$ let $`H_i`$ test letters at least $`c_i`$, with $`H_b`$
constantly false on this alphabet. For each $`i<b`$, test whether there is
a first $`H_i`$ and whether its letter is $`c_i`$. This costs rank at most
two. The block after this first occurrence and before the first $`H_{i+1}`$
is defined by the unary guard


```math
\big(\exists y\,(y\lt x\land H_i(y))\big)\land
\big(\forall y\,(y\le x\ \longrightarrow\ \neg H_{i+1}(y))\big).
```


It uses only letters among the first $`i+1`$. Relativize the comparison
formulas for $`W(t-1,i+1)`$ to this guard. This adds at most one to rank,
since inside the guard the other variable can be rebound locally.

Read the results from left to right. When the previous pieces agree,
the next separator is the expected $`c_i`$, a larger letter or the end.
The last two make the input larger. After a correct separator a difference
in the following block decides the comparison, since its next boundary,
whether a larger letter or the end, outranks every letter inside the
block. If all separators and blocks agree, the words are equal. This
finite decision tree uses just Boolean combinations of the indicated
tests, proving the rank bound.

Let $`u=W(q,s)`$ and accept all words at least $`u`$. This is monotone
because adding predicates raises the first changed letter. The number
$`B`$ of empty letters in $`u`$ is $`\binom{q+s-2}{s}`$. Indeed
$`B(2,b)=1`$ and $`B(t,b)=1+\sum_{i=1}^b B(t-1,i)`$ for $`t>2`$.
Similarly $`N=|u|=\binom{q+s-1}{s}-1`$.

## An order-preserving response to each new choice

For any word $`u`$ of length $`N`$ with $`B\ge1`$ empty labels, put
$`v=uP^N`$, appending $`N`$ full labels. We prove that every positive
two-variable sentence of rank at most $`R=\lceil B/2\rceil`$ true on
$`u`$ is true on $`v`$. This proves the theorem because the proper extension
$`v`$ is lexicographically smaller than $`u`$.

Use one-based indices. For $`0\le r<R`$, let $`L_r,H_r`$ be the positions
of the $`r`$-th empty letter from the left and right respectively, with
$`L_0=0,H_0=N+1`$. There is an empty letter strictly between them since
$`B\ge2r+1`$. Relate $`x`$ in $`u`$ to $`y`$ in $`v`$ at level $`r`$ when


```math
x\le y\le x+N,\qquad u_x\subseteq v_y,\qquad
y>x\Rightarrow x>L_r,\qquad y\lt x+N\Rightarrow x\lt H_r.
```


Both projections cover every position. Given $`x`$, use $`y=x`$ if $`x<H_r`$
and $`y=x+N`$ otherwise. For $`y<H_r`$ take $`x=y`$, and for $`y>N+L_r`$ take
$`x=y-N`$. For the remaining $`y`$, take an empty letter strictly between
$`L_r`$ and $`H_r`$.

For $`1\le r<R`$ abbreviate $`L=L_r,H=H_r,L'=L_{r-1},H'=H_{r-1}`$.
Thus $`L'<L<H<H'`$. From a related pair at level $`r`$, any position chosen
on either side can be matched in the same relative order at level $`r-1`$.

* If $`x'<x`$, take $`y'=x'`$ for $`x'<H'`$ and $`y'=x'+N`$ otherwise. In the
  latter case $`x>H`$, so $`y=x+N`$.
* If $`x'>x`$, take $`y'=x'+N`$ for $`x'>L'`$ and $`y'=x'`$ otherwise. In the
  latter case $`x<L`$, so $`y=x`$.
* If $`y'<y`$, take $`x'=y'-N`$ for $`y'>N+L'`$ or $`x'=y'`$ for
  $`y'<\min(x,H')`$. Otherwise take $`x'=L`$. Indeed $`x>L`$, since $`x\le L`$
  would force $`y=x`$ and the second case. Thus
  $`L<\min(x,H')\le y'\le N+L'<N+L`$, and $`u_L=\varnothing`$.
* If $`y'>y`$, take $`x'=y'`$ for $`y'<H'`$ or $`x'=y'-N`$ for
  $`y'>N+\max(x,L')`$. Otherwise take $`x'=H`$. Indeed $`x<H`$, since $`x\ge H`$
  would force $`y=x+N`$ and the second case. Thus
  $`H<H'\le y'\le N+\max(x,L')<N+H`$, and $`u_H=\varnothing`$.

An equality move keeps the pair, since the relations decrease with $`r`$.
At a quantifier at most one variable stays fixed. If none stays fixed
use coverage at one lower level, in particular at $`R-1`$ for the initial
move. Otherwise use the responses above. Choosing in $`u`$ for existential
and in $`v`$ for universal quantifiers proves the assertion by induction,
since order comparisons agree and positive unary atoms transfer.

For example $`p=1,q=12`$ gives $`N=77`$ and $`B=66`$, so positive rank at
least 34 is necessary. For this family a positive definition of rank
$`O(N)`$ follows by testing the index of each position with order alone.
Every upper set of letters has a positive unary definition. Require either
a position $`i\le N`$ strictly beating $`u_i`$ with each preceding position
weakly beating its counterpart, or length at most $`N`$ with every existing
position weakly beating its counterpart.
