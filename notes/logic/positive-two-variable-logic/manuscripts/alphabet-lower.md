# Long periods on larger alphabets

For [order-only preservation](order.md) put $`s=2^{|P|}`$ for a fixed
nonempty predicate set $`P`$. The worst positive two-variable rank
required for a monotone language of ordinary two-variable rank at most
$`q`$ is

```math
\Omega_s(q^{s+1}).
```

The [binary construction](binary-lower.md) proves the case $`s=2`$.
Here we combine its shift argument with [short lexicographic
comparisons](rank.md#words-with-short-comparison-formulas) to obtain
the bound for $`s\ge4`$. This does not assert sharpness for $`s>2`$.

## A filler word

Order the letters by a linear extension of inclusion, starting with
$`\varnothing`$ and ending with $`T=P`$. Choose a letter $`G`$ strictly
between $`\varnothing`$ and $`T`$ under inclusion. Let $`t\ge4`$ and use

```math
F=W(t,s-1),\qquad |F|=\binom{t+s-2}{s-1}-1.
```

It omits $`T`$. Every $`s-1`$ consecutive positions in $`F`$ include an
empty label. In fact in $`W(2,b)`$ a run of nonempty labels has length
at most $`b-1`$. In $`W(r,b)`$ for $`r\ge3`$ each child begins with
$`\varnothing`$. The terminal nonempty run of a child $`W(r-1,i)`$,
of length at most $`i-1`$, can therefore be extended by at most the next
separator, in which case $`i\le b-1`$.

Comparison with $`F`$ has ordinary rank at most $`t`$ also on input words
using $`T`$. Treat the end as larger than every letter, as in the
lexicographic argument. Use the actual test for $`T`$ as $`H_{s-1}`$ to
terminate the last child at the first $`T`$. If the compared pieces
agree, a final occurrence test for $`T`$ distinguishes equality from
a proper extension starting there. Such an extension is smaller than $`F`$.

## A monotone requirement

Set

```math
p=|F|+3,\quad d=2t+1,\quad k=4t+1,\quad D=dp+3,\quad c=s+3,
```


```math
J=\lfloor D/(4c)\rfloor,\qquad R=tJ,\qquad L=4c(R+1).
```

In particular $`p\ge c`$ and $`D\ge8c`$. With indices starting at zero,
form $`A`$ from $`d+1`$ triples and $`B`$ from $`d+k+1`$ triples. Insert
exactly one copy of $`F`$ between each consecutive pair of triples.
An ordinary triple is $`\varnothing\,T\,\varnothing`$ and a distinguished
one is $`G\,T\,G`$. In $`A`$ distinguish the first and last triples.
In $`B`$ distinguish the triples at even indices. Put

```math
u=\varnothing^L A\varnothing^L,\qquad v=\varnothing^L B\varnothing^L,
 \qquad N=|u|,\quad M=|v|=N+kp.
```

There are $`n=d+k+1=6t+3`$ full letters $`T`$ in $`v`$.

Accept a word containing more than $`n`$ full letters. Otherwise require
a choice of $`d+1`$ full letters, in order, as follows.

- Each chosen position must have neighbors on both sides. Both
  neighbors of the first chosen position and both neighbors of the
  last must contain $`G`$.
- Consecutive chosen positions must have distance at least three.
  Read the word strictly between them after removing their two
  neighbors facing into this gap. It must be lexicographically at
  least $`F`$.

Adding labels preserves the chosen positions and weakly increases
the tested words. Thus the language is monotone. It accepts $`u`$.
In $`v`$ skipping any intervening center makes the tested word a proper
extension of $`F`$, so all chosen centers would have to be consecutive.
This is impossible because $`d`$ is odd while both endpoints must have
even index.

Ordinary rank $`n+t+4=7t+7`$ suffices. Use a finite disjunction over
indices of the chosen full occurrences, as in the [binary argument](binary-lower.md#the-language).
Each occurrence has a unary test of rank at most $`n`$. A point at least
two positions after an occurrence is detected using two nested strict
earlier moves ending at that occurrence. Reverse the order for a point
before an occurrence. The two inequalities define the domain of a
filler comparison by a unary guard of rank at most $`n+2`$. Relativizing
the comparison to it costs at most $`n+2+t`$ rank. Exact adjacency uses
distance at least one but less than two. All the other existence,
distance and neighbor tests fit the stated bound.

## Response intervals

Use the same [response intervals](binary-lower.md#response-intervals)
on one-based positions with the new $`p,k,N,M`$ and

```math
b_r=2\lfloor r/J\rfloor,\qquad C_r=L-2c-cr,\qquad
 T_r=L+D-2c-c(r\bmod J),\qquad 0\le r<R.
```

In particular

```math
f_r(x)=x+p\sigma_r(x),\qquad g_r(x)=M+1-f_r(N+1-x),
```

where the shifts on the four consecutive ranges with cuts
$`C_r,T_r,N-r`$ are $`0,b_r,b_r+1,k`$. Relate $`x`$ to $`y`$ when
$`f_r(x)\le y\le g_r(x)`$ and $`u_x\subseteq v_y`$.

Here are the checks for applying the binary response argument.

1. Each lower endpoint map is increasing, and increasing $`r`$ never
   decreases a shift. The cutoff $`T_r`$ can move right only when
   $`b_r`$ increases by two. Since $`C_r<L-c`$ and
   $`L+c+3<T_r\le L+D-2c`$, each distinguished triple maps to a
   distinguished triple, including when a shift is used throughout
   the next $`c`$ positions from just before it. Every ordinary triple
   can map to either kind. The copies of $`F`$ agree at each period
   shift used inside $`A`$.
2. On the first and last $`r`$ positions the two endpoint maps agree.
   On $`r<x\le N-r`$ their shifts are respectively at most $`2t-1`$ and
   at least $`2t+2`$. As before $`f_r(r+1)=r+1`$ and $`g_r(N-r)=N-r+kp`$.
   Hence $`f_r(x)\le g_r(x-1)+1`$ with $`g_r(0)=0`$, and the slack
   $`3p`$ in the middle gives $`f_r(z+c-1)\le g_r(z-1)`$ whenever
   $`u_z\ne\varnothing`$.
3. For $`r\ge1`$ the cutoffs move left by $`c,c,1`$ except at restarts.
   Thus $`f_{r-1}(x+1)\le f_r(x)+1`$ for $`x<N`$. If
   $`u_{x+1}\ne\varnothing`$, the last cutoff is far away and for
   $`1\le h\le c`$ we have

```math
f_{r-1}(x+h)\le f_r(x)+h,\qquad u_{x+h}\subseteq v_{f_r(x)+h}
```

   by the same cutoff estimates and triple and filler alignment.

A failed label comparison requires a nonempty lower label. The next
empty letter is then at distance at most $`c-1`$, since a run of at most
$`s-2`$ nonempty filler letters can meet at most the three letters
of an adjacent triple before the next filler begins with an empty label.
This bound also holds under reversal, by invariance of run lengths.
Thus the [coverage and rightward response argument](binary-lower.md#order-and-label-preservation)
applies with $`c`$ replacing four and $`c-1`$ replacing three. For a
leftward response, apply it to the reversed words. Their triples have
the same parity pattern because $`d+k`$ is even, and the two fillers
are now identical copies of the reverse of $`F`$. The displayed interval
maps are exchanged by reflection. This proves all responses, without
requiring $`F`$ to be a palindrome.

Consequently the positive rank is greater than
$`R=t\lfloor D/(4c)\rfloor=\Omega_s(t^{s+1})`$. Take
$`t=\lfloor(q-7)/7\rfloor`$ for all sufficiently large $`q`$.

Here again we can require [minimum ordinary rank exactly $`q`$](binary-lower.md#exact-ordinary-rank)
by also imposing length at least $`2q-1`$. The witness words exceed this
length for large $`q`$, and $`n<2q-1`$ so the one-letter test with full
labels applies unchanged.
