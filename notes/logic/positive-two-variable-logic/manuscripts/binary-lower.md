# Cubic rank growth with one predicate

This strengthens the binary case of the [alphabet-size lower bound](rank.md)
for [order-only preservation](../README.md#order-only-preservation). The structural signature is order
alone.

**Theorem.** For every integer $`t\ge2`$ there is a monotone binary
language of ordinary two-variable rank at most $`16t+9`$ whose positive
two-variable rank is greater than $`t^3`$.

An ordinary formula can give names to a bounded number of ones by their
ordinal positions. A positive formula must tolerate increasing the number
of ones. We use two strings in which a match for the left end requires
an even shift and a match for the right end requires an odd one. Across
$`t^3`$ rounds of the two-variable game there is room to move the change
of parity through the strings repeatedly.

## The language

Write $`0<1`$ and set

```math
p=4t,\quad d=2t+1,\quad k=4t+1,\quad
 D=dp+3,\quad R=t^3,\quad L=8R+32.
```

Number positions from one. In a word $`A`$ of length $`D`$, put a one at
each center $`2+jp`$ for $`0\le j\le d`$. Put additional ones immediately
on either side of the first and last centers. Each of those centers
therefore belongs to a triple. Set all other positions to zero.

Make $`B`$ of length $`D+kp`$ with centers $`2+jp`$ for $`0\le j\le d+k`$,
using triples at every even $`j`$ and single ones at odd $`j`$. Both words
are palindromes, since $`d+k`$ is even. Put

```math
u=0^L A0^L,\qquad v=0^L B0^L,\qquad
 N=|u|,\qquad M=|v|=N+kp.
```

The number of ones in $`v`$ is $`n=2(d+k)+3=12t+7`$.

Accept a word if it has more than $`n`$ ones or contains a contiguous
factor of length $`D`$ pointwise above $`A`$. This language is monotone.
It contains $`u`$ and omits $`v`$. The two required triples in $`A`$ have
centers at distance $`dp`$, an odd multiple of $`p`$, while all triple
centers in $`v`$ are separated by even multiples of $`p`$.

The ordinary two-variable rank is at most $`n+p+2`$. More than $`n`$ ones
is a strict chain test. Otherwise use a disjunction over strictly
increasing lists of indices in $`1,\ldots,n`$ for the occurrences of
one realizing the required ones of $`A`$. A unary test for the $`i`$-th
one has rank at most $`i`$, by testing for at least $`i-1`$ and fewer than
$`i`$ earlier ones. For each consecutive pair of chosen occurrences,
test that their distance is the required $`h\le p`$. Locate the later
occurrence and nest $`h`$ strict earlier moves ending at the earlier
occurrence to test for distance at least $`h`$. Exclude distance at
least $`h+1`$ by the same method. These tests can reuse the two variable
names. They suffice since $`A`$ begins and ends in a one.

## Response intervals

For residual ranks $`0\le r<R`$, put

```math
b_r=2\lfloor r/t^2\rfloor,\qquad C_r=L-8-4r,\qquad
 T_r=L+D-8-4(r\bmod t^2).
```

Use the following shift, measured in periods $`p`$.

```math
\sigma_r(x)=
 \begin{cases}
  0&x\le C_r,\\
  b_r&C_r\lt x\le T_r,\\
  b_r+1&T_r\lt x\le N-r,\\
  k&x>N-r.
 \end{cases}
```

Define

```math
f_r(x)=x+p\sigma_r(x),\qquad
 g_r(x)=M+1-f_r(N+1-x).
```

Relate $`x`$ in $`u`$ to $`y`$ in $`v`$ at level $`r`$ if

```math
f_r(x)\le y\le g_r(x)\quad\text{and}\quad u_x\le v_y.
```

The boundary $`T_r`$ moves four positions to the left per rank. After
each $`t^2`$ ranks it restarts on the right with both middle shifts
increased by two. The other endpoint map is given by reflection.

We need three properties of the intervals. Set $`g_r(0)=0`$.

1. Both maps are strictly increasing in $`x`$. The lower endpoints
   are nondecreasing with $`r`$ and the upper endpoints nonincreasing.
   Indeed $`\sigma_r`$ is nondecreasing in $`x`$. Increasing $`r`$ moves
   each cutoff to the left except at a restart of $`T_r`$, when $`b_r`$
   increases by two and more than compensates. The endpoint pairs
   are label-compatible. We have $`C_r<L-4`$ and
   $`L+4<T_r\le L+D-8`$, so the left triple has even shift $`b_r`$ and
   the right one has odd shift $`b_r+1`$. An isolated center admits
   either parity. All shifts there lie between zero and $`k`$.
   Reflection gives compatibility for $`g_r`$.

2. We have $`f_r(x)\le g_r(x)`$ and $`f_r(x)\le g_r(x-1)+1`$. On
   the first $`r`$ positions both maps equal $`x`$, and on the last
   $`r`$ both equal $`x+kp`$. In the middle $`r<x\le N-r`$ we have

```math
f_r(x)\le x+(2t-1)p,\qquad g_r(x)\ge x+(2t+2)p.
```

   These bounds prove the inequalities away from the joins. At
   the joins $`f_r(r+1)=r+1`$ and $`g_r(N-r)=N-r+kp`$ by the padding.
   In particular whenever $`u_z=1`$, the surrounding positions
   $`z-1,\ldots,z+3`$ are in the middle, so

```math
f_r(z+3)\le g_r(z-1).
```


3. For $`r\ge1`$ and $`x<N`$,

```math
f_{r-1}(x+1)\le f_r(x)+1 .
```

   Indeed $`\sigma_{r-1}(x+1)\le\sigma_r(x)`$ since the cutoffs move
   by four, four and one, with a restart handled by the increase of
   $`b_r`$. Whenever $`u_{x+1}=1`$, for $`1\le h\le4`$ we have

```math
f_{r-1}(x+h)\le f_r(x)+h,\qquad
      u_{x+h}\le v_{f_r(x)+h}.
```

   The first inequality follows in the same way since the final cutoff
   $`N-r`$ is far away. For the second inequality use the shift of $`x`$
   throughout the next four positions. If one is part of a triple, the
   margin between that triple and the cutoffs ensures the required
   parity. Isolated centers work with either parity.

## Order and label preservation

Both projections of the relation at each level cover all positions.
For each $`x`$ use $`f_r(x)`$. For a given $`y`$ take $`z`$ least with
$`g_r(z)\ge y`$, which exists since $`g_r(N)=M`$. Then
$`f_r(z)\le g_r(z-1)+1\le y`$. If the letters conflict then $`u_z=1`$.
Use the first zero after $`z`$, at some $`z'\le z+3`$. Its lower bound
is at most $`g_r(z-1)<y`$ by property 2 and its upper bound is at
least $`g_r(z)\ge y`$.

From a related pair $`x,y`$ at level $`r\ge1`$, any new position on either
side has a response in the same relative order related at level $`r-1`$.
For $`x'<x`$ use $`y'=f_{r-1}(x')`$, and for $`x'>x`$ use $`y'=g_{r-1}(x')`$.
These suffice by property 1. Equality keeps the pair.

For a choice $`y'>y`$ we have $`x<N`$ since $`f_r(N)=M`$ when $`r\ge1`$.
Take $`z`$ least with $`z>x`$ and $`g_{r-1}(z)\ge y'`$.

- If $`z>x+1`$, use the coverage argument at level $`r-1`$, since
  $`g_{r-1}(z-1)<y'`$. The response is $`z`$ or a later zero.
- Suppose $`z=x+1`$. Then $`f_{r-1}(z)\le f_r(x)+1\le y'`$ by property 3.
  If the letters compare, use $`z`$. Otherwise $`u_z=1`$. When
  $`y'\ge f_r(x)+4`$ choose the first zero after $`z`$, which is no later
  than $`x+4`$ and has lower bound at most $`f_r(x)+4`$. When
  $`y'=f_r(x)+h`$ for $`1\le h<4`$, use $`x+h`$ by both inequalities
  of property 3. In either case the upper bound is at least
  $`g_{r-1}(z)\ge y'`$.

For $`y'<y`$ reflect both palindromes, which preserves the relation.
Thus the [two-variable response argument](rank.md#an-order-preserving-response-to-each-new-choice)
applies. Use coverage at level $`R-1`$ for the first move, then respond
relative to the at most one fixed variable at each lower level.
Every rank-$`R`$ positive two-variable sentence true on $`u`$ transfers
to $`v`$. Since the language separates these words, its positive rank
is greater than $`R`$. Taking $`t=\lfloor(q-9)/16\rfloor`$ for large $`q`$
gives the asserted cubic growth as a lower bound.

## Exact ordinary rank

One can require minimum ordinary rank **exactly** $`q`$ in this last
statement. For sufficiently large $`q`$ also require length at least
$`2q-1`$. This takes rank $`q`$, by asking for a position with $`q-1`$
earlier and $`q-1`$ later positions. It preserves the witness pair.
On all-one words of lengths $`2q-2`$ and $`2q-1`$ the answers now differ,
since $`n<2q-1`$. The two words agree through ordinary rank $`q-1`$
by the one-letter [middle-factor lemma](separation.md#approximating-ordinary-rank-equivalence),
using $`q-1`$ ones on each side. Hence the ordinary rank is exactly $`q`$.
