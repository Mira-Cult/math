# Quadratic separation of binary products with singleton gaps

For the product-separation question in
[order-only preservation](../README.md#order-only-preservation), **one predicate suffices** to attain
the quadratic rank order of the [general bound](order.md#separating-two-products),
even when every gap allows exactly one letter. Here products are
arbitrary, without any assumption of a low ordinary-rank monotone
separator.

Let $`d\ge9`$ be odd, $`t\ge1`$, $`k=4t+1`$ and put

```math
C=11000,\qquad E=11100 .
```

Take the lower mark word $`A`$ to be $`d+1`$ blocks, with $`E`$ at the two
ends and $`C`$ everywhere else. The upper mark word $`B`$ has $`d+k+1`$
blocks, with $`E`$ at even indices starting at zero and $`C`$ elsewhere.
Remove the two final zeros of each mark word. Insert a star on $`1`$
in every internal lower gap and a star on $`0`$ in every internal upper
gap. In both words place stars on $`0`$ in the two exterior gaps. This
gives products $`U,V`$ with $`m=5d+3`$ and $`n=5(d+k)+3`$ marks.

No word in $`U`$ is below a word in $`V`$. Each designated group of
two or three lower ones needs to lie within a single designated
upper group, since it can be interrupted only by more lower ones.
Two consecutive groups cannot use the same upper group as it
has at most three ones. Nor can a group be skipped, since that
would require at least four upper zeros between the two matched
groups of ones, whereas the lower word has at most three zeros
between them. Thus the upper groups used would be consecutive,
and the length-three groups at both ends must match even indices,
contrary to odd $`d`$.

Nevertheless a positive two-variable separator has rank greater than

```math
R=t\lfloor d/2\rfloor .
```

In particular this is $`\Omega(mn)`$ for $`t\ge d`$, allowing arbitrary
aspect ratios $`n/m`$ above an absolute constant. Interchanging sides
and complementing labels gives the reverse aspect ratios as well.

## Response intervals

Use the marked words with just the exterior gaps filled by
$`L=16R+32`$ zeros each, giving $`u,v`$ of lengths
$`N=2L+5d+3`$ and $`M=N+5k`$. We use the response proof in
[binary-lower.md](binary-lower.md#response-intervals) with
period $`p=5`$, number of rounds per sweep $`J=\lfloor d/2\rfloor`$,
and, for $`0\le r<R`$,

```math
b_r=2\lfloor r/J\rfloor,\qquad C_r=L-8-4r,\qquad
 T_r=L+5d+3-8-4(r\bmod J).
```

Thus $`f_r(x)=x+5\sigma_r(x)`$ with shifts $`0,b_r,b_r+1,k`$ on
the four consecutive ranges cut after $`C_r,T_r,N-r`$, and
$`g_r(x)=M+1-f_r(N+1-x)`$. Relate $`x`$ to $`y`$ when
$`f_r(x)\le y\le g_r(x)`$ and $`u_x\le v_y`$.

For clarity the label checks apply to both orientations. The three
slots in each block are followed by two zeros before the next block,
and in the original orientation a short block occupies the first
two slots, in the reverse orientation the last two. Both words have
a full block at each end. In either orientation the full upper
blocks have even indices since $`d+k`$ is even. All shifts by whole
periods preserve the two mandatory slots. The two full lower blocks
require respectively an even and an odd shift, which is true for
$`f_r`$ even when a shift is continued through the next four positions.
Indeed $`C_r\le L-8`$, while
$`L+7<T_r\le L+5d-5`$ by $`d\ge9`$. Reflection gives compatibility
for $`g_r`$.

The numerical checks of the binary response proof apply unchanged.
Both maps increase strictly with position and the intervals shrink
with $`r`$. The two moving cuts retreat four positions per round,
except when $`T_r`$ restarts and $`b_r`$ increases by two. On the first
and last $`r`$ positions the endpoint maps agree. On $`r<x\le N-r`$
their shifts in periods are at most $`2t-1`$ and at least $`2t+2`$
respectively. At the joins $`f_r(r+1)=r+1`$ and $`g_r(N-r)=N-r+5k`$.
Thus with $`g_r(0)=0`$,

```math
f_r(x)\le g_r(x-1)+1,\qquad
 f_r(z+3)\le g_r(z-1)\quad\text{when }u_z=1.
```

For $`r\ge1`$, $`x<N`$ we have $`f_{r-1}(x+1)\le f_r(x)+1`$.
When $`u_{x+1}=1`$, for $`1\le h\le4`$ we have
$`f_{r-1}(x+h)\le f_r(x)+h`$ and
$`u_{x+h}\le v_{f_r(x)+h}`$ by the cutoff and slot checks.
There are at most three consecutive ones, so every failed
comparison has a lower zero within the next three positions.
The [coverage and response argument](binary-lower.md#order-and-label-preservation)
therefore applies verbatim for choices to the right, and on the
reversed words for choices to the left. This proves transfer of
all positive rank-$`R`$ sentences, as required.

## Every pair of mark counts

Here are details to attain $`\Omega(mn)`$ for every $`m,n\ge2`$.
Assume $`m\le n`$ by symmetry, and insert any needed extra marked
zeros in the exterior zero stars, keeping a zero star in every
new gap. For the response witnesses just increase both padding
lengths $`L`$ to at least $`m+n`$. This does not affect any of the
checks.

For $`m\ge400`$ take $`d`$ the largest odd integer at most $`m/20`$ and
$`t=\lfloor n/40\rfloor`$ in the preceding construction. The mark
counts fit since $`5d+3\le m`$ and
$`5(d+4t+1)+3\le n`$. This gives the asserted order.

For $`2\le m<400`$ it suffices to obtain $`\Omega(n)`$. Put
$`h=\lfloor(n+1)/2\rfloor`$. Take lower marks $`11`$ with a star
on $`1`$ between them, and upper marks $`1(01)^{h-1}`$ with a star on
$`0`$ in every internal gap. Use exterior zero stars as before.
The two forced consecutive lower ones cannot be matched. We may
assume $`h\ge16`$, since otherwise rank one already gives the order
with an absolute constant.

Put $`R=\lfloor h/8\rfloor`$ and $`L=16R+32+m+n`$. Use the padded
witnesses of lengths $`N=2L+2`$ and $`M=2L+2h-1`$, taking the
internal stars empty. For $`0\le r<R`$ put $`C_r=L-8-4r`$ and set
$`f_r(x)=x+\sigma_r(x)`$, where

```math
\sigma_r(x)=
 \begin{cases}
 0 & x\le C_r,\\
 4r & C_r\lt x\le L+1,\\
 4r+1 & L+1\lt x\le N-r,\\
 2h-3 & x>N-r .
 \end{cases}
```

Use $`g_r(x)=M+1-f_r(N+1-x)`$ and the same response intervals.
The endpoint partners of the two lower ones are upper ones, by
parity. The intervals are nested, and the endpoint maps increase
strictly with $`x`$. On $`r<x\le N-r`$ the difference between the
smallest shift of $`g_r`$ and the largest shift of $`f_r`$ is at
least $`2h-3-2(4r+1)\ge h-5\ge11`$. As before, we have
$`f_r(x)\le g_r(x-1)+1`$ with $`g_r(0)=0`$, and when $`u_z=1`$ we have
$`f_r(z+3)\le g_r(z-1)`$. Thus both projections are covered, and
the standard rightward responses still apply except potentially
when $`r\ge1`$, the chosen upper position $`y'>y`$ needs an answer
after $`x`$, the first candidate is $`z=x+1`$, and $`u_z=1`$.
Here $`x=L`$ or $`x=L+1`$ and $`f_{r-1}(x+3)\le f_r(x)+1`$ by the
drop of four in the central shifts. Use the first lower zero
after $`z`$. It is at most $`x+3`$, has lower bound at most
$`f_r(x)+1\le y'`$, and upper bound at least $`g_{r-1}(z)\ge y'`$.
In the other rightward cases we only need
$`f_{r-1}(x+1)\le f_r(x)+1`$, immediate from the cuts. Both words
are palindromes, so leftward choices follow as well. This proves
the required linear bound when $`m`$ is small.

The restriction to at least two marks in this strengthened statement
is necessary. On the binary alphabet with exactly one lower mark
and every gap a singleton, the upward closure is defined at rank
at most two. For lower mark $`0`$ it is all nonempty words unless
both gaps are $`1`$ stars, in which case require a nonempty word
with at most one zero. For lower mark $`1`$ require at least one
one, a one at the first or last position, or a nonempty all-one
word according to the two gaps. These tests are positive of rank
at most two. Interchanging sides and complementing letters gives
the same conclusion for one upper mark.
