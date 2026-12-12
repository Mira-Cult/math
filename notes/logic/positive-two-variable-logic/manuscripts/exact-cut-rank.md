# Two shortest-path tables give the exact positive separating rank

For [order-only preservation](../README.md#order-only-preservation), fix two **individual words**
$`u=a_1\cdots a_m`$, $`v=b_1\cdots b_n`$ with the same finite set of
unary predicates. A separator accepts $`u`$ and rejects $`v`$. We use
predicate-positive two-variable formulas with order alone. For a
nonempty pair we obtain the exact minimum separating rank in $`O(mn)`$
time for a fixed alphabet. If finite, this rank $`r`$ is achieved by
a separator using at most $`2r-1`$ quantifiers. For an empty word
versus a nonempty word use the rank-one nonemptiness or emptiness
test. Two empty words cannot be separated.

## The table

Use cut coordinates $`0\le x\le m`$, $`0\le y\le n`$. The starts are
all cuts with $`x=m`$ or $`y=0`$. Moving south ($`x`$ increases) and west
($`y`$ decreases) is free. Add the following cost-one moves whenever
the indicated extremum exists.

* If $`x<m`$, put $`j=\min\{k>y:a_{x+1}\subseteq b_k\}`$. Go to
  $`(x+1,j)`$.
* If $`y>0`$, put $`i=\max\{k\le x:a_k\subseteq b_y\}`$. Go to
  $`(i-1,y-1)`$.

Let $`d`$ be the distance from the starts, allowing infinity. Let
$`e`$ denote its counterpart computed on the two reversed words.
These two arrays are computable in $`O(mn)`$ time. Scan the rows and
columns once to tabulate the extrema, then use shortest paths with
zero-one edge weights. For instance keep a double-ended queue of
tentatively reached vertices with their distances, beginning with
the starts at zero. Settle each vertex on its first removal from
the front, adding outgoing neighbors at the front for weight zero
and at the back for weight one. Skip copies of settled vertices.
The queued distances are ordered and differ by at most one until
the next removal, so this is the usual increasing-distance order.
Each edge adds at most one entry.

As in the [product table](order.md#separating-two-products), if
$`d(x,y)\le t`$ there is a positive unary formula with at most $`t`$
quantifiers true on lower positions $`>x`$ and false on upper positions
$`\le y`$. At the starts take a contradiction or a tautology,
respectively. In the first move extend $`\theta`$ to

```math
\exists z\,(z\lt w\land\theta(z)\land D_{x+1}(z)),
 \qquad D_i(z)=\bigwedge_{p\in a_i}p(z).
```

Indeed lower position $`x+1`$ is a witness for $`w>x+1`$, whereas no
upper position before $`j`$ works. For the second move take

```math
\forall z\,(z\le w\lor\theta(z)\lor E_y(z)),
 \qquad E_j(z)=\bigvee_{p\notin b_j}p(z),
```

where the predicates range over the fixed set. Upper position $`y`$
disproves the formula at $`w<y`$. For a lower position $`w\ge i`$,
each $`z>w`$ either exceeds $`x`$ or its label fails to lie below $`b_y`$.
Use equality and strict order for empty conjunctions and disjunctions.
Only $`w,z`$ are required, with bound variables reused. Reversing
order gives the formulas for $`e`$.

## The minimum rank

For $`1\le i\le m,1\le j\le n`$ define

```math
c(i,j)=
 \begin{cases}
   \min(d(i-1,j),e(m-i,n+1-j)) & a_i\subseteq b_j,\\
   0 & \text{otherwise}.
 \end{cases}
```

Then the minimum rank, allowing infinity, is

```math
1+\min\left(\min_i\max_j c(i,j),\;
                     \min_j\max_i c(i,j)\right).             \tag{1}
```

Indeed at level $`t\ge0`$ relate $`i,j`$ when $`c(i,j)>t`$.

First suppose a lower position $`i`$ is unrelated to every upper
position at level $`t`$. Let $`y`$ be the largest column with
$`d(i-1,y)\le t`$ and $`y'`$ the largest column with $`e(m-i,y')\le t`$.
Use the two unary formulas for those cuts, in direct and reversed
order, and the test $`D_i`$. Their conjunction holds at lower position
$`i`$. Every upper position fails at least one conjunct by the missing
row. Existential quantification gives a separator of rank at most
$`t+1`$ using at most $`2t+1`$ quantifiers.

If an upper position $`j`$ is unrelated to every lower position, take
the least $`x`$ with $`d(x,j)\le t`$ and the least $`x'`$ with
$`e(x',n+1-j)\le t`$. The disjunction of their unary formulas and
$`E_j`$ fails at upper position $`j`$. Every lower position satisfies
it by the missing column. Use universal quantification for the same
bounds.

Conversely suppose the relation covers both sides at level $`t`$, hence
also at every level below it. From a related pair $`i,j`$ at level
$`1\le h\le t`$ each new choice on either side has a related answer
at level $`h-1`$ in the same relative order.

* For $`i'<i`$ let $`y`$ be the largest column with $`d(i'-1,y)\le h-1`$.
  Take $`j'`$ the first upper position after $`y`$ compatible with $`a_{i'}`$.
  It exists and is related to $`i'`$ at level $`h-1`$. Indeed some related
  position exists by coverage and must be after $`y`$. Taking the earliest
  compatible one there preserves the reverse-distance inequality by
  the free moves. The first cost-one move gives $`d(i',j')\le h`$.
  If $`j'\ge j`$, free moves would give $`d(i-1,j)\le h`$.
* For $`j'>j`$ let $`x`$ be the least row with $`d(x,j')\le h-1`$.
  Take $`i'`$ the last lower position at most $`x`$ compatible with $`b_{j'}`$.
  As before some related position exists and is at most $`x`$, so
  $`i'`$ exists and is related at level $`h-1`$ by the reverse-distance
  inequality. Now $`d(i'-1,j'-1)\le h`$ by the second cost-one move.
  Hence $`i'>i`$.

For the other two strict directions reverse both words, interchanging
$`d`$ and $`e`$. Equality just retains the pair at the lower level.

Use coverage at level $`t`$ for the first choice. At each subsequent
quantifier at most one position remains fixed, so these responses
apply with that position as anchor, or use coverage if neither
variable is fixed. For existential quantification choose first on
the lower word and for universal quantification on the upper word.
Order and equality are preserved and lower labels are subsets of
their partners. Induction on positive formulas gives transfer of
every sentence of rank at most $`t+1`$ from $`u`$ to $`v`$. Since rank
zero distinguishes no words, this proves (1).

## Sharpness of the quantifier count

The bound $`2r-1`$ is attained for every $`r\ge1`$, even allowing
negation in the competing formulas. We use words on one fixed
letter.

We claim that a sentence with $`k`$ quantifiers is constant from
length $`k`$ onwards. For a unary formula with $`k`$ quantifiers
there are $`l,h\ge0`$ with $`l+h\le k`$ such that for lengths
$`n\ge k+1`$ its truth pattern consists of a fixed prefix of
length $`l`$, a constant middle and a fixed suffix of length $`h`$,
with the middle truth value independent of $`n`$.

Induct on formulas. Atomic tests and Boolean combinations are
immediate, using maxima for the two buffer lengths. For a sentence
beginning with a quantifier use the unary assertion for its body.
At length at least $`k`$ all parts of that pattern are represented,
including at least one middle position. A body with no free
variables uses only the sentence assertion and nonemptiness.

For $`\exists y\,\psi(x,y)`$ decompose $`\psi`$ into a Boolean
combination of atoms and proper subformulas of the quantified formula
with at most one free variable. This is possible since every inner
quantifier binds one of the two names. Use disjoint occurrences so
their quantifier counts sum to at most $`k-1`$. Taking the maxima of
their prefix and suffix lengths gives common buffers whose lengths
sum to at most $`k-1`$. At $`n\ge k+1`$ the middle has at least two
positions. For $`x`$ in a buffer all possible truth assignments in
the combination as $`y`$ varies are fixed. For $`x`$ in the middle the
buffer choices for $`y`$ and the choice $`y=x`$ likewise give fixed
answers. The remaining choices permit one fixed answer when $`y`$
lies earlier in the middle and one when it lies later there. If
both work the existential is always true in the middle. If only
one works, at most the first or the last middle position needs a
different answer, so extending one buffer by one suffices. The
universal case follows by negation. This proves the claim.

Take the longer word of length $`2r-1`$ against the shorter one of
length $`2r-2`$. Asking for a position with at least $`r-1`$ positions
on each side has rank $`r`$ and uses $`2r-1`$ quantifiers. No formula
with fewer quantifiers can distinguish the words by the claim.
The minimum positive rank is exactly $`r`$, since any smaller
positive rank would give a positive separator with fewer
quantifiers by the two-table result.
