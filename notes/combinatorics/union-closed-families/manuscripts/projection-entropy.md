# Deleting rows before taking the entropy of a union

[Back to the collection overview](../README.md)


Consider a [counterexample to Frankl's union-closed sets conjecture](../README.md#the-conjecture) on
$`n`$ points with $`m`$ distinct members, called rows. Assume its incidence
columns are distinct, $`m`$ is odd and the following local condition holds.

> After erasing any one point and identifying duplicate rows, every
> union-closed subfamily with nonempty union has an abundant point.

Here abundant means present in at least half the rows of that subfamily.
A counterexample minimizing $`(m,n)`$ lexicographically would have these
properties. Indeed repeated columns can be identified, and if $`m`$ were
even, deleting a minimal row would preserve strict failure by integrality.
An erased point either reduces the number of rows or reduces the ground
size without increasing the number of rows. Minimizing $`(n,m)`$ also
suffices.

**Theorem.** Under the stated hypotheses $`m\ge4n-1`$. For all sufficiently
large $`n`$ one has
```math
m>16n.
```
The second bound uses a [finite arithmetic check](../code/verify-projection.py)
for four entropy inequalities and nine intervals. It leaves arbitrary
large ratios $`m/n`$ open and requires the projection hypothesis.

The $`4n-1`$ bound is classical, see [Hu17](../references.md), Theorem 1.
[Long26](../references.md), §§2 and 4, deletes the largest rows avoiding
individual points before applying the entropy method. We also delete
rows selected using pairs differing in one point. For a selected row,
knowing that the missing point of its pair is absent from a random
input leaves boundedly many possible traces on its complement. Two
counts control the number of rows available and how often their
omissions can be combined. We then estimate the entropy of a union
by conditioning on the missing point in both inputs.

## The first deletion

Put $`m=2t+1`$, let $`U`$ be the ground set, and write $`d_z`$ for the degree
of point $`z`$ in the family $`\mathcal F`$. Thus $`d_z\le t`$. The cases
$`n\le2`$ are impossible. A singleton permits an injection by adjoining it,
and for a two-element member the same map injects rows missing both its
points into rows containing both.

Let $`M_i`$ be the union of the rows missing $`i`$. These rows exist by
strict failure, so $`M_i\in\mathcal F`$. The $`M_i`$ are distinct by
separation. Set
```math
T=\{U\}\cup\{M_i:i\in U\}.
```
Say $`x`$ dominates $`y`$ if every occurrence of $`y`$ includes $`x`$.
Each point is dominated by one with inclusion-maximal incidence column.
Such a maximal point belongs to exactly $`n`$ rows of $`T`$, since it
belongs to $`M_i`$ for every other $`i`$. It follows that every degree
outside $`T`$ is at most $`t-n`$. For a maximal point $`i`$, the rows
missing $`i`$ form a union-closed subfamily of the projection of size at
least $`t+1`$, including at most one row of $`T`$. It has nonempty union.
The projection hypothesis gives $`(t+1)/2\le 1+t-n`$, proving $`m\ge4n-1`$.

## Pairs differing in one point

Write $`A+i=A\cup\{i\}`$, $`A-i=A\setminus\{i\}`$ and define
```math
P_i=\{A\in\mathcal F:i\notin A,\ A+i\in\mathcal F\},
 \qquad k_i=|P_i|.
```
This is an up-set among the rows missing $`i`$, by union closure.

Fix $`i`$, let $`k=k_i`$, and write $`G`$ for the projection erasing $`i`$.
Then $`|G|=m-k`$. Put $`\delta_z=t-d_z`$ for each point $`z`$ and for
$`z\ne i`$ define
```math
J_z=\{A\in P_i:z\in A\},\quad j_z=|J_z|,\quad
 b_z=\delta_z+j_z,\quad b_*=\min_{z\ne i} b_z.
```

**Projection lemma.** We have $`k\ge5`$. For $`k=5,6`$ there are exactly
two maximal proper members $`B,C`$ of $`P_i`$ below $`M_i`$ and at least
two members strictly below both. Some degree-$`t`$ point has trace
$`\{M_i,B\}`$. For $`k=5`$ two degree-$`t`$ points have traces $`\{M_i,B\}`$
and $`\{M_i,C\}`$, and the remaining two members of $`P_i`$ are nested
strictly below $`B,C`$.

*Proof.* We follow [Long26](../references.md), Lemma 3, for the first
assertion. The maximum degree in $`G`$ is $`t-b_*`$, so $`k\ge2b_*+1`$ by
the hypothesis. In particular $`k\ge1`$ and $`M_i\in P_i`$. If $`j_z=0`$
then $`z\notin M_i`$ and all $`k`$ upper partners $`A+i`$ miss $`z`$, giving
$`\delta_z\ge\delta_i+k`$.

Let $`\mathcal D_z`$ consist of original rows containing $`z`$, missing $`i`$,
outside $`P_i`$. Since $`k-j_z`$ upper partners contain $`i`$ but miss $`z`$,
```math
|\mathcal D_z|\ge k-2j_z+\delta_i-\delta_z.
```
If $`J_z\subseteq J_w`$ and $`j_w<k`$, every row in $`\mathcal D_z`$ contains
$`w`$. Indeed adjoining a $`P_i`$ row missing $`w`$ gives a member of $`J_z`$.

Put $`e=k-2b_*\ge1`$. Whenever $`|\mathcal D_z|\ge e`$, delete its first
$`e`$ rows by increasing size from $`G`$. No subset of a deleted row $`A`$
can lift to a member containing $`i`$, since joining such a lift to $`A`$
would put $`A`$ in $`P_i`$. A union of two proper projected subsets giving
$`A`$ would need a smaller $`z`$-row of $`\mathcal D_z`$, already deleted
by the up-set property and the chosen order. The remaining family is
union-closed with nonempty top intact. Its size is $`2(t-k+b_*)+1`$.
If each $`w\ne i`$ lost at least $`k-b_*-b_w`$ occurrences the maximum
degree would be at most $`t-k+b_*`$, contradicting our hypothesis.

A positive loss requirement is at most $`e`$ and has $`0<j_w<k`$.
If $`j_z=1`$ then $`J_z=\{M_i\}\subseteq J_w`$ for all such $`w`$, so the
deletion cannot be available. Hence
```math
j_z=1\quad\Longrightarrow\quad |\mathcal D_z|\lt e,\qquad
 \delta_z\ge\delta_i+2b_*-1.\qquad\text{(1)}
```
No minimizer has $`j_z=1`$, since then $`b_z\ge2b_*`$ and $`b_*\ge1`$.
The case $`j_z=0`$ was excluded above. Thus $`b_*\ge2`$ and $`k\ge5`$.

For $`k=5,6`$ we have $`b_*=2`$. A minimizer $`z`$ has $`j_z=2,\delta_z=0`$.
Write $`J_z=\{M_i,B\}`$. Then $`B`$ is maximal proper and
$`|\mathcal D_z|\ge k-4=e`$. Every $`w\in B`$ with positive loss
requirement belongs to every row of $`\mathcal D_z`$ by trace inclusion.
Thus some $`w\in M_i\setminus B`$ must have positive requirement.
By (1), $`2\le j_w\le k-3`$. A proper member outside the down-set of
$`B`$ joins $`B`$ to $`M_i`$, so contains $`w`$. Conversely no member inside
$`B`$ contains $`w`$. The union $`C`$ of the proper members other than $`B`$
misses $`z`$ and contains $`w`$, so $`B,C`$ are exactly the proper maxima.
There are $`k-j_w-1\ge2`$ members strictly inside $`B`$ and these are
strictly inside $`C`$ as well. At $`k=5`$ we have $`j_w=2,\delta_w=0`$ and
these two lower members are nested by union closure.

## Marking rows

For each $`i`$, list the first $`h_i=\min(15,k_i)`$ members of $`P_i`$ in
any linear extension of reverse inclusion. A listed row has at most
fifteen supersets in $`\mathcal F`$ missing $`i`$, including itself, and
all occur on that list. Each list starts with $`M_i`$. No other entry
is in $`T`$, since $`S=M_j`$ with $`i\ne j`$ would make $`S+i`$ a larger
member missing $`j`$. Let $`\mathcal S`$ be the set of distinct noninitial
entries, called marks, and $`s=|\mathcal S|`$.

Write $`K(S)`$ for the points listing $`S`$, its owners. For any owner
$`i`$ the list of $`i`$ contains the full cube
```math
\{S\cup B:B\subseteq K(S)\setminus\{i\}\}.
```
All additions are possible by unions of upper partners, and all strict
supersets missing $`i`$ precede $`S`$. Thus $`2^{|K(S)|-1}\le15`$ and
$`|K(S)|\le4`$. Call entries of multiplicity one, two or three private
entries, doubles or triples, respectively. A shared entry has a
one-point extension by any co-owner to an earlier row. In particular
a shared maximal proper entry on a list is a double one point below
the initial entry.

Call $`i`$ short when $`h_i=5`$ and long otherwise. If a short list contains a triple $`E`$
with other owners $`j,k`$, its form is
```math
P_i=\{E,E+j,E+k,E+j+k,W_i\},\qquad M_i=E+j+k,\quad W_i\subsetneq E.\qquad\text{(2)}
```
Indeed only $`j,k`$ have two occurrences among the square vertices.
Every other coordinate has zero or four, hence cannot have two among
all five rows. The projection lemma forces $`j,k`$ to have degree $`t`$
and to be missing from $`W_i`$. The square top is therefore $`M_i`$.
If $`W_i`$ is shared with $`u`$, adjoining $`u`$ must reach $`E`$, so
$`W_i=E-u`$ and this entry is a double.

### Sparse omissions and groups

Let $`N(y)`$ contain the points $`i\ne y`$ where $`j_y=0`$ on $`P_i`$, and
also those where $`j_y=1`$ and $`k_i\le14`$. For $`i\in N(y)`$ we have
$`\delta_i<\delta_y`$ and at most fourteen original rows containing $`y`$
miss $`i`$, by (1) and the case $`j_y=0`$.

Starting at $`y`$, whenever the current $`N`$ has size greater than
$`\sqrt n`$, move to one of its members of least deficit $`\delta`$.
Successive neighborhoods are disjoint since every later member has
smaller deficit than every earlier member. The path ends in at most
$`\sqrt n`$ steps at $`z`$ with $`|N(z)|\le\sqrt n`$. At most $`14\sqrt n`$
rows contain $`y`$ and miss $`z`$, by charging to a step of the path.

Let $`O_i`$ be the other points sharing any listed entry with $`i`$.
This symmetric relation has degree at most $`42`$. First flag a mark $`A`$
if for some $`i\in K(A)`$ every $`y`$ missing from $`A`$ satisfies
```math
y=i,\qquad\text{or}\qquad y\in O_i,\qquad\text{or}\qquad i\in N(y).
```
Call a mark *thin* if it is flagged or contains a flagged mark on one
of its own lists. A terminal $`z`$ as above is omitted by $`O(\sqrt n)`$
thin rows. Indeed it is omitted by flagged rows for only $`O(\sqrt n)`$
possible flagging owners. Each such owner lists at most fourteen marks
and each flagged mark lies on at most four bounded lists.

On a list where every noninitial entry is shared, all are flagged,
by iterating one-point extensions until $`M_i`$. Every shared proper
maximum is flagged by the same reasoning. On a full list with
$`k_i\le14`$ a unique proper maximum is flagged too, since every gap
from $`M_i`$ then has trace size one.

Count one credit per thin mark. In addition group together all the
private nonthin proper maxima of each list, counting one credit for
each row of such a group beyond its first. Let $`a`$ be the total number
of credits. Give each occurrence of a mark weight $`1/|K(S)|`$ and divide
its thin credit, if any, in the same proportions. Group credits stay
on the list concerned. Denote the resulting totals on list $`i`$ by
$`s_i,a_i`$, so $`\sum_i s_i=s`$, $`\sum_i a_i=a`$. We have
```math
0\le a\le s,\qquad a_i\ge1/2\quad(h_i<15).\qquad\text{(3)}
```
Indeed a shared or thin proper maximum gives at least $`1/2`$.
Otherwise there are at least two private nonthin proper maxima.

### Preliminary counts

Write $`h=h_i`$ and let $`p'`$ count private noninitial entries on the list.
Among $`h`$ distinct Boolean vectors at least $`1+\lceil\log_2 h\rceil`$
increase the affine span in the given order, counting the first. Indeed
projection onto independent coordinate directions of the difference
space is injective. Each occurrence of multiplicity at least three
is in the affine span of the three preceding vertices of its square.
Thus, with $`v`$ the number of triples,
```math
\begin{aligned}
 h\le7:\quad &s_i=(h-1)/2+p'/2-v/6,
 \qquad v\le h-1-\lceil\log_2 h\rceil,\\
 h\ge8:\quad &s_i\ge(h-1+\lceil\log_2 h\rceil)/4+p'/2.
 \end{aligned}\qquad\text{(4)}
```
The first line uses the absence of multiplicity four at lengths below
eight. At length six with two triples their square faces must share an
edge and cover the list. Every varying coordinate belongs to $`O_i`$,
so every mark on the list is flagged.

## The counting inequalities

We prove
```math
5s+a\ge\tfrac{25}2 n,\qquad
 s+a\ge\tfrac{19}6 n,\qquad s+\tfrac{11}3a\ge\tfrac92 n.\qquad\text{(5)}
```
The first inequality controls short lists with many shared entries.
The last two use a separate accounting for lists with few credits.

### First inequality

A short list with no private mark has $`a_i=s_i`$. It needs an additional
$`1/2`$ without a triple, or $`3/2`$ with a triple, to reach
$`5s_i+a_i=25/2`$. We charge the deficits to other lists.

Without a triple, the two proper maxima are $`M_i-j`$ and $`M_i-k`$,
shared with $`j,k`$. The larger of the two remaining marks is their
intersection, since a one-point extension must reach a maximum. Thus
it belongs to both $`P_j`$ and $`P_k`$. One of these lists must be truncated
to avoid a triple. Charge $`1/2`$ to such a list via its shared maximum.

With a triple use (2) and write $`W_i=E-u`$. Call $`j`$ suitable if
$`h_j\le6`$ and $`i`$ occurs exactly twice on its list. Any short partner
is suitable by (2). For a suitable $`j`$, the only two entries containing
$`i`$ are $`E+i`$ and $`E+i+k=M_j`$.

Suppose a suitable $`j`$ exists. The row $`F_0=W_i+i`$ occurs on the list
of $`u`$ since $`W_i`$ does. No point outside $`E\cup\{i,j,k\}`$ can be
adjoined while avoiding $`j`$, by the formula for $`M_j`$. Neither $`F_0`$
nor $`F_0+k`$ if present allows addition of $`j`$, by the two entries on
the full list of $`j`$ containing $`i`$. Take $`F=F_0+k`$ if this is a row,
and $`F=F_0`$ otherwise. It is listed by $`u`$ since $`W_i`$ is, and private
by the exclusions just proved. It is noninitial because it omits $`j`$
whose degree is $`t`$. It is thin since it contains the flagged $`W_i`$ on
the list of $`u`$. Charge $`3/2`$ to $`u`$ via the double $`W_i`$ and private $`F`$.

These private entries are distinct. Given one with owner $`u`$, the row
$`F+u`$ is either $`M_j`$ or $`E+i`$. The first case determines $`j`$ and
requires that $`k`$ is not short, since $`F_0`$ admits addition of $`k`$ and
would violate the shape of its short list. Any second short source
$`i'`$ with this $`j`$ would be distinct from $`i,k`$. Its square on the $`j`$
list has top $`M_j`$ and includes $`M_j-i'`$ containing $`i`$ and distinct
from $`M_j,E+i`$, impossible. In the second case $`E+i`$ is a maximal
proper entry on the $`j`$ list and hence a double with owners exactly
$`j,k`$. Another source $`i'`$ giving the same row has the same two
partners. Its triple $`(E+i)-i'`$ on the $`j`$ list would contain $`i`$
and differ from $`M_j,E+i`$, again impossible.

If neither partner is suitable, charge $`3/4`$ to each long partner.
On the $`j`$ list use the triple $`E`$ and the double $`E+k`$ shared with $`i`$,
thin by the short list. This is a double because it is maximal proper
on the short list. The source is the sole short owner of the triple.
Thus the triples used by different sources are distinct. Across all
charge types each double has the sender as its only other owner, so
the charged doubles on a list are also distinct.

A length-six list can receive at most one split charge and receives
none if it contains two triples. To see this, suppose $`j`$ receives such
a charge from $`i`$ via $`E`$ with third owner $`k`$. The projection lemma
supplies a degree-$`t`$ point occurring exactly twice on the $`j`$ list.
It cannot be outside $`E\cup\{i,j,k\}`$ since every such point is
dominated by $`i`$. It cannot be in $`E`$ since it would occur four times
on the square. And it cannot be $`i`$ by unsuitability. Hence it is $`k`$,
the top is $`E+i+k`$, and the two additional vertices omit $`k`$. If
another triple occurs, its square shares an edge with the first,
with both remaining vertices missing $`k`$. Its shared edge cannot vary
in the $`k`$ direction. It must therefore vary in the $`i`$ direction,
putting the short $`i`$ in a second triple, a contradiction.

On each nonsending list let $`b',l,g`$ count the charges of sizes
$`1/2,3/2,3/4`$ respectively. We have $`l\le p'`$, $`g\le(h-1)/2`$, and
```math
a_i\ge b'/2+3l/2+g/2.
```
We check $`5s_i+a_i\ge25/2+b'/2+3l/2+3g/4`$.

* At length five $`b'=g=0`$. With a triple, a private entry can only
  be the bottom row, so no private charge can arrive. The thin square
  gives $`5s_i+a_i\ge5(7/3)+4/3=13`$. Without a triple, $`s_i=2+p'/2`$
  with $`p'\ge1`$, which suffices.
* At length six $`b'=0`$. With two triples all marks are thin, $`g=0`$
  and $`5s_i+a_i=13+3p'`$. With at most one triple we have $`g\le1`$.
  When $`p'=0`$ all marks are thin, giving at least $`14`$. When $`p'\ge1`$
  use $`s_i\ge7/3+p'/2`$ and the displayed bound on $`a_i`$.
* At lengths seven through fifteen, (4) gives
  $`s_i\ge5/2+p'/2+\max(0,h-8)/4`$. For $`h\ge9`$ we have $`5(h-8)\ge g`$.
  At $`h=7,8`$ we have $`g\le3`$, so $`p'\ge1`$ also suffices. If $`p'=0`$
  at these two lengths, then $`a_i=s_i`$, $`b'=l=0`$ and $`5s_i+a_i\ge15`$.

This pays all the charges and proves the first inequality.

### Second and third inequalities

Start the accounting afresh with $`w_i=s_i+a_i`$. Call a short list
exceptional if it has no triple and $`s_i=5/2,a_i=1/2`$. Its maxima
$`B,C`$ and remaining marks $`D,E`$ satisfy
$`E\subsetneq D\subsetneq B,C`$. Exactly one mark is private and exactly
one shared mark is thin. The private entry must be a maximum, say $`B`$,
as two shared maxima would both be thin. Write $`C=M_i-z`$ with $`z`$ its
co-owner. The one-point extension of $`D`$ by its co-owner must reach
$`B`$, since an extension to $`C`$ would make $`D`$ flagged. Thus
```math
C=M_i-z,\qquad B=D+z,\qquad E=D-u
```
for some $`u\in D`$. The rows $`C,D`$ are doubles shared with $`z`$ and
$`E`$ is a double shared with $`u`$. Moreover $`z`$ has degree $`t`$ by the
projection lemma, since only $`z`$ has trace $`\{M_i,B\}`$.

Send each exceptional list $`i`$ to a nonexceptional list using two
distinct marks there. If $`z`$ is nonexceptional, send $`i`$ to $`z`$
using the two doubles $`C,D`$, of which $`C`$ is thin.

Otherwise $`z`$ is also exceptional. Its only two doubles shared with a
common point must be $`C,D`$, shared with $`i`$. Its private row is therefore
$`B_z=D+i`$. On the list of $`u`$ the row $`F=E+i`$ occurs since $`E`$ does.
It is not $`M_u`$ since it misses $`z`$, whose incidence column is maximal.
It is private. In fact a co-owner different from $`z`$ would also list
$`F+u=B_z`$, impossible. And $`z`$ does not list $`F`$, since the only
entries containing $`i`$ on the list of $`z`$ are $`M_z,B_z`$, both containing
$`u`$. If $`u`$ were exceptional, its sole private entry $`F`$ would be its
proper maximum, and $`E=F-i`$ immediately below it would necessarily
be its row $`D_u`$. Then both $`C_u,D_u`$ would be doubles shared with $`i`$,
contradicting that only $`E`$ on the list of $`i`$ is shared with $`u`$.
Thus $`u`$ is nonexceptional. Send $`i`$ to $`u`$ via the double $`E`$ and
private $`F`$.

All the doubles used on a receiving list are distinct since each is
shared only with the sender. A repeated private mark $`F`$ would have
the same receiving list $`u`$. The row $`F+u`$ is private on the list of
$`z`$, recovering $`z`$ and hence its unique partner $`i`$.

For each nonexceptional list receiving $`c'`$ charges we claim
```math
w_i\ge 19/6+c'/6,\qquad s_i+11a_i/3\ge 9/2+c'/6.
```
At length fifteen, (4) gives $`s_i\ge9/2+p'/2`$. Each charge uses
either a distinct private mark or a distinct thin double, so
$`p'/2+a_i\ge c'/2`$. At all shorter lengths we only need the bound
on $`w_i`$, since $`a_i\ge1/2`$ by (3).

* At length five we have $`w_i\ge7/2`$, enough even for two charges.
  Indeed a triple gives $`w_i\ge11/3`$ by (2). Without triples all
  shared marks would give $`w_i=4`$ if there were no private mark.
  Otherwise $`s_i\ge5/2`$ and $`a_i`$ is a multiple of $`1/2`$, with the
  sole deficient case excluded.
* For $`c'\ge3`$ the charged entries alone give $`w_i\ge3c'/2`$.
  With two charges their four entries give $`w_i\ge3`$. At length
  at least seven the other entries add at least $`2/4`$. At length
  six the fifth mark cannot be a triple. Its square neighbors above
  it would be shared with co-owners of that triple, neither of whom
  can be exceptional. No charged mark has this property. Thus
  $`w_i\ge7/2`$ here too.
* It remains to consider $`c'\le1`$ at lengths six through fourteen.
  At six a private mark gives $`s_i\ge5/2+1/2-1/6`$, unless two triples
  make all entries thin. At lengths seven through fourteen a private
  mark gives $`s_i\ge3`$ by (4). Without a private mark all are thin.
  Thus $`w_i\ge10/3`$ in every case.

Each exceptional list falls short by exactly $`1/6`$ in each inequality.
The charges therefore prove both remaining inequalities in (5).

## Combining omissions

Suppose $`m\le16n`$ along a sequence with unbounded $`n`$. We will use two
choices of parameters $`\sigma,x`$ with $`\sigma n\le s`$ marks selected
and $`xn\le a`$ credits used, leaving
```math
r=m-n-1-\sigma n
```
rows after removing $`T`$ and the selected marks. Each time $`r`$ will be
bounded below by a positive multiple of $`n`$. The choices with positive
credit use all marks. A smaller integer credit can always be realized
by uncrediting thin rows and splitting groups. Bounded rounding errors
in the counts are absorbed in the asymptotic estimates.

For accounting, ignore the credited thin rows, count each retained
group as one unit, and count the remaining selected marks as singletons.
There are $`(\sigma-x)n`$ units up to rounding. For each unit $`A`$ choose
an owner $`i(A)`$ common to all its rows, and let $`D_A`$ be the union of
their complements. Put
```math
L'_y=|\{A:y\in D_A\}|,\quad \alpha=\frac{(\sigma-x)n}{r},\quad
 \beta=\frac{(1+x)n}{r},\quad b=\frac{1-\alpha-\beta}2,\quad
 \mu=\frac{1-\beta}2.
```
Let $`X`$ be uniform on the remaining rows and $`p_y=\Pr(y\in X)`$.

We claim
```math
p_y\le b+\frac{L'_y+O(\sqrt n)}{r}.\qquad\text{(6)}
```
Indeed the degree bound outside $`T`$ gives $`p_z\le b+L_z/r`$ where $`L_z`$
counts all omissions of $`z`$ among the $`\sigma n`$ marks. For the
terminal $`z`$ of the path from $`y`$, only $`O(\sqrt n)`$ thin marks omit
$`z`$. Any two distinct maxima grouped on the list of $`i`$ join to $`M_i`$
by closure and the order. Thus a group loses multiplicity in counting
omissions of $`z`$ only when $`z\notin M_i`$, giving $`i=z`$ or $`i\in N(z)`$
and another $`O(\sqrt n)`$ errors. Along the path
$`p_y\le p_z+O(\sqrt n/r)`$ and $`L'_z\le L'_y+O(\sqrt n)`$ by the original
row discrepancy. This proves (6).

When averaging over units put $`p=p_{i(A)}`$. Direct an arc $`A\to B`$
when $`i(A)\in D_B`$, allowing loops. There are boundedly many reciprocal
arcs per unit. For distinct owners $`i=i(A), j=i(B)`$ in a reciprocal
pair, choose a row $`S`$ of $`A`$ missing $`j`$ and a row $`R`$ of $`B`$ missing
$`i`$. Then $`S\cup R`$ and $`S\cup(R+j)`$ differ precisely at $`j`$ among
at most fifteen supersets of $`S`$ missing $`i`$. Their incidence vectors
lie in an affine space of dimension at most fourteen. Distinct $`j`$
give independent coordinate directions, so there are at most fourteen
such $`j`$ for each $`S`$. There are at most fourteen rows per unit and
fourteen units per owner, which also handles equal owners.

Keep all unreciprocated arcs and orient every other unordered pair
arbitrarily to get a tournament. A unit's outdegree is at least
$`L'_{i(A)}-O(1)`$. With $`N`$ units the mean outdegree is $`(N-1)/2`$
and the variance is at most $`(N^2-1)/12`$, since the sum over units of
the number of pairs of out-neighbors is at most $`\binom N3`$ by counting
sources of triples. For $`N>0`$, write $`w`$ for the outdegree minus its
mean, divided by $`N`$. By (6),
```math
p\le Q+o(1),\qquad Q=\mu+\alpha w,\qquad
 |w|\le1/2,\quad\mathbb E w=0,\quad\mathbb E w^2\le1/12.\qquad\text{(7)}
```
The error is uniform over units.

## Entropy of two independent inputs

Use natural logarithms, $`h`$ for binary entropy and $`H`$ for Shannon
entropy. Put
```math
\phi=\frac{1+\sqrt5}{2},\quad d=2-\phi,\quad
 \lambda=\frac{d}{\phi}=\sqrt5-2,\quad L=\log m,\quad H_*=\log r.
```
Fix a coordinate order. For any law $`Z`$ on $`\mathcal F`$ put
```math
q_y=\Pr(Z_y=0\mid Z_{\lt y}),\qquad
 h_y(Z)=\mathbb E h(q_y),\qquad
 M(Z)=\sum_y \Pr(Z_y=0)h_y(Z),
```
writing rows as presence vectors. By [CL22](../references.md),
Corollary 3.2, and the independent-union identity in
[Peng26](../references.md), §2.1 (4),
```math
\begin{aligned}
 h(uv)&\ge \tfrac{\phi}{2}(uh(v)+vh(u)),\\
 D(u,v)&=uh(v)+vh(u)-h(uv)=\langle f(u),f(v)\rangle,\qquad
 f_k(u)=\frac{u-u^k}{\sqrt{k(k-1)}}\quad(k\ge2).
 \end{aligned}
```
The identity follows by expanding
$`-(1-u)\log(1-u)=u-\sum_{k\ge2}u^k/(k(k-1))`$.
The series for the inner product converges uniformly. Concatenate
$`V_y(Z)=\mathbb E f(q_y)`$ over $`y`$ to form $`V(Z)`$. Subscripts that are
sets denote restriction to those coordinates.

For independent copies of $`Z`$, the union belongs to $`\mathcal F`$.
Its entropy is at most $`L`$. For the lower bound, condition each output
bit on both input histories. Its absence probability is then the product
of two independent copies of $`q_y`$. Summing the preceding formulas gives
```math
L\ge 2M(Z)-\|V(Z)\|^2\ge\phi M(Z),\qquad
 \|V(Z)\|^2\le dM(Z)\le\lambda L.\qquad\text{(8)}
```
The argument needs no closure for the support of $`Z`$ itself.

Put $`g_A=\sum_{y\in D_A}h_y(X)`$. When $`i(A)`$ is absent from $`X`$, the
trace on $`D_A`$ has at most $`15^{14}`$ possibilities. Indeed for each row
$`S`$ of the unit, $`S\cup X`$ is one of at most fifteen supersets of $`S`$
missing the owner. These unions determine all the traces on the individual
complements. The chain rule with fewer conditioning coordinates gives
$`g_A\le H(X\cap D_A)\le pH_*+O(1)`$, by first recording the owner's bit.
Consequently (6)–(8) give
```math
\frac L\phi\ge M(X)\ge (1-b)H_*-\alpha\mathbb E g_A-o(H_*)
 \ge(1-b-\alpha\mu)H_*-o(H_*).
```
If there are no units the omitted average term is zero. Since
$`H_*/L=1+o(1)`$ and $`2/\phi-1=\lambda`$, this implies
```math
\beta(1+\alpha)\le\lambda+o(1).\qquad\text{(9)}
```

### Choosing the deletion size

Since $`a\le s`$, (5) gives $`s\ge25n/12`$. First take any $`2n`$ marks
without credit. Then $`r=m-3n-1\ge n-2`$, and
$`\alpha=2\beta`$. If $`m\le8n`$ we have $`\beta\ge1/5`$, contradicting (9).
Hence we may take $`8<\tau=m/n\le16`$.

Now use
```math
\sigma=\min(s/n,9/2),\qquad
 x=\max\left(25/2-5\sigma,\ 19/6-\sigma,\ 3(9/2-\sigma)/11\right),
```
permitted by (5). In particular $`r\ge(5/2)n-1`$. Up to $`O(1/n)`$,
```math
\alpha=\frac{\sigma-x}{\tau-1-\sigma},\qquad
 \beta=\frac{1+x}{\tau-1-\sigma}.\qquad\text{(10)}
```
If the number of units is zero then $`\sigma=x=25/12`$ up to rounding,
and $`\beta\ge37/155-o(1)>\lambda`$, contradicting (9). Also
$`\alpha/\beta\le9/2`$ and (9) imply that $`\alpha+\beta`$ stays bounded
away from one on the lower side. Indeed if $`\alpha+\beta`$ tended to
a limit at least one, in the limit $`2/11\le\beta\le\lambda`$ and
$`\beta(1+\alpha)\ge\beta(2-\beta)>\lambda`$. Thus $`Q`$ lies in a closed
subinterval of $`(0,1)`$ for all large $`n`$.

## An asymmetric entropy inequality

Set $`\lambda_0=0.236068>\lambda`$. For each of the pairs
```math
(c,K)\in\{(.175,.100),(.225,.071),(.300,.040),(.400,.017)\},
```
we use
```math
t' D(u,v)\le c h(v)+\phi K(t')^2u h(u)
 \qquad(0\le u,v,t'\le1).\qquad\text{(11)}
```
The [arithmetic check](#checking-the-scalar-inequalities) below proves
these four scalar inequalities.

For independent random variables $`U',V'`$ in $`[0,1]`$ this implies
```math
\mathbb E D(U',V')\le c\mathbb E h(V')
                    +\phi K(\mathbb E U')\mathbb E h(U').\qquad\text{(12)}
```
Indeed fix $`v\in(0,1)`$ and $`\rho=\mathbb E U'`$. The function
$`D(u,v)-\phi K\rho h(u)`$ is first convex, then concave, with either
interval allowed to degenerate. Its second derivative has the sign of
```math
\phi K\rho-\frac{uv(1-v)}{1-uv}.
```
On the convex interval, replacing each value by a mixture of the
endpoints of the same mean can only increase the expectation.
The remaining positive part of the law is supported on the concave
interval and can be replaced by its conditional mean. The resulting law
gives mass $`t'`$ to a point $`u`$ and the rest to zero, so $`t'u=\rho`$.
The function vanishes at zero and (11) gives (12) for fixed $`v`$.
Endpoints are immediate, and averaging over $`v`$ finishes.

## Conditioning on the missing point

For fixed $`A`$ write $`i=i(A)`$ and let $`Z_0,Z_1`$ have the laws of $`X`$
given respectively $`i\notin X`$ and $`i\in X`$. Zero-probability branches
may be assigned any law on $`\mathcal F`$ as their terms have weight zero.
Write $`O_A=U\setminus D_A`$ and put
```math
z=\frac1L\sum_{y\in O_A}h_y(Z_1),\qquad
 C=\frac1L\langle V_{O_A}(Z_0),V_{O_A}(Z_1)\rangle .
```
Then $`0\le z\le1`$ and $`0\le C\le\lambda`$ by (8). Summing (12) over
$`O_A`$ and using $`\phi M(Z_0)\le L`$ shows $`C-cz\le K`$ for each of the four
pairs. Let $`\kappa(c)`$ interpolate these pairs linearly starting at
$`(0,\lambda_0)`$, and extend it constantly from $`.400`$ onwards. Thus
```math
C-cz\le\kappa(c)\quad(c\ge0).
```
This function is convex and nonincreasing with slopes between $`-1`$ and $`0`$.

For each coordinate $`y`$ the conditional entropy of the input bit given
its history and the bit at $`i`$ is
$`(1-p)h_y(Z_0)+p h_y(Z_1)\le h_y(X)`$. The losses sum to $`h(p)\le\log2`$.
Using the bounded trace when $`i`$ is absent and $`H(Z_1)\le L`$ gives
```math
g_A\le O(1)+p(1-z)L.
```
Now condition each output bit of the union of two copies of $`X`$ on
the two input histories and both values at $`i`$. The mean absence
probability stays $`1-p_y`$ after averaging, while the vector of mean
features becomes $`(1-p)V(Z_0)+pV(Z_1)`$. The same chain rule as in
(8) gives
```math
L\ge 2M(X)-2\log2-\|(1-p)V(Z_0)+pV(Z_1)\|^2.
```
For the inner product on $`D_A`$ use $`D(u,v)\le h(u)`$, which follows
from $`h(uv)\ge u h(v)`$ by concavity. Thus when $`0<p<1`$ this part costs
at most $`\sum_{y\in D_A}h_y(Z_0)=O(1)`$ by the bounded trace.
The remaining part is $`CL`$. Bound both diagonal terms by $`\lambda_0 L`$
using (8). Average over units, use the bound on $`g_A`$ in the estimate
of $`M(X)`$ preceding (9), and divide by $`L`$. We obtain
```math
\alpha+\beta-\lambda_0\le
 \mathbb E\left[2\alpha p(1-z)-2p(1-p)(\lambda_0-C)\right]+o(1).\qquad\text{(13)}
```

## Extracting the coefficient

For fixed $`z,C`$ the expression in brackets is convex in $`p`$ and zero
at $`p=0`$. By (7) its value is bounded up to $`o(1)`$ by the larger endpoint
value on $`[0,Q]`$. Both endpoint values are at most
```math
2\alpha Q-2Q(1-Q)\left(\lambda_0-
                     \kappa\left(\frac{\alpha}{1-Q}\right)\right).
```
Indeed this bounds the value at $`Q`$ and is nonnegative since
$`\kappa(c)\ge\lambda_0-c`$. Substitution into (13) with $`Q=\mu+\alpha w`$
gives
```math
\beta(1+\alpha)-\frac{\lambda_0}2
 -\lambda_0\left(\frac{\beta^2}2+2\alpha^2\mathbb E w^2\right)
 -\mathbb E\left[2Q(1-Q)\kappa\left(\frac{\alpha}{1-Q}\right)\right]
 \le o(1).\qquad\text{(14)}
```

Hold $`\sigma,x`$ and the tournament offsets $`w`$ fixed and increase
$`\tau`$ to 16 in (10). The first three terms decrease. Indeed at fixed
$`u=\alpha/\beta\in[0,9/2]`$ their derivative in $`\beta`$ is
```math
1+2\beta\left(u-\lambda_0/2-2\lambda_0u^2\mathbb E w^2\right)>0
```
since $`\beta<1`$ and $`\mathbb E w^2\le1/12`$. The subtracted expectation
can only increase, since $`Q-1/2=\alpha w-\beta/2`$ shrinks in magnitude
and $`\alpha/(1-Q)`$ decreases. Thus it suffices to contradict (14)
at $`\tau=16`$.

Put $`\gamma(\sigma)=(\sigma-x)/8`$. At $`\tau=16`$ we have
```math
\gamma(\sigma)\le\frac{\alpha}{1-Q}
 \le\frac{\gamma(\sigma)}{1-\gamma(\sigma)}.
```
Divide $`[25/12,9/2]`$ at
```math
9/4,\quad23/10,\quad7/3,\quad12/5,\quad5/2,\quad8/3,\quad3,\quad4.
```
On each interval $`[l,r']`$ take the affine upper bound $`a'+b'c`$ for
$`\kappa(c)`$ given by its chord on
$`[\gamma(l),\gamma(r')/(1-\gamma(r'))]`$. Here
$`0\le a'\le\lambda_0`$ and $`-1\le b'\le0`$. Apply this chord in (14),
then use $`\mathbb E w^2\le1/12`$ with the remaining coefficient
$`-2(\lambda_0-a')\alpha^2\le0`$. We obtain
```math
\beta(1+\alpha(1+b'))-b'\alpha-\frac{\lambda_0+a'}2
 -(\lambda_0-a')\left(\frac{\beta^2}2+\frac{\alpha^2}6\right)
 \le o(1).\qquad\text{(15)}
```
On each interval $`x`$ is affine in $`\sigma`$ and $`\beta`$ is decreasing
affine in $`\alpha`$ by (10), so the left side is concave in $`\alpha`$.
The [checker](../code/verify-projection.py) evaluates both endpoints
on each interval by rational arithmetic. Its smallest value is
$`90839827/244161150000>0.00036`$. This contradicts (15), proving the
theorem subject to (11).

## Checking the scalar inequalities

Use $`\phi>1.618`$ and $`d=2-\phi<.382`$. By the vector identity,
Cauchy–Schwarz and the entropy inequality used in (8),
```math
D(u,v)^2\le D(u,u)D(v,v),\qquad D(u,u)\le d u h(u).
```
Outside the rectangle
```math
[2^{-13},1-2^{-18}]\times[1/4,1-2^{-18}]
```
these estimates suffice with one improvement. At $`u\le2^{-13}`$, the
vector series gives $`D(u,u)\le u^2\le.112\,u h(u)`$ using
$`13\log2>1/.112`$. At $`v\le1/4`$, $`D(v,v)\le.112\,h(v)`$. Near one use
```math
D(u,u)=(1-u)^2\log(1-u)+(1-u^2)\log(1+u)
       \le 2(1-u)\log2
```
to obtain $`D(u,u)\le.112\,u h(u)`$ for $`u\ge1-2^{-18}`$, and similarly
for $`v`$. Thus in all these regions
```math
D(u,v)^2\le.112\,d\,u h(u)h(v)\le4\phi cK\,u h(u)h(v),
```
giving (11) by the arithmetic-geometric mean inequality.

Inside the rectangle the checker works on boxes $`[a,b]\times[f,g]`$.
For $`u h(u)`$ and $`h(v)`$ it uses the endpoint minima, valid by
log-concavity. For the upper bound on $`D`$ it takes the largest corner
value plus
```math
\frac{g(b-a)^2}{8(1-b)}+\frac{b(g-f)^2}{8(1-g)}.
```
This is the separate linear interpolation error bound, since
$`-\partial_u^2 D=v(1-v)/((1-u)(1-uv))\le v/(1-u)`$ and similarly
after interchange. For the resulting lower bounds $`X'`$ on
$`1.618 K u h(u)`$ and $`Y'`$ on $`c h(v)`$ it suffices to bound $`D`$ by
$`\min_{0<t'\le1}(X't'+Y'/t')`$, equal to $`X'+Y'`$ if $`Y'\ge X'`$,
and $`2\sqrt{X'Y'}`$ otherwise. Only rational comparisons are required.

The checker partitions initially by dyadic distances to the endpoints,
quarters any unresolved box, and fails if depth eight is insufficient.
All logarithms are reduced to $`1\le z\le2`$, using
```math
\log z=2\sum_{j=0}^{15}\frac{w^{2j+1}}{2j+1}+R,\qquad
 w=(z-1)/(z+1),\qquad 0\le R\le\frac{2\cdot9}{8\cdot33\cdot3^{33}}.
```
At scale $`2^{52}`$ flooring the sixteen terms and allowing for the
tail costs at most 17 units. The checker propagates both endpoints
and verifies all four pairs on 4794 boxes, maximum depth five.


---

[References](../references.md) · [Reproducible certificates](../code/README.md)
