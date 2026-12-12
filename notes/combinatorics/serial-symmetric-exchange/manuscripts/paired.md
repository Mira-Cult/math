# Propagating longer cycles

We give a sufficient condition for
[full serial exchange](../README.md#the-open-problem). It allows both
six-element minors excluded in the earlier criterion. Retain the notation of
[the two-minor criterion](six-obstructions.md), including $`T_0,T_1`$.

Use two rank-three matroids on six labels. In $`S`$ there is one parallel pair,
and after simplification there are two three-point lines sharing a point. The
doubled point is on just one of the lines. Thus $`S`$ is the configuration $`S_3`$
of [CM, Figure 1](../references.md#prescribed-and-composite-exchanges). In $`W_3`$
there are exactly three dependent triples, meeting pairwise in three distinct
points. Both matroids are self-dual up to isomorphism. For $`S`$, if the two lines
are $`ee'fg`$ and $`fhi`$ with $`e,e'`$ parallel then the dual has lines $`fghi`$ and
$`gee'`$ with $`h,i`$ parallel, by complementing triples. The complementary triples
for $`W_3`$ have the same intersection pattern.

**Theorem.** For each six-element subset of a finite matroid, consider all
rank-three minors with precisely that ground set. Suppose the following hold.

1. If one is $`T_1`$, then any of them that fails simplicity or cosimplicity
   has the same two-element direct summand as that $`T_1`$.
2. If one is $`T_0`$, none is $`S`$ or $`W_3`$.

Then every pair of bases admits Gabow's two-block orderings, constructible in
deterministic polynomial time with an independence oracle.

The first condition refers to the *labels* of the $`U_{1,2}`$ summand. The other
minor may be obtained by a different contraction and deletion. Both conditions
pass to minors and duals. In particular they hold if $`T_1`$ is excluded and
either $`T_0`$ is excluded, as in the earlier theorem, or both $`S,W_3`$ are
excluded.

Again reduce to disjoint bases $`A,B`$ on their union in $`M`$, and put $`P=M,Q=M^*`$.
Use the
[directed graph on unused labels](six-obstructions.md#a-stopped-sequence) at a
feasible first block $`C`$. Write a directed cycle as
```math
 a_1\to b_1\to a_2\to b_2\to\cdots\to a_k\to b_k\to a_1 ,
 \qquad k\ge2 .
```
Row indices and column indices are cyclic modulo $`k`$. Let $`R`$ be the rows $`a_i`$
and $`F`$ the columns $`b_i`$. We first consider cycles whose vertices induce
exactly the displayed arcs. In each of $`P,Q`$ the allowed replacements between
$`R`$ and $`F`$ form a matching $`f`$, respectively $`a_i\mapsto b_i`$ and
$`a_{i+1}\mapsto b_i`$. Thus $`(C-R)\cup F`$ is feasible, since contracting $`C-R`$
gives parallel pairs in each matroid.

We repeatedly use the following test. Suppose three basis rows and three outside
columns give a support pattern consisting of a matching and just one extra
entry. Contract all other basis labels and restrict to the six. The resulting
minor is $`T_1`$. The unaffected matched pair splits off, and the four remaining
elements form a line with one parallel pair. Thus it suffices for a
contradiction to find a rank-three minor on those same six labels in the
opposite matroid with a loop or parallel pair and with the unaffected pair no
longer a direct summand. Indeed one can dualize this second minor and apply
condition 1. A missing replacement on the pair certifies it cannot be a direct
summand when one label is in the basis and the other outside.

## Moving an induced cycle back one step

Suppose such a cycle occurs just after the exchange of $`x`$ for $`y`$. Either the
same induced cycle occurs immediately before, or the exchange can be replaced by
$`k+1`$ feasible exchanges using $`x,y,R,F`$, with one additional possibility for
$`k\ge3`$. In that possibility we get $`k-1`$ feasible exchanges followed by a
simultaneous exchange on the last two pairs.

In each matroid contract $`C-(R+y)`$ and restrict to $`R,F,x,y`$. In the resulting
rank-$`(k+1)`$ matroids the following sets are bases.
```math
 X=R+x,\qquad D=R+y,\qquad Y=F+y .
```
The support of $`x`$ at $`D`$ has the form $`I+y`$ with $`I\subseteq R`$. The support of
$`f(r)`$ contains $`r`$ and contains only the possible additional point $`y`$. Let
$`J\subseteq F`$ consist of columns with this additional point. Dualizing the two
local matroids and complementing all local states interchanges $`I,J`$ and changes
each matching to its inverse. It preserves the desired alternative after
interchanging the roles of the rows and columns and of $`x,y`$.

For $`k=2`$, if one local matroid is $`T_1`$, its two-element direct summand must be
some $`r,f(r)`$. Indeed the support of $`f(r)`$ contains $`r`$ for each $`r`$, and if
$`y,x`$ formed a direct summand the matroid would be $`T_0`$. The opposite matroid
has no such summand by its shifted matching. Hence it must be simple and
cosimple by condition 1 applied after dualizing the opposite projection. Both
$`I,J`$ are then full there, since otherwise there is a parallel pair in this
matroid or its dual. In the $`T_1`$ matroid at least one of $`I,J`$ is nonempty. We
will handle this case below by the full-set construction.

For $`k\ge3`$, each of $`I,J`$ has size zero, one or $`k`$. If $`I`$ hits two rows $`r,s`$
but misses $`t`$, retain rows $`r,s,t`$ and columns $`x,f(r),f(t)`$ after contracting
the other basis labels. This gives the $`T_1`$ test with unaffected pair $`t,f(t)`$.
In the opposite projection each matched column is a loop or parallel to a row by
the shifted matching, and $`f(t)`$ cannot replace $`t`$. This is a contradiction.
The assertion for $`J`$ follows by duality.

Except for the $`k=2`$ case already set aside, we record the behavior in a single
matroid.

* If $`I`$ or $`J`$ is empty, the matching persists unchanged at $`X`$, since $`x,y`$ are parallel or all $`r,f(r)`$ are parallel. The other set cannot be a singleton. Indeed sizes $`(0,1)`$ give $`T_1`$ on retaining $`x,y`$ and two suitable matched pairs, and $`(1,0)`$ is dual.
* Suppose $`I=\{r\},J=\{f(r)\}`$. Then $`x,f(r)`$ span the line of $`r,y`$. They cannot be parallel, as that would give $`T_1`$ upon retaining just this line and one of the other pairs. Hence the matching again persists at $`X`$.
* Suppose $`I=\{r\},J=\{f(s)\}`$ with $`r\ne s`$. After contracting $`x`$, the element $`y`$ is parallel to $`r`$, and $`f(s)`$ has support $`\{r,s\}`$ on $`R`$, since it was on the line of $`y,s`$ and $`x`$ was outside this line. Every other column remains parallel to its row. This gives $`T_1`$ on these two pairs and a third pair if $`k\ge3`$. For $`k=2`$ the original matching persists with one extra entry at $`X`$.

Each $`T_1`$ just encountered contradicts the hypotheses. For $`k=2`$ we set that
case aside. For $`k\ge3`$, if the six labels consist of three matched pairs, use
the opposite projection contracting $`y`$ and all unretained rows. It has at most
singleton supports on the three columns, and misses every designated matched
entry. If the labels are $`x,y`$ with two matched pairs, contract the other rows.
At least one of the two columns in the opposite projection loses its shifted
row, since a proper nonempty set of indices cannot be invariant under cyclic
shift by one. Thus the column is a loop or parallel to $`y`$. Neither original
matched entry is allowed there, and the unaffected pair of the $`T_1`$ was one of
these two.

In either singleton case $`F+x`$ is a basis. In the aligned case $`x,f(r)`$ span
$`r,y`$. In the other case $`x,f(r)`$ also span $`r,y`$, and $`f(s)`$ is outside this
line. Every other column is parallel to its row.

Now consider both matroids together, including the case set aside. If $`I=R`$ in
$`P`$ and $`a_i\in I`$ in $`Q`$, exchange $`a_i`$ for $`y`$, then
```math
 a_{i+t}\text{ for }b_{i+t-1}\quad (1\le t\le k-1),
 \qquad\text{then }x\text{ for }b_{i-1}.
```
Indeed, after contracting $`y`$, at each intermediate state the inserted columns
represent their matched rows. The only missing row in $`P`$ is $`a_{i+t}`$ and in
$`Q`$ it is $`a_i`$, also for $`t=0`$. In either matroid $`x`$ fills that gap. The same
argument with reversed indexing applies if $`I`$ is full in $`Q`$ and nonempty in
$`P`$. By duality the same conclusion holds for $`J`$ full in one matroid and
nonempty in the other.

Exclude these alternatives for the moment. If neither matroid has $`I,J`$ both
nonempty with at least one full, the single-matroid observations suffice. The
only possible change is an extra entry at $`X`$ for $`k=2`$ with two misaligned
singleton sets. The other matroid must have sizes $`(0,0)`$ or $`(1,1)`$, so $`F+x`$
is a common basis. The extra entry is in the other matching. Use it first, reach
$`F+x`$ by the remaining row-column exchange, then exchange $`x`$ for $`y`$.

It remains to consider, up to duality and reindexing, the case $`I=R`$ and
$`J\ne\varnothing`$ in $`P`$. Then $`I`$ is empty in $`Q`$, so $`J`$ in $`Q`$ must also be
empty, as it cannot be a singleton or full. In $`Q`$ all pairs $`x,y`$ and
$`a_{i+1},b_i`$ are parallel. Choose $`b_j\in J`$ in $`P`$ and use
```math
 a_{j+t}\text{ for }b_{j+t-1}\quad (1\le t\le k),
 \qquad\text{then }x\text{ for }y .
```
For $`1\le t<k`$ in $`P`$, the retained $`a_j`$ and inserted $`b_j`$ span $`y`$. Modulo
$`y`$ the matched columns represent their rows and $`x`$ fills the only gap
$`a_{j+t}`$. If $`F+x`$ is a basis in $`P`$ we are done.

Suppose it is not. Then the support of $`x`$ at $`Y`$ is all of $`F`$ and excludes
$`y`$, by contracting $`y`$ and using $`I=R`$. At $`Y`$ the support of $`a_i`$ is $`b_i`$
with the additional label $`y`$ exactly when $`b_i\in J`$, by the line of $`a_i,y`$.

For $`k=2`$ this is impossible. If $`J=\{b_j\}`$ let $`i\ne j`$. We get $`S`$, since
$`a_i`$ is parallel to $`b_i`$ and the lines $`b_i,b_j,x`$ and $`y,b_j,a_j`$ meet at
$`b_j`$. If $`J=F`$, the three lines are $`x,b_1,b_2`$ and $`y,b_i,a_i`$ for $`i=1,2`$.
The only possible additional dependent triple would be $`X`$, which is a basis.
Thus this is $`W_3`$. Both contradict condition 2 because the opposite matroid is
$`T_0`$.

For $`k\ge3`$ we have obtained $`k-1`$ single exchanges and a final simultaneous
exchange of two pairs, from the intermediate block after those single steps to
$`Y`$. These remaining two pairs form a checkerboard. Indeed the only moves
allowed in $`Q`$ would be $`a_j`$ for $`b_{j-1}`$ or $`x`$ for $`y`$. In $`P`$ the former
would give $`F+x`$ and the latter $`Y-b_{j-1}+a_j`$, both dependent. Therefore the
two matchings are opposite by basis exchange. After the simultaneous exchange
the inverse checkerboard is present at $`Y`$, since the parallel pairs just switch
roles.

## Propagation along a longest sequence

Take a longest sequence of single exchanges and suppose it stops early. Every
induced cycle at the stopped state persists backwards to the start. Indeed a
replacement by $`k+1`$ singles at the first failure of persistence would lengthen
the sequence. Follow these steps and replay the original later steps with $`R`$
replaced by $`F`$, feasible by persistence at all later levels.

In the remaining $`k\ge3`$ alternative, follow the $`k-1`$ singles and move the
final checkerboard *forward* through these same later steps. To commute it past
the next exchange, apply the $`k=2`$ assertion in reverse to that single exchange
and the inverse checkerboard. Either the two-pair exchange and the single
exchange become three singles, after which all remaining steps can be replayed,
or the inverse checkerboard persists. In the latter case perform the single
exchange first and then the two-pair exchange, which gives the same endpoint.
The two-pair exchange can now be moved on in the same way. Even if it reaches
the end, we can omit it and still have lengthened the original sequence by
$`k-2`$. Thus neither alternative is possible.

## A cycle through a specified arc

At the stopped state take any $`Q`$-arc on a cycle and a shortest cycle containing
that arc. Number the vertices as above with specified arc $`b_k\to a_1`$. We show
that $`A-a_1+b_k`$ is not a basis of $`P`$.

On these vertices the $`P`$-arcs are exactly the diagonal $`a_i\to b_i`$. Indeed
$`a_i\to b_j`$ with $`i<j`$ would shorten the cycle while preserving the arc, and
$`a_{j+1}\to b_j`$ is opposite to a cycle arc. Any other $`a_i\to b_j`$ with $`i>j`$
of minimum gap gives a matching plus just one extra entry on indices $`j,j+1,i`$,
which gives $`T_1`$ with unaffected pair $`a_{j+1},b_{j+1}`$. But in the opposite
projection $`b_j`$ has support exactly $`a_{j+1}`$, by shortestness and absence of
opposite arcs. This parallel pair rules out the designated direct summand,
giving a contradiction.

For $`Q`$, match $`b_i`$ to $`a_{i+1}`$ for $`1\le i<k`$, and $`b_k`$ to $`a_1`$. Among the
first $`k-1`$ pairs, $`b_i\to a_{j+1}`$ for $`i<j`$ would shorten the cycle and
$`i=j+1`$ gives opposite arcs. Again the minimum-gap argument gives exactly the
matching on that block. On indices $`j,j+1,i`$ giving $`T_1`$ in $`Q`$ the opposite
projection has a loop $`b_j`$, since its row $`a_j`$ is omitted. It lacks the
designated matched entry by the exact diagonal in $`P`$. Possible additional
entries are
```math
 b_k\to a_{i+1}\quad (i\in H\subseteq\{1,\ldots,k-2\}),
 \qquad b_i\to a_1\quad (i\in K\subseteq\{2,\ldots,k-1\}).
```
Both $`H,K`$ have size at most one since each misses one of the $`k-1`$ pairs.
Indeed use the two hit rows and one missed row argument for $`I`$ above, or its
dual for $`J`$, on this leading block. The exact diagonal in $`P`$ again makes the
matched columns loops or parallel to rows, with every designated matched entry
missing. If there is an index in exactly one set and another index outside both,
these two pairs and the last give $`T_1`$, impossible for the same reason. The
only remaining case with $`H\ne K`$ is $`k=3`$, $`H=\{1\},K=\{2\}`$. This gives $`S`$ in
$`Q`$, with $`b_1`$ parallel to $`a_2`$ and lines $`a_1,a_2,b_3`$ and $`a_1,a_3,b_2`$. The
opposite projection is $`T_0`$, violating condition 2.

If $`H=K=\varnothing`$ then the cycle is induced and persists backwards, proving
our assertion. If $`H=K=\{i\}`$, the two intervals $`[1,i]`$ and $`[i+1,k]`$ each give
an induced cycle, using respectively $`b_i\to a_1`$ and $`b_k\to a_{i+1}`$. Both
cycles thus persist backwards. We claim the full $`P`$ matching also persists. At
each backward step use the single-matroid observations with all $`k`$ pairs in
$`P`$. We justify their $`T_1`$ tests using projections of $`Q`$ at the *stopped*
state. This state still contains $`y,R`$ and omits $`x,F`$ for any such pivot. The
stopped supports of the columns on $`R`$ are singletons except for $`b_i,b_k`$,
whose supports are both $`\{a_1,a_{i+1}\}`$. Every diagonal entry is missing.

For the size test on $`I`$, if both retained matched columns are exceptional, the
three retained rows include $`a_i,a_k`$ and hence at most one of $`a_1,a_{i+1}`$.
Thus there is still a loop or parallel pair. The transposed pattern works for
$`J`$. For the singleton cases retaining three matched pairs, at least one column
is ordinary. For a test retaining $`x,y`$ and two matched pairs, choose the
unaffected pair at the first index of the interval other than that of the
affected pair. Its column loses its shifted row and has support contained in
$`\{y\}`$. These are all the tests needed. Since $`k\ge4`$, the only possible
failure of persistence has both $`I,J`$ nonempty and at least one full. Choose
distinct indices $`p,q`$ within one interval with $`a_p\in I`$ and $`b_q\in J`$,
possible since both intervals have at least two indices. Then $`X-a_p+b_q`$ is a
basis of $`P`$, because $`a_q,b_q`$ span $`y`$ and $`x`$ can fill the missing row $`a_p`$
modulo $`y`$. This contradicts persistence of that interval's induced cycle. Thus
the full $`P`$ matching persists, again excluding $`A-a_1+b_k`$.

The
[source component and symmetric exchange argument](six-obstructions.md#the-contradiction)
now applies without change and proves the theorem. For the algorithm, extend
greedily to a stopped sequence. For each $`Q`$-arc on a cycle find a shortest such
cycle by breadth-first search. Scan the sequence backwards for the induced cycle
or the two induced cycles above. If no lengthening is found then the same
contradiction applies. Each displayed construction uses polynomially many basis
queries, since one need only try the indicated indices, orientations and duals.
Every lengthening adds at least one step.

## An example with a $`T_1`$ minor

Let $`n\ge60`$, $`h=\lfloor n/3\rfloor`$, and take $`2n`$ labels including a set $`Z`$
of size $`n-3`$. On the remaining $`n+3`$ labels take a rank-three matroid $`N`$. Its
simplification has just two lines with at least three points, disjoint and of
sizes $`3,h`$. Double one point on the short line and one point on neither line.
This defines a matroid since the triples of distinct points not contained in
either line satisfy basis exchange. Let $`D`$ consist of the four labels on the
short line and the doubled point off it, including both copies.

On all labels define the rank function
```math
 r_0(L)=\min\{|L|,n-3+r_N(L-Z)\}.
```
Indeed the sets of full cardinality rank are hereditary. When equality with the
second bound prevents automatic augmentation, a larger independent set has
larger outside rank and supplies an element raising it. Taking a basis of $`L-Z`$
in $`N`$ and adding arbitrary remaining labels of $`L`$ up to the bound gives the
stated rank. Let $`T`$ be the union of $`n-9`$ labels in $`Z`$ and six singleton labels
outside $`Z`$ on neither line. View the six remaining labels of $`Z`$ as the edges
of $`K_4`$. Remove from the basis family the four sets consisting of $`T`$ and a
triangle. Each removed set and every one-exchange neighbor is an original basis,
and no two removed sets are neighbors. Thus basis exchange still holds. If one
replacement lands on a removed basis, every other replacement of the same
element towards the second basis works, and there must be one. Call the new
matroid $`M`$.

Every rank-three minor on six labels can be obtained by contracting an
independent set $`I`$ of size $`n-3`$ and restricting. Indeed lift a basis of the
minor as in the
[two-minor criterion](six-obstructions.md#comparison-with-split-matroids). The
removal of bases changed no independent sets of size at most $`n-1`$, since one
can alter a removed extension by one exchange. If $`I\ne Z`$ the rank-three
projection has at most one nontrivial parallel class. A pair of remaining labels
$`e,f`$ is dependent exactly if $`r_N((I\cup\{e,f\})-Z)<2`$, and $`I-Z`$ is nonempty.
Thus $`T_0,T_1`$ can occur only in $`M/Z=N`$, which has just two doubled points. The
only $`T_1`$ there is on $`D`$. Every other projection on $`D`$ is uniform. Indeed a
label in $`I-Z`$ is outside the lines spanned by any two distinct points of $`D`$,
so adjoining any triple of $`D`$ gives full rank, and no removed basis meets $`D`$.
Both conditions hold.

These examples are not base-orderable since contracting $`T`$ and retaining the
six edges gives the cycle matroid of $`K_4`$
[as in the gluing argument](gluing.md#a-family-outside-the-regular-and-split-classes).
They are nonbinary by the $`h`$-point line and admit complementary bases by
adjoining to $`Z`$ any basis of $`N`$. The girth is $`n-1`$ by $`Z`$ with a doubled
point, and the largest hyperplane has size $`n-3+h`$. Indeed this follows from the
rank formula, and every originally spanning set of size at least $`n+1`$ remains
spanning by a one-exchange alteration. Thus cogirth is $`n+3-h`$ and the deficit
sum $`h`$ exceeds $`n/4`$. The connectivity function at a cut with smaller side of
size $`s`$ is at least $`\min(s,n-h)`$. For $`s\le n-h+2`$ this follows from the girth
and cogirth, and otherwise the two ranks are at least $`n-h+3`$ and $`n-2`$. In
particular these are connected nonsplit examples by the
[earlier criterion](six-obstructions.md#comparison-with-split-matroids).
