# A sparse support in either test

Use the [prefix framework](long-prefixes.md#framework) for
[Gabow's two-block problem](../README.md#the-open-problem), with the two occurrence
bases $`A,B`$, tests $`P=M,Q=M^*`$ and permitted rows $`S\subseteq A`$,
$`|S|=s`$. For $`T\subseteq S`$ put $`P^T=P/(A-T)`$ and similarly for $`Q`$.
All initial supports are taken at $`A`$ and restricted to $`S`$.

**Theorem.** Fix integers $`k\ge2`$, $`L\ge1`$, put $`K=4096k`$, and suppose
```math
 s\ge L K^{150}.
```
If each column has initial support of size at most $`L`$ in at least
one test, there are $`k`$ serial symmetric exchanges using only rows
in $`S`$. The test may vary by column.

More generally let $`B_0`$ be the set of columns whose initial supports
in **both** tests have size greater than $`L`$. Either we find $`k`$ steps
or we find a set $`R\subseteq S`$ with
```math
 |R|\ge s/(LK^{145})
```
such that for every $`U\subseteq R`$ and every partition $`B_0=J+J'`$
we have
```math
 r_{P^U}(J)+r_{Q^U}(J')\ge |U|-4k.                       \tag{1}
```
The construction is deterministic and polynomial time with an
independence oracle.

In particular $`B_0=\varnothing`$ gives $`\Omega((s/L)^{1/150})`$
steps as $`s/L`$ grows. A few exceptional columns can be allowed.
For example, if $`B_0`$ is the union of two sets of respective ranks
at most $`d`$ in $`P^S,Q^S`$, then (1) fails for $`U=R`$ as soon as
$`s/(LK^{145})>4k+2d`$.

Designate each column $`c\in B-B_0`$ as type $`P`$ or type $`Q`$ by
choosing a test with small support, and denote that support by
$`D_c`$. We will find many large sets on which columns of each type
can be controlled, each set with its own small list of rows to avoid.

## One run

Use any pool $`S'\subseteq S`$ of at least $`s/2`$ rows.
We either find $`k`$ steps or produce disjoint $`I,Z\subseteq S'`$ with
```math
 |I|\le 3k,\qquad |Z|\ge s/K^{70}.                        \tag{2}
```
The type $`P`$ columns with $`D_c`$ meeting $`Z`$ and avoiding $`I`$ will have
total rank at most $`2k`$ in $`Q^Z`$, and likewise with $`P,Q`$ interchanged.

Apply the [polynomial reduction](polynomial.md) on $`S'`$ with
$`\Delta=\lfloor s/K^{64}\rfloor`$, using
$`k^2 K^{60}\Delta\le s/2`$. Unless we find $`k`$ steps, we may append
one more column with any of more than $`\Delta`$ choices for its row.
This gives a reachable family $`(X+x,Y)`$ for $`x\in T`$ with
$`X+T\subseteq S'`$, $`|T|>s/K^{64}`$, $`|X|+1=|Y|<k`$.
Use the [projected pair](exchange-families.md#the-projected-pair)
$`N_P,N_Q`$ obtained in the two tests by contracting $`A-(X+T)`$ and
$`Y`$ and keeping $`T+(B-Y)`$. In each test $`T`$ is a circuit and every
$`T-x`$ is a basis.

For a type $`P`$ column $`c\notin Y`$ with $`D_c\cap X=\varnothing`$,
the set $`T-D_c`$ is one class in its partition in $`N_P`$, including
the one-class convention for a loop. Indeed in $`P^{X+T}`$ the support
at $`X+T`$ is exactly $`D_c\cap T`$. For any $`x\in T-D_c`$, the basis
$`Y+(T-x)`$ contains this support, so the fundamental circuit persists
there and after contracting $`Y`$. Thus $`D_c\cap T`$ is the exception
set for this class. Use the corresponding rule for type $`Q`$.

Construct one [block and directed graph](exchange-families.md#blocks-and-acyclic-graphs)
of each type on $`T`$, using just the columns of that type outside $`Y`$
whose $`D_c`$ miss $`X`$. Start with a single unmarked row and enlarge
each block by shortest directed cycles until successful or its graph
is acyclic. These constructions use only the class property just
proved and the circuit $`T`$ in each test. In particular a bound on
the other classes is unnecessary. If a block has at least $`k`$ markers,
its deletion order gives the target. A directed path on more than
$`k^2+1`$ vertices of a final acyclic graph also suffices, by the
[long path construction](exchange-families.md#lifting-a-long-path).

Otherwise let $`I`$ consist of $`X`$ and all rows of the two blocks,
including both unmarked rows, hence $`|I|\le3k`$. The two graphs
have at least $`|T|-2k-2kL`$ common vertices since each marker
excludes at most $`L`$ rows. Group these vertices by the lengths
of longest paths starting there in the two graphs, counting vertices.
The largest group $`Z`$ has no internal arc in either graph and has size
at least
```math
 (s/K^{64}-2k-2kL)/(k^2+1)^2\ge s/K^{70}.
```

Take a type $`P`$ column $`c`$ with $`D_c`$ meeting $`Z`$ and avoiding $`I`$.
If $`c\notin Y`$ it is an available witness for the type $`P`$ graph.
In particular it is not a marker, since every marker's exception
set meets its own block rows. Let $`C`$ be the markers of this block.
Any row of $`Z`$ in the support of $`c`$ at the block basis in $`N_Q`$
would receive an arc from any row of $`D_c\cap Z`$, possibly a loop.
There is no such arc. Consequently $`c`$ is spanned by $`(T-Z)+C`$
in $`N_Q`$, hence by
```math
 (A-(X+T))+Y+(T-Z)+C\ \subseteq\ (A-Z)+Y+C
```
in $`Q`$. The last conclusion holds for $`c\in Y`$ as well.
This gives the desired bound of $`|Y|+|C|\le2k`$ in $`Q^Z`$.
Interchange the tests to finish the run.

## Choosing the rows and the run

Perform $`N=\lfloor s/(20k)\rfloor`$ runs. On each run exclude from
$`S`$ all earlier sets $`I_i`$, leaving at least $`s/2`$ rows by (2).
If none succeeds the sets $`I_i`$ are disjoint, while the $`Z_i`$
may overlap. Put
```math
 h=\left\lfloor s/(L K^{73})\right\rfloor.
```
Choose $`H`$ consisting of the $`h`$ rows lying in the most sets $`Z_i`$.
By averaging over all rows of $`S`$,
```math
 \sum_{i=1}^N |H\cap Z_i|\ge Nh/K^{70}.
```

For each $`x\in H`$ take a basis in $`Q^H`$ of the type $`P`$ columns
with $`x\in D_c`$ and similarly in $`P^H`$ for type $`Q`$. This selects
at most $`2h`$ columns per row. Discard an incidence $`x\in H\cap Z_i`$
if any column selected at $`x`$ has $`D_c`$ meeting $`I_i`$.
Each selected column costs at most $`L`$ incidences per row at which
it is selected, by disjointness of the $`I_i`$. The total loss is
at most
```math
 2h^2L \le 2hs/K^{73} < Nh/(2K^{70}).
```
Thus for some $`i`$ the set $`R`$ of surviving rows of $`H\cap Z_i`$
has size at least $`h/(2K^{70})\ge s/(L K^{145})`$.

All type $`P`$ columns selected at any row of $`R`$ meet the conditions
of run $`i`$, so their combined rank in $`Q^{Z_i}`$ is at most $`2k`$.
This persists in $`Q^R`$ by contraction. They span every type $`P`$
column with $`D_c`$ meeting $`R`$, since the basis chosen at a row
of intersection spans it in $`Q^H`$, and $`R\subseteq H`$. Thus all
those columns together have rank at most $`2k`$ in $`Q^R`$.
The type $`P`$ columns with $`D_c`$ missing $`R`$ are loops in $`P^R`$.
Interchanging the tests accounts for every type $`Q`$ column.

For any $`U\subseteq R`$ these rank bounds persist in the two
projections onto $`U`$. Assign all columns outside $`B_0`$ to their
loop or bounded-rank test as above, and split $`B_0`$ arbitrarily.
The [rank inequality](long-prefixes.md#framework) and subadditivity
give (1), proving the theorem. The number of runs is at most $`s`$.
All graphs, support tests and projected bases can be constructed
with polynomially many independence queries by the algorithms
cited above and greedy basis selection in the projections.
