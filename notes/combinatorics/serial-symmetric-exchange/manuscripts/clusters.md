# Combining exchange families along paths and cycles

Use the [prefix framework](long-prefixes.md#framework) with tests $`P,Q`$.
Suppose $`|X|=t-1`$, $`|Y|=t`$, and for each $`x\in S`$ we have a path to
$`(X+x,Y)`$, with $`S`$ consisting of permitted rows outside $`X`$.
In the [projected pair](exchange-families.md#the-projected-pair)
$`N_P,N_Q`$ each $`S-x`$ is a basis. There is no restriction on the
matroids or the number of classes in general. For this argument
we require two classes for certain columns on selected subsets.

**Composition lemma.** Take pairwise disjoint nonempty subsets
$`T_1,\ldots,T_m`$ of $`S`$, $`m\ge2`$. In the projections contracting all
other rows of $`S`$, let $`Z=T_1+\cdots+T_m`$. Suppose distinct unused
columns $`c_1,\ldots,c_{m-1}`$ have the following two-class partitions of
$`Z`$ in the two tests. We specify one class, the other being its
complement in $`Z`$.

* In $`P`$, column $`c_i`$ has class $`T_i`$.
* In $`Q`$, column $`c_i`$ has class $`T_{i+1}`$, with the additional
  option of using $`T_1`$ instead of $`T_m`$ for $`c_{m-1}`$.

Then one may first take any extension in the family on $`T_1`$ using
only rows of $`T_1`$. Appending $`c_1`$ with any row of $`T_2`$ produces
a new reachable family on $`T_2`$. Take any extension there using
only rows of $`T_2`$, and proceed in the same way until finishing with
any such extension on $`T_m`$. Thus the $`m-1`$ linking steps and all
the chosen extension lengths add. The lemma applies to a directed
path on these sets, or to a cycle on the first $`m-1`$ sets followed
by a family on the remaining set $`T_m`$.

## Separating the circuits

We use a single-test observation. When $`Z`$ is a spanning circuit and
a column $`c`$ has two classes $`D,Z-D`$, both $`D+c`$ and $`(Z-D)+c`$
are circuits by the support rule. On contracting $`c`$, the restriction
to $`Z`$ becomes the direct sum of circuits $`D`$ and $`Z-D`$, since these
are circuits whose ranks sum to the rank of the restriction.

Suppose another column $`e`$ has class $`F`$ disjoint from $`D`$, with
$`D+F\ne Z`$. In the contraction, $`F+e`$ is still a circuit. Indeed $`F`$
is independent there, while $`e`$ is spanned by $`F`$ and previously
could not be spanned by a proper subset. The latter remains true
since $`c`$ is outside the closure of $`F`$ before the contraction.
Also $`e`$ is spanned by $`(Z-D)-F`$. In fact $`e`$ lies both in the
closure of $`Z-D`$ and in the closure of $`D+((Z-D)-F)`$. Adjoining
$`D`$ to a subset of $`Z-D`$ gives no additional span within the closure
of $`Z-D`$ by the direct sum. In the circuit $`Z-D`$, the partition
for $`e`$ therefore has just the two classes $`F,(Z-D)-F`$. The latter
is a class by the support $`F`$ at any basis omitting a row outside
$`F`$. The rows of $`F`$ are in a single class since $`e`$ is spanned by
$`(Z-D)-F`$, so no two of them are separated.

Iterating, contracting any selection of the linking columns in one
test splits $`Z`$ into a direct sum of the circuits on their indicated
classes and a circuit on the residual set. For each uncontracted
linking column its two-class partition persists on the residual
set whenever both classes remain nonempty.

## Constructing the sequence

Write $`Z_i=T_i+\cdots+T_m`$. At stage $`i`$ contract all linking
columns already used, the rows of $`Z-Z_i`$ that have stayed in the
basis, and the columns used in the earlier internal extensions.
These are subsets of the current basis, and the contractions can be
made in any order. Our invariant in these projections is that
$`Z_i-x`$ is a basis in the first test for every $`x\in Z_i`$, and
a basis in the second test for every $`x\in T_i`$. For all $`x\in T_i`$
the corresponding states are reachable. This holds initially.

Suppose $`i<m`$. Contracting the earlier linking columns first, we
see that in the first test $`c_i`$ is spanned by $`Z_i-T_i`$, and forms
a circuit with that set. Every later linking column $`c_j`$ is
spanned by $`T_j\subseteq Z_i-T_i`$. These spanning properties
persist through the other contractions. In the second test $`c_i`$
forms a circuit with $`T_{i+1}`$ after contracting the earlier linking
columns. This follows directly from the indicated class unless this
is the final column closing a cycle. In that case the residual
circuit just before contracting $`c_i`$ in the observation above
is $`T_1+T_m`$, and the two classes are $`T_1,T_m`$.

Both indicated circuits containing $`c_i`$ persist in the actual
projections. Indeed the earlier linking columns alone give the full
support on the respective set. The additional contractions leave
these supports unchanged since they come from additional elements
of a basis containing $`Z_i-T_i`$. Here one may take the basis given
by any starting choice in $`T_i`$.

Now make the desired extension within $`T_i`$. At each of its states
the basis contains all of $`Z_i-T_i`$, so no remaining linking
column could have been used, by the first test. The supports of
$`c_i`$ at the end are still exactly $`Z_i-T_i`$ and $`T_{i+1}`$,
respectively, by these circuits. Thus we can exchange $`c_i`$ with
any row of $`Z_i-T_i`$ in the first test and any row of $`T_{i+1}`$
in both tests. After making the contractions for the next stage
we have precisely the invariant asserted there. Finally the
extension on $`T_m`$ needs no further step. This proves the lemma.
