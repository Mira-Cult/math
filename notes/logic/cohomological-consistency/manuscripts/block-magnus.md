# A prescribed block for prime-field rounding

We refine the [class argument](nilpotent.md) for prime-field tables.
One can prescribe a point-mass marginal on one whole block, even
when the larger tables give nonzero entries to assignments differing
there. A second refinement counts readings of constraint tuples
instead of whole vertices. This saves a multiplicative arity factor.

**Proposition.** Let the domains be finite $`p`$-groups, possibly different
at different variables, with subgroup coset constraints. Partition variables
into blocks, every row meeting at most $`r\ge1`$ blocks. Write $`G`$ for the
product of the variable groups. For $`G\ne1`$, let $`C`$ be its class and put

```math
e_i=\log_p\exp\gamma_i(G),\qquad D=\max_{1\le i\le C}i p^{e_i-1},
 \qquad L=[D]_p.
```

Here $`[d]_p`$ is the largest power of $`p`$ not exceeding $`d`$.
One compatible system of mass-one $`\mathbb F_p`$-tables on locally legal
assignments through width $`r+L-1`$ in blocks gives a solution.
If the table on a specified entire block is the point mass at $`a`$,
a solution exists with that block equal to $`a`$. In particular this
holds for any prescribed pin inside one block of a stable family,
by extending to the whole block first. For $`G=1`$ width $`r`$ suffices.

**Grouping.** Give each block the product of its variable groups.
Extend every row to the full blocks it meets by pulling its coset back
along the coordinate homomorphism. The result is a coset unless empty,
which local legality rules out. This also treats repeated variables.
Use the tables on unions of whole blocks. Thus we may write $`x`$ for a
block, with group $`G_x`$, and the given pin is a point mass on $`G_{x_0}`$.
Remove true nullary rows. We use one vertex for each $`x`$ with alphabet
$`G_x`$, and one vertex for each row with alphabet its full coset, with
an arrow from that vertex to each block of the row.

## A filtration by individual block readings

As in the class bound, let $`\Omega`$ be the unrestricted product of the
alphabets $`D_v`$ over all vertices of this diagram. Write $`B_v`$ for the
blocks at vertex $`v`$, a singleton at a block vertex and the scope at a
row vertex. A reading at $`v`$ is one of its block projections, the identity
at a block vertex. Let $`A_t\subseteq\mathbb F_p^\Omega`$ be spanned by
products of functions of at most $`t`$ individual readings in total.
In particular a factor on $`v`$ may be a function of a subset
$`J_v\subseteq B_v`$ of its readings, with $`\sum_v|J_v|\le t`$.
Use any expression as a function on the full product of the indicated
block groups, then restrict to $`D_v`$. We have $`A_t A_u\subseteq A_{t+u}`$.

For $`t\le L`$ integrate these expressions against the raw table on
$`\bigcup_v J_v`$, interpreting each reading as the original block value.
This defines a linear functional $`m`$ on $`A_L`$. To see well-definedness,
choose a basis in each $`\mathbb F_p^{D_v}`$ by starting with one and then
adding independent restricted functions of subsets of readings in
increasing order of subset size. Keep a particular representative and
give the basis element that subset size as its cost. Such a basis is
complete since $`D_v`$ is a subset of the product on $`B_v`$.
The tensor products of cost at most $`t`$ form a basis of $`A_t`$ by
expanding each factor in the chosen basis.

Define $`m`$ first on these basis tensors by their selected representatives.
In an arbitrary product using at most $`L`$ readings, change one factor
at a time to its basis expansion, without increasing its cost. For a
positive-cost factor at $`v`$ all other factors together use at most
$`L-1`$ readings. Add all of $`B_v`$ to those blocks, giving at most
$`r+L-1`$ blocks. On the legal tuples of this common context the expansion
is an actual equality of functions since the value at $`v`$ belongs to
$`D_v`$. Marginal compatibility thus gives equality of the original and
expanded integrals. Constants require no such check. This proves the
assertion without assuming that all assignments on a smaller context
extend through the row.

Take $`I_t`$ spanned by

```math
(f(\omega_x)-f(\alpha(\omega_v)))g(\omega),
 \qquad \alpha:D_v\longrightarrow G_x,\quad
 f:G_x\longrightarrow\mathbb F_p,\quad g\in A_{t-1}.
```

Both terms read the same block on raw assignments. Thus $`m(I_t)=0`$
and $`m(1)=1`$. The product inclusion $`I_t A_u\subseteq I_{t+u}`$
and nesting are immediate. Choose projections $`P_t:A_t\to A_t`$
with kernel $`I_t`$, fixing one. Choose also retractions
$`R_t:\mathbb F_p^\Omega\to A_t`$. These are vector space splittings.

The proof of the class bound over $`\mathbb F_p`$ now applies with
$`t_j=[\lfloor D/j\rfloor]_p`$. It uses just the filtered product and
ideal rules, these splittings and the functional $`m`$. The arrow
comparison also still works. Every function on $`G_x`$ and its pullback
by one arrow costs one, and a pointwise product of functions on that
same block or same reading still costs one. The comparison requires
no unrestricted function on the whole tuple alphabet. This proves
the assertion without pins.

## Preserving a designated block

Let $`E`$ consist of the functions of $`x_0`$ alone, as a subspace of $`A_1`$.
Suppose $`m(f)=f(a)`$ on $`E`$. In addition to [condition (4) of the class
bound](nilpotent.md#application-to-magnus-words) we arrange that the word projected to $`x_0`$ has the expansion of
the single formal generator $`g_a`$ through degree $`D`$ over $`\mathbb F_p`$.
Degree one holds by the assumption. Write $`F_i^*,G_i^*`$ for the ordinary
and changed tensors of $`g_a`$ on $`E`$.

At degree $`j\ge2`$ first perform the usual correction for (4). For the
resulting word write $`F_i,G_i`$ for its tensors. All degrees below $`j`$
still agree with the target on $`E`$. Put $`t=t_j`$ and $`V=P_t(E)`$.
Define a tensor on $`V`$ by

```math
\Delta(P_t f_1,\ldots,P_t f_j)=
 G_j^*(f_1,\ldots,f_j)-G_j(f_1,\ldots,f_j),\qquad f_i\in E.
```

This is well defined. The second term factors through $`P_t`$ by (4).
The first is a scalar multiple of $`\prod_i f_i(a)`$ because the
generator has only its degree-one tensor and each block of an ordered
partition denotes pointwise multiplication. Evaluation at $`a`$ factors
through $`P_t`$ on $`E`$ since $`m(I_t)=0`$.

The tensor $`\Delta`$ kills every ordinary shuffle of two nonempty lists.
Lift the arguments to $`E`$. The difference on the right is also
$`F_j^*-F_j`$ there, since the lower tensors agree on all functions of
that one block, including products. Its shuffle sums vanish by the Magnus
quasi-shuffle identity and agreement of all lower degrees.

Choose a linear retraction $`Q:\operatorname{im}P_t\to V`$ and precompose
$`\Delta`$ in every slot with $`Q P_t R_t`$. This gives an ordinary primitive
on the full function space. By the modular leading-term construction
in the class bound, prepend a word realizing this tensor in degree $`j`$
with zero positive lower terms modulo $`p`$. This does not disturb (4),
since the new correction kills $`I_t`$ in each slot, and it gives exactly
the desired changed tensor, hence also the ordinary target tensor, on
$`E`$. This proves the extra condition by induction.

The finite evaluation argument of the class bound now compares the
projected word at $`x_0`$ with $`g_a`$ as operations in $`G`$, as well as
comparing the words at every arrow. Its exponent sum is already one
modulo $`\exp G`$. Substitute an arbitrary common element of $`G`$ for all
letters at $`x_0`$. The anchor map at $`x_0`$ is exactly
$`b\mapsto b(b^{-1}a)=a`$. The fixed-point construction therefore
gives a solution through the prescribed whole block.

## Application to sections of symmetric groups

Suppose each variable group is a $`p`$-group and a quotient of a
subgroup of $`S_n`$ with $`n\ge p`$. A Sylow $`p`$-subgroup of that
subgroup still maps onto the quotient, by the index formula. Put
$`L_0=[\lfloor n/p\rfloor]_p`$. By the truncated permutation
[representation](unitriangular.md#a-truncated-permutation-representation) it is a quotient of a subgroup of
a unitriangular group truncated after superdiagonal $`L_0`$. The $`i`$-th
lower central group in the latter is zero below layer $`i`$, since
commutators add lower bounds for the first possible nonzero layer.
Taking a $`p`$-th power multiplies this lower bound by $`p`$, by the
binomial theorem for a single strictly upper triangular matrix.
Consequently $`C\le L_0`$ and
$`e_i\le 1+\lfloor\log_p(L_0/i)\rfloor`$ for the product of all
variable groups. Thus $`D\le L_0`$. The preceding assertion with
width $`r+L_0-1`$ gives the same [decision width](unitriangular.md#statement)
and adds exact realization of a point mass on a whole block.
