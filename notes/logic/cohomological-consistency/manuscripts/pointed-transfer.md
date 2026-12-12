# From a prescribed mass on inconsistent equations to true-projection moments

Let $`F=\mathbb F_{p^s}`$, $`r\ge3`$, $`k,e\ge1`$, and let $`M`$ be an
abelian group. Consider finite systems of scalar affine equations
over $`F`$ with scopes of size at most $`r`$.

**Transfer theorem.** Suppose an inconsistent system has compatible
$`M`$-valued tables through width $`k`$, of mass $`u\notin p^e M`$, supported
on the locally legal assignments. Only the equations whose entire
scope is observed have to hold. Then there is a satisfiable system of
the same arity bound and compatible $`M`$-tables of the same width
and mass on its **true** solution projections with no global measure
realizing their unary marginals.

The output tables are pushforwards of the input tables, so integral
lifts are preserved. No pinning hypothesis is needed. In particular,
starting with integer tables of mass $`p^{e-1}`$ gives an obstruction
to realization modulo $`p^e`$. One can change the common mass arbitrarily
by adding a true point table.

## A code

Use the linear code $`C`$ consisting of evaluation vectors of polynomials
of degree at most $`k`$ in $`m`$ variables over $`F`$, on the set $`I=F^m`$.
For sufficiently large $`m`$ it satisfies

1. every projection to at most $`k`$ sites is full,
2. $`\sum_{t\in I}z_t=0`$ for all $`z\in C`$,
3. $`\#\{t\in I:z_t=1\}`$ is divisible by $`p^e`$ for all $`z\in C`$.

For (1) separate any point of a chosen set from the others by a
product of affine linear forms. For (2) take $`m>k`$ so that each
monomial omits a variable. For (3) write inputs and outputs in a
fixed $`\mathbb F_p`$-basis of $`F`$. The $`s`$ coordinates of the output
minus $`1`$ are polynomials of degree at most $`k`$ in $`sm`$ scalar
inputs, since multiplication in $`F`$ is bilinear. Lift them to integer
polynomials $`f_1,\dots,f_s`$ on the standard digit representatives.
The polynomial

```math
\prod_{i=1}^s(1-f_i^{p^{e-1}(p-1)})
```

gives the indicator of output $`1`$ modulo $`p^e`$. This follows by
Fermat's theorem and raising to the $`p`$th power repeatedly, since
$`p^{e-1}(p-1)\ge e`$. Choose $`sm\ge skp^{e-1}(p-1)+e`$. Every monomial
then omits at least $`e`$ scalar inputs, so its integer sum is divisible
by $`p^e`$.

Fix a site $`a`$ and let $`z^*`$ be its unit vector. Take a basis of
$`C^\perp`$ consisting of the all-ones word and words with coefficient
zero at $`a`$, possible by (2).

## Enforcing a balance

We use the following elementary construction on a finite set of groups
$`g`$, each with a linear form $`v_g`$ and a constant $`c_g`$. Introduce
$`k+1`$ new variables $`t_{gh,l}`$ for each unordered pair of distinct
groups. In the equations

```math
v_g+\sum_{h\ne g}\sum_{l=1}^{k+1}\epsilon_{gh}t_{gh,l}
                              =c_g                             \tag{1}
```

use opposite signs at the two ends, with $`t_{gh,l}=t_{hg,l}`$.
Implement each equation by private running sums of its individual
terms, starting at zero and ending at $`c_g`$. All these steps have
arity at most three.

Summing (1) gives $`\sum_g(v_g-c_g)=0`$. Conversely suppose this sum
is zero, and that $`v_g=c_g`$ on a collection of frozen groups. We
may realize (1) keeping all pair variables incident to frozen groups
zero, and keeping any at most $`k`$ specified pair variables zero.
Indeed in the remaining groups route each imbalance to one fixed
remaining group, using a single unspecified variable per pair.
With at most one remaining group the equations already hold.
The running sums at frozen groups are thus unchanged if their
individual terms were fixed.

## The satisfiable system

By linear elimination take a combination of the inconsistent
equations giving $`0=1`$. Discard rows with zero multiplier and
multiply every other row by its multiplier. The result has rows

```math
\sum_j A_{ij}x_j=b_i,\qquad
       \sum_i A_{ij}=0\ \text{for all }j,\qquad
       \sum_i b_i=1.
```

The given tables are still locally legal. Introduce a separate
variable $`y_{ij}`$ for each distinct variable in each retained row’s
original scope, even for a zero combined coefficient. Impose
the rows $`\sum_j y_{ij}=b_i`$ on these variables, omitting absent
occurrences. No false nullary was present because $`u\ne0`$.

Introduce public variables $`z_t`$ for $`t\in I`$. Use (1) with the
following groups.

* Each original variable $`x_j`$ gives a group with
  $`v_j=\sum_i y_{ij}`$ and $`c_j=0`$.
* Each public site $`t`$ gives a group with $`v_t=z_t`$ and
  $`c_t=z^*_t`$.

The sum condition is exactly $`\sum_t z_t=0`$, since the occurrence
rows have total $`1`$. For every remaining basis word $`w`$ use an
independent copy of (1), with only public groups, taking
$`v_t=w_t z_t`$ and $`c_t=w_t z^*_t=0`$. Use fresh pair variables and
running sums for each copy. Every solution has $`z\in C`$. Conversely
any $`z\in C`$ extends by filling the occurrence rows separately and
solving the balances. In particular this system is satisfiable.

## Reading the tables

Set $`y_{ij}=A_{ij}x_j`$, $`z=z^*`$, and every pair variable zero.
Calculate the running sums by these same readings. Every group
equation holds under these substitutions by the column sums.
Each new variable reads at most one old variable, so pushing the
given tables along the readings defines compatible tables of the
same width and mass. For any occurrence or running sum in an
original group use that group's input variable in this pushforward,
even if the reading is constant. Extra input variables read in this
way cost at most one per output, and compatibility makes their
inclusion immaterial.

To check true support, take any at most $`k`$ observed new variables.
Freeze an original group if any of its occurrences or running sums
is observed. Freeze a public site if its variable or any of its
running sums in any copy is observed, freezing it in every copy.
In total at most $`k`$ groups or sites are frozen. Use a locally legal
assignment on the frozen original variables from the input table.
Keep all its occurrence readings there. Any occurrence row fully
frozen holds by local legality. Complete every other occurrence
row freely, since its unfrozen entries are independent. Choose
$`z\in C`$ matching $`z^*`$ on the frozen sites by (1) of the code
properties.

Every frozen group now has its prescribed terms and its correct
total. Apply the balance construction in every copy with the
observed pair variables kept zero. Its hypotheses hold by the
occurrence rows and $`z\in C`$. All observed running sums therefore
match their readings. This gives a true completion for every
contributing input tuple and proves the support assertion.

Finally the sum of the unary weights at label $`1`$ over public sites
is $`u`$. A global measure would give a sum in $`p^e M`$ by (3) of
the code properties, a contradiction.

## Consequences

For realization through arity $`d\ge1`$ the obstruction works through
width $`k+d-1`$. Add $`d-1`$ free variables. On contexts containing
them all, tensor the preceding tables with $`\delta_1-\delta_0`$ per
free variable, and elsewhere use zero when a free variable is
missing. A global realization filtered to all free variables equal
to $`1`$ would realize the previous unary data. Adding a true point
table to the output allows any prescribed common mass.

Apply the transfer to the integer mass-$`p^h`$ lower bound for
inconsistent scalar addition systems, with $`h=e-1`$. Write $`t`$ for
the additive term in [the exact prescribed-mass width](pointed-scalar.md),
equation (1), at this height. The resulting lower bound for moment
width over $`\mathbb Z/p^e\mathbb Z`$ is

```math
r+d-1+t .                            \tag{2}
```

Here we use that construction at the empty pin. Its field $`\mathbb F_p`$ embeds in $`F`$, and an
inconsistent linear system over $`\mathbb F_p`$ stays inconsistent after
scalar extension. For $`h=0`$ one inconsistent equation with singly
pinned input variables suffices through width $`r-1`$. All lower
examples permit integral input of mass one after adding an
appropriate true point table.

More generally let $`M`$ have exact exponent $`p^e`$. Choose an
element of order $`p^e`$ and send $`1`$ to that element in the integer
input before transfer. Its image multiplied by $`p^h`$ is nonzero,
so the same lower bound holds. For $`p=2`$, (2) is $`r+d+e-2`$,
matching the [Boolean upper bound](boolean-moments.md) for every
$`r\ge3`$ when $`F=\mathbb F_2`$.
