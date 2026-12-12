# Full exchange when one singular value may differ

Let an invertible real matrix $`H`$ represent two labelled bases as
$`[I\mid H]`$. Suppose all but at most one singular value of $`H`$ are
equal. Then **any order of the rows** can be used for a [full serial
symmetric exchange](../README.md#the-open-problem), with the order of the columns chosen accordingly.
The same holds with the two roles reversed. The order can be found in
polynomially many arithmetic operations and comparisons. The result also
applies when the condition holds after supplied nonsingular diagonal scaling of the
rows and columns, since these scalings preserve all minor supports.

Put $`K=H^{-T}`$. A state with moved rows $`X`$ and columns $`Y`$ of the
same size is feasible exactly when $`H[X,Y]`$ and $`K[X,Y]`$ are both
nonsingular. Indeed the first test asks for the basis formed by
replacing $`X`$ with $`Y`$, and the second tests the opposite basis by
the complementary-minor identity. The tests are unchanged by
interchanging $`H,K`$ or by multiplying $`H`$ by a nonzero scalar.
Transposition interchanges the roles of rows and columns, so it
suffices to prescribe the column order. The statement for size one is
immediate.

Scale the common singular value to one. If the exceptional singular
value is below one, interchange $`H,K`$. We have
```math
 HH^T=I+uu^T,\qquad H=K+uv^T,\qquad v=H^{-1}u.
```
Here $`u=0`$ is allowed. By row sign changes assume $`u\ge0`$ entrywise.

At a feasible state use the remaining row and column sets $`R,C`$.
Let $`F,G`$ be the Schur complements after eliminating $`X,Y`$ in
$`H,K`$, respectively. These are invertible, and moving $`i\in R`$,
$`j\in C`$ is feasible precisely when $`F_{ij},G_{ij}`$ are both nonzero,
by block elimination. The inverse block formula gives
```math
 G^{-1}-F^{-1}
 =H^T[C,R]-K^T[C,R]=v_C u_R^T .
```
Maintain the invariant $`x=Fv_C\ge0`$, initially true since $`Hv=u`$.
Then $`1+u_R^Tx>0`$ and
```math
 G=F-\frac{x u_R^TF}{1+u_R^Tx}.
```

Take the next prescribed column $`j`$. If some $`i`$ with $`x_i=0`$ has
$`F_{ij}\ne0`$, choose it. Then $`G_{ij}=F_{ij}`$. Otherwise, on
the rows with $`x_i>0`$ form the ratios $`c_i=F_{ij}/x_i`$. At least
one is nonzero since $`F`$ is invertible. Choose a positive maximum
if one exists, and a negative minimum otherwise. For that row,
```math
 G_{ij}/x_i=c_i-
 \frac{\sum_{r:x_r>0}u_r x_r c_r}{1+\sum_{r:x_r>0}u_r x_r}.
```
The subtracted average gives positive weight to zero, so it is
strictly below the positive maximum or strictly above the negative
minimum. Thus the chosen pivot is feasible.

In both cases, for every remaining row $`r\ne i`$ the new invariant
vector has entry
```math
 x'_r=x_r-F_{rj}\frac{x_i}{F_{ij}}.
```
This follows by multiplying the next Schur complement by
$`v_{C-j}`$. It is unchanged when $`x_i=0`$. Otherwise it is zero
on the old zero rows and equals $`x_r(1-c_r/c_i)\ge0`$ on the
other rows. This proves the invariant and completes the exchange.

The argument also gives every moved state positive complementary
weight $`\det H[X,Y]\det K[X,Y]`$. Indeed the chosen pivots have
the same sign in the two tests, and ordering the moved rows and
columns by the path gives their determinants as products of the
pivots.

To implement the rule without taking square roots, size two can
be handled by taking a row with $`H_{ij}K_{ij}>0`$ for the first
column $`j`$, since these products sum to one. For size
$`n\ge3`$ put $`S=HH^T`$ before scaling and $`T=S-(\operatorname{tr} S/n)I`$.
If $`T=0`$ the invariant is zero and no scaling is needed. Otherwise
the repeated eigenvalue of $`S`$ is
```math
 c=\frac{\operatorname{tr} S}{n}
   -\frac{\operatorname{tr}(T^3)}{(n-2)\operatorname{tr}(T^2)},
```
as is seen by using the eigenvalues of $`T`$, one of which is
$`-(n-1)`$ times the other repeated one. If necessary use $`H^{-T}`$
instead and recompute $`c`$. A nonzero column of $`S-cI`$ is proportional
to $`u`$. Choose its sign and use the row sign changes as above.
All pivot choices are unchanged by positive common rescalings of
$`H`$ and of the resulting invariant vector, so using this column in
place of $`u`$ and omitting the normalization gives the same rule.

## Two exceptional singular values

With two exceptional singular values the prescription can fail.
Take
```math
 H=\begin{pmatrix}1&1&1\\1&0&1\\0&1&1\end{pmatrix},
 \qquad H^{-T}=\begin{pmatrix}1&1&-1\\0&-1&1\\-1&0&1\end{pmatrix}.
```
Columns one and two each have only row one available initially.
They cannot occur first and last in one order, since the last exchange
must also work at the initial state by complementation. The eigenvalues
of $`HH^T`$ are $`1,3+2\sqrt2,3-2\sqrt2`$. Adjoining any identity block
gives the same obstruction with just two singular values different
from one. These examples concern prescribing one order. Each
admits some full exchange by the [small-rank result](rank-five.md)
and direct sums.
