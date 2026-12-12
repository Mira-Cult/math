# A universal obstruction to vertex-transitive approximation

Use [the local inequality](categorical.md#a-local-constant) for
distinguishability graphs, writing $`T(H)=H_{\mathbb F}(\overline H)`$
and $`\tau(H)`$ for the constant in (2).
There is a single graph $`H`$ on 64 vertices with, over every field,
```math
   T(H)>3=\tau(H)=\sup\{T(Z):Z\text{ vertex-transitive},\ Z\to H\}.
```
In particular the local inequality at the true value fails for
every distribution on $`H`$. The gap is bounded away from
zero uniformly over fields. The obstruction concerns the
method of proving the categorical product law. It gives no
counterexample to that law for $`T`$ itself.

## Construction

Use integer matrices of order six, with $`E_{ab}=e_a e_b^\top`$
and $`\Pi_a=E_{aa}`$. Two matrices are orthogonal if both
products vanish. Take all fifteen pair sums $`\Pi_a+\Pi_b`$
for $`a\ne b`$. Add the following matrices for each
$`i=2,3,4`$, putting $`j=5,\ k=6`$. Take the tags
$`(a,b,c)=(4,1,3),(4,1,2),(3,1,2)`$ respectively. In the
table an entry $`(x,h)`$ denotes **one** matrix $`x+\Pi_h`$.
For $`i=3,4`$ transpose all the resulting matrices.
```math
\begin{array}{c|ll}
          & j & k\\ \hline
 r&(\Pi_j-E_{ji},b)&(\Pi_k+E_{ki},c)\\
 s&(\Pi_i+E_{ji},a)&(\Pi_i-E_{ki},a)\\
 u&(\Pi_i-E_{ij},b)&(\Pi_i+E_{ik},a)\\
 w&(\Pi_j+E_{ij},k)&(\Pi_k-E_{ik},j)\\
 z&(\Pi_j+E_{jk},b)&(\Pi_k+E_{kj},c)\\
 t&(\Pi_j+E_{kj},b)&(\Pi_k+E_{jk},c)\\
 l&(\Pi_j+E_{ij}-E_{kj},a)&(\Pi_k-E_{ik}-E_{jk},c)\\
 q&(\Pi_j-E_{jk}-E_{ji},b)&(\Pi_k-E_{kj}+E_{ki},c)\\
 x&((e_i+e_j)(e_i^\top+e_k^\top),a)&
       ((e_i-e_k)(e_i^\top-e_j^\top),b)
\end{array}
```
Each matrix is a sum of two orthogonal rank-one idempotents.
Identify coincident matrices. Among the $`3\cdot18`$ table
entries, the $`z_j,t_j`$ together give just two matrices,
and the $`z_k,t_k`$ together give four, with no other repeats.
Join orthogonal matrices. Add a vertex $`v`$, adjacent to
every matrix $`X`$ satisfying
```math
         XA=0,\qquad BX=0,\qquad
 A=\langle e_1,e_2\rangle,\quad
 B=\langle e_1^\top,e_3^\top,e_4^\top\rangle .
```
These tests are over the integers.

Use the images and row spaces of the matrices over the given
field, and $`A,B`$ at $`v`$. All the matrices retain rank two
since each rank-one summand is an outer product with a diagonal
one. Then for every vertex, with $`a',b'`$ the two dimensions
and $`e`$ their pairing rank, $`a'+b'+e=6,\ e\ge1`$.
This gives $`\tau(H)\le3`$ by (2) of the local argument, since
$`a'+b'+e=L+3e`$. Every homomorphism from a vertex-transitive
graph $`Z`$ therefore gives $`T(Z)=\tau(Z)\le3`$. A triangle
of coordinate pairs attains three.

## Rigidity

Suppose the infimum of $`T(H)`$ over fields is three.
Take a sequence of fields and representations in dimensions
$`3d+o(d)`$ with common block size $`d`$ within each
representation. We may take $`d\to\infty`$ by repetition.
After normalizing the pairings, the column-row products are
idempotents of rank $`d`$ annihilating one another on edges.
Denote them by $`T_X`$ and $`V`$ at $`v`$.
All following equalities in these representations are modulo
rank $`o(d)`$, valid since such errors form a two-sided ideal
in the ring of matrix sequences. A triangle gives three
orthogonal idempotents summing to the identity in this quotient,
because their sum has rank $`3d`$ before quotienting.

Write $`T_{ab}`$ for the image of a coordinate pair sum.
Then
```math
             P_a=T_{ab}T_{ac}\quad (a,b,c\text{ distinct})
```
is independent of $`b,c`$. Indeed
$`T_{ab}=T_{ab}(T_{ac}+T_{bh})`$ for any fourth index $`h`$,
using the complementary two indices as the third pair of a
triangle. Choose $`h`$ outside both choices of $`c`$.
The reverse multiplication order gives independence of $`b`$.
It follows $`T_{ab}=P_a+P_b`$. The $`P_a`$ annihilate one
another, using disjoint pairs as the middle factors, and
sum to the identity. They are therefore idempotents, each of
rank $`d/2+o(d)`$. Indeed
```math
   \begin{bmatrix}P_a\\P_b\end{bmatrix}
      T_{ab}\begin{bmatrix}P_a&P_b\end{bmatrix}
           =\operatorname{diag}(P_a,P_b)
```
gives a rank sum at most $`d+o(d)`$, and $`T_{ab}=P_a+P_b`$
gives the reverse inequality.

Fix any $`i=2,3,4`$ and its table. A matrix involving at most
four coordinates has image supported on the corresponding
$`P`$'s on both sides. Indeed every pair of unused coordinates
gives an adjacent vertex, and its two idempotents are orthogonal.
For a row entry such as $`r_j=(x,h)`$, write
$`R_j=T_{x+\Pi_h}-P_h`$, transposing the input matrix where
prescribed. Use the other capital letters similarly, in particular
$`T_j,T_k`$ for the table row $`t`$. The one-subscript
notation here refers to that row and differs from the
two-subscript $`T_{ab}`$ on coordinate pairs.

For $`f=j,k`$ we have
```math
          R_f+S_f=U_f+W_f=P_i+P_f .
```
Indeed the two matrices in either sum form a triangle with
the coordinate pair on the leftover indices. Each of these
four capital letters is supported on $`P_i+P_f`$. To see
this, before subtracting its tag each image is supported on
$`i,f`$ and its tag. Its partner has a different tag, so
multiplying the sum by the first tag on either side recovers
that tag entirely in the first image. This argument applies
also when the tag is $`j`$ or $`k`$ in the row $`w`$.

Set $`P=P_i+P_j+P_k`$. The following sums are each $`P`$,
by the triangles in the indicated entries (the three tags
are $`a,b,c`$ in some order):
```math
 \begin{array}{lll}
 U_k+Z_j+L_k,& X_j+R_j+L_k,& Q_j+T_k+S_j,\\
 U_j+Z_k+L_j,& X_k+R_k+L_j,& Q_k+T_j+S_k .
 \end{array}                                                     \tag{1}
```
The $`Z`$'s and $`T`$'s here are supported on $`P_j+P_k`$:
the other two entries in the same triangle avoid their tag,
so the whole tag again lies in their own image. Likewise
$`L_f,Q_f,X_f`$ are supported on $`P`$. Equivalently obtain
this by subtraction in (1), starting with the first column.
The orthogonal pairs $`(r_j,r_k),(q_j,s_k),(q_k,s_j),(x_j,x_k)`$
have distinct tags disjoint from the three active coordinates.
Removing the tags therefore gives
```math
             R_jR_k=Q_jS_k=S_jQ_k=X_jX_k=0 .                   \tag{2}
```
All the stated triangle and edge checks follow by multiplying
the displayed integer matrices and are unchanged by transposition.

Put $`D=P_i S_j S_k P_i`$. Since $`P_i T_j=P_i T_k=0`$
and $`T_jP_i=T_kP_i=0`$, the last column of (1) and (2) give
```math
             D=P_i S_k P_i=P_i S_j P_i .
```
On the other hand $`R_jR_k=0`$ gives
```math
             D=P_i-P_iR_jP_i-P_iR_kP_i.
```
Comparing shows $`P_i R_j P_i=P_i R_k P_i=0`$ and $`D=P_i`$.

The vertex $`v`$ is adjacent to the coordinate pair $`jk`$
and to $`w_j,w_k`$, by the chosen transpositions. Thus $`V`$
annihilates $`P_j,P_k,W_j,W_k`$ on both sides. Subtracting
the first two columns of (1) gives
```math
        V X_j=V(U_k+Z_j-R_j)=V S_j,\qquad
        X_k V=(U_j+Z_k-R_k)V=S_k V .
```
Consequently
```math
  0=V X_j X_k V=V S_j S_k V
       =V P_i S_j S_k P_i V=V P_i V.
```
This holds for $`i=2,3,4`$. As $`V`$ also kills $`P_5,P_6`$,
we get $`V=VP_1V`$, contradicting the rank $`d`$ of the left
side and the bound $`d/2+o(d)`$ for the right. This proves
strictness in every characteristic.

## How large can the gap be?

The gap $`T-\tau`$ is unbounded. The local constant has the
minimum law on categorical products, yet it fails both
additivity on complete joins and multiplicativity on
disjunctive products. In fact one can recover $`T`$ from
$`\tau`$ by either of these operations in the limit.

For any graph $`G`$ write $`G[K_m]`$ for the lexicographic
product with a clique and $`G\vee K_m`$ for the disjunctive
product with that clique. The latter is the complete join of
$`m`$ copies of $`G`$. Then
```math
 \begin{aligned}
 T(G[K_m])=T(G\vee K_m)&=mT(G),\\
             \tau(G[K_m])&=m\tau(G),\\
 1+(m-1)T(G)\ \le\ \tau(G\vee K_m)&\le mT(G).
 \end{aligned}
\tag{3}
```
The first equality follows by direct sums in the complete
join, which gives an upper bound for both. Conversely in
a representation for $`G[K_m]`$ the $`m`$ pairs over each
vertex form a single perfect pairing with $`m`$ times the
original dimension, giving the lower bound.

For the second line, the lower bound follows by the
[lexicographic argument](categorical.md#joins-and-substitution)
using (L) for the outer graph at $`\tau(G)`$ and for the inner
graph at $`m`$. For the upper bound take any family in (2) and
repeat it in direct sum $`m`$ times. Over each vertex split
the perfectly paired part into $`m`$ orthogonal pairs of
dimension $`e_i`$, one per copy. Include the entire column
and row kernels at all copies. This preserves every required
zero, and at each copy the sum of kernel dimensions is
$`m L_i`$ in ambient dimension $`mN`$.

To prove the last line, in a family for the complete join
choose a vertex $`i`$ of minimum pairing rank $`e>0`$. In
each of the other $`m-1`$ parts, the spans of the local
columns and rows have pairing rank at least $`e T(G)`$.
Indeed after quotienting by their radicals, retain at each
vertex a perfectly paired part of size $`e`$. These
$`m-1`$ span pairings are mutually orthogonal and orthogonal
to the pair at $`i`$. Their perfectly paired parts therefore
fit in the pairing between $`B_i^\perp,A_i^\perp`$, which has
rank $`N-L_i-e`$. This proves the lower bound.

Taking $`G=H`$ in (3) gives an unbounded gap on $`H[K_m]`$,
uniformly over the field. On the other hand
$`\tau(H\vee K_m)/m\to T(H)>\tau(H)`$. This proves the
failures of additivity and multiplicativity since
$`\tau(K_m)=m`$.

One can also use disjunctive powers alone. For every graph,
```math
         \lim_{n\to\infty}\tau(G^{\vee n})^{1/n}=T(G).
```
Partition by the multiplicities of each letter, giving at most
$`(n+1)^{|V(G)|}`$ induced vertex-transitive graphs. Each has
$`T=\tau\le\tau(G^{\vee n})`$. The complete join of the
parts contains the power, so
```math
 \tau(G^{\vee n})\le T(G)^n
   =T(G^{\vee n})\le(n+1)^{|V(G)|}\tau(G^{\vee n}),
```
using [strong-product multiplicativity on the complements](mycielski-layers.md#fractional-haemers-reaches-the-bound).
