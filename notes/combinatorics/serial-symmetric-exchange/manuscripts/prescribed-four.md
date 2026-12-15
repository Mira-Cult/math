# A prescribed set of four can fail

[Kotlar and Ziv, Conjecture 3.2](../references.md#prescribed-and-composite-exchanges)
asks whether every prescribed subset of one basis can be exchanged
serially and symmetrically with a suitable subset of the other basis.
The answer is negative for four prescribed elements, even in binary
matroids. Together with the [triple theorem](prescribed-three.md) this
determines the first failing size. See also
[Oki and Schwarcz, Conjecture 1.3](../references.md#serial-prefixes). The examples leave the unrestricted
[Gabow question](../README.md#the-open-problem) open.

## A matrix criterion

Let $`U,V`$ be $`4\times n`$ matrices over a field with $`UV^{\mathsf T}=I_4`$.
As in the [same-field construction](finite-test.md#keeping-a-representation-over-the-same-field),
extend the rows of $`U`$ to an $`n\times n`$ matrix $`D`$ by appending a basis
of the kernel of $`V`$, written as rows. Then $`D`$ is invertible, with $`V`$
the first four rows of $`D^{-\mathsf T}`$.

Represent the matroid by $`[I_n\mid D]`$. Let $`A,B`$ be the two column
blocks and prescribe the first four members of $`A`$ as a set. For a
$`k`$-set $`I`$ of prescribed indices and a $`k`$-set $`J`$ of indices of $`B`$,
the simultaneous exchange is valid exactly when
```math
\det U[I,J]\ne0,\qquad \det V[I,J]\ne0 .
```
Indeed the first determinant tests the new first basis, and the second
tests the new second basis by expressing it in the original $`B`$
coordinates.

Partition the column indices into $`L,R,W`$. Suppose the columns in
$`L\cup W`$ have rank at most two in $`U`$ and those in $`R\cup W`$ have
rank at most two in $`V`$. Any valid four-element exchange requires
at least two members of $`R`$ and at least two of $`L`$, leaving no room
for $`W`$. If also the two columns at each index of $`L\cup R`$ have
disjoint supports, the very first exchange must use $`W`$. This rules
out a serial exchange of the prescribed four in every order.

## A binary example of rank eight

Read each four-digit string as a column over $`\mathbb F_2`$.

| | $`L`$ | $`R`$ | $`W`$ |
| --- | --- | --- | --- |
| $`U`$ | 0011, 1101, 1110 | 1000, 0100, 0010 | 1101, 0011 |
| $`V`$ | 1000, 0010, 0001 | 0111, 1011, 1100 | 1100, 0111 |

Direct multiplication gives $`UV^{\mathsf T}=I_4`$. The three $`U`$-columns
of $`L`$ sum to zero and include both $`U`$-columns of $`W`$. The three
$`V`$-columns of $`R`$ have the same properties in $`V`$. Disjointness of
supports on $`L\cup R`$ is immediate.

## A rank-seven example over the four-element field

Index the four rows by $`j\in\mathbb F_4`$ and let $`e_i`$ be the column
with a single one at $`i`$. Put $`p_i(j)=i^2(i+j)`$. For each nonzero $`i`$,
take one column pair $`(p_i,e_i)`$ in $`L`$ and one $`(e_i,p_i)`$ in $`R`$,
listing the $`U`$-column first. For $`W`$ take one pair of all-ones columns.

The column $`p_i`$ vanishes at $`i`$ and is a linear combination of the
all-ones column and the column $`(j)_j`$, giving all the support and rank
conditions. Since $`p_0=0`$, the contribution of $`L\cup R`$ to entry
$`(j,i)`$ of the product is
```math
p_i(j)+p_j(i)=(i+j)^3,
```
zero on the diagonal and one elsewhere. Adding the contribution of
$`W`$ gives $`UV^{\mathsf T}=I_4`$, as required.

## Precisely which prescribed sizes are guaranteed

For every $`k\ge4`$ the binary example gives failure at prescribed size
$`k`$ and rank $`k+4`$. Take its direct sum with $`k-4`$ copies of
$`U_{1,2}`$. Put one element of each new summand into each basis, and
include all new elements of the first basis in the prescription.
A symmetric exchange must preserve the number of elements from each
summand in each basis. Dropping the added steps would therefore give
the impossible prescribed exchange of four. The same construction over
$`\mathbb F_4`$ gives rank $`k+3`$.

In contrast the cases $`k=1,2,3`$ hold in every finite matroid by symmetric
exchange, [Kotlar and Ziv, Theorem 3.3](../references.md#prescribed-and-composite-exchanges)
and the [prescribed triple theorem](prescribed-three.md), respectively.
Thus the universal $`k`$-serial exchange property holds exactly for
$`1\le k\le3`$ among positive integers, even if the universal quantifier
is restricted to binary matroids.

The [supplementary enumeration](../code/README.md) uses one particular
completion $`D`$ for each example. In both completions it finds nine
possible simultaneous exchanges of the prescribed set, none reachable
by a serial prefix, and full chains when the prescription is dropped.
The prescribed obstruction proved above holds for every completion.
