# Explicit periods and constituent access

The [companion paper](../paper/paper.tex) proves eventual quasipolynomiality for each fixed term and gives period-growth lower bounds. This page records constructive upper bounds and algorithms for accessing the resulting pieces.

## A determinant bound on the periods

Let $`\Lambda(n)=\operatorname{lcm}(1,\ldots,n)`$. Let $`B_d`$ be the largest absolute determinant of a binary square matrix of size at most $`d`$, with $`B_0=1`$. Define

```math
P_2=1,\qquad P_k=P_{k-1}\Lambda(k!)\Lambda(B_{k-1})\quad(k\ge3).
```

For every fixed $`k\ge2`$, the terms through $`\gamma_k`$ and their successive Euclidean digits are eventually polynomial and affine, respectively, on each class modulo $`P_k`$. Thus the least eventual period of $`\gamma_k`$ divides $`P_k`$. One may replace $`B_d`$ by the explicit bordered-Hadamard bound

```math
\max_{0\le j\le d}\left\lfloor\frac{(j+1)^{(j+1)/2}}{2^j}\right\rfloor.
```

The proof supplies an alternative effective induction. Suppose the preceding terms and digits are already polynomial and affine on a progression of modulus $`P`$. The integer relations among the preceding places have a triangular basis $`K`$. Dividing its first $`k-2`$ rows by $`h`$ gives an invertible limiting matrix. The lower growth bound $`\gamma_k\ge h^{k-1}/k!`$ and safe upper bound $`\gamma_k\le h\gamma_{k-1}+1`$ show that the greedy trial lies in a fixed interval

```math
\gamma_{k-1}<x\le h\gamma_{k-1}+1,\qquad (M+1)x>h\gamma_{k-1},
```

with $`M=k!`$. Every relevant collision then has multiplier at most $`M`$ and a carry vector $`n`$ in a finite box. These bounds depend effectively on the inductive affine data.

For each collision at the greedy trial, choose a signed subset row certifying failure of one of its two budgets. Call a row small-slack when its slack is at most $`C=M(k-1)B_{k-2}`$. If the small-slack rows have rank less than $`k-1`$, their integer nullspace contains a nonzero vector with sup norm at most $`B_{k-2}`$, by taking alternating minors of a maximal independent submatrix. Orient this vector so its highest nonzero coordinate is negative. The small-slack rows are unchanged. Every other row has slack greater than $`C`$, while its change is at most $`M(k-1)B_{k-2}=C`$, so all collision exclusions remain valid. The perturbed digit vector remains in the trial interval and has smaller value for all sufficiently large orders. This contradicts greediness. Thus there are $`k-1`$ independent nearly tight rows.

Their right sides are affine on the current progression with denominators dividing $`\Lambda(M)`$. Solving the square system introduces only the determinant denominator $`|\det A|\le B_{k-1}`$. Refining by $`\Lambda(M)\Lambda(B_{k-1})`$ makes each candidate digit affine and integral on each class. Canonicality, collision avoidance, and comparisons among candidates are signs of finitely many rational polynomials. Their signs stabilize effectively. The least surviving trial then gives one affine digit path on each refined progression. This proves the recurrence for $`P_k`$ and an effective threshold. No efficiency bound is asserted for this determinant construction.

There is also a more explicit but larger common period from the prefix algorithm. For $`k\ge3`$, put $`B=B_k`$, $`M=2B`$, $`V=16k^2M`$, $`L=V^{4k}`$, $`\Delta=\lceil k^{k/2}\rceil`$, and

```math
H_k=2L^{3k+1},\qquad
P_k^{\mathrm{alg}}=\bigl(\Lambda(V)^2\Lambda(\Delta)\bigr)^k.
```

Then every constituent and its digit path is valid for all $`h\ge H_k`$ on its residue class. These bounds satisfy $`\log H_k=O(k^2\log^2k)`$ and $`\log\log P_k^{\mathrm{alg}}\le(1/2+o(1))k\log k`$. The determinant recursion above is a separate explicit period bound; neither is claimed to be least.

The leading-coefficient volume estimate also improves the multiplier cutoff in the determinant induction. At step $`k\ge3`$, one may use

```math
M_k=\left\lfloor\frac{2^{k-3}(k-1)^2}{2k-3}\right\rfloor
```

in place of $`k!`$ in the local period refinement, without changing the determinant factor $`\Lambda(B_{k-1})`$.

## Querying one constituent

Given $`k\ge3`$ and a representative $`r`$, the eventual polynomials and affine digits through $`\gamma_k`$ on $`h\equiv r\pmod {P_k^{\mathrm{alg}}}`$ can be recovered in time

```math
2^{\,k^2+O(k\log^2(k+1))}(1+\log(r+1))^{O(1)}
```

and polynomial space in $`k+\log(r+1)`$. With the improved cross-polytope code estimate in [span and packing bounds](span-and-packing.md), this becomes

```math
1.449^{k^2}2^{O(k\log^2(k+1))}(1+s)^{O(1)},
```

where $`s`$ is the bit length of $`r`$. The circuit size for a binary integer circuit using $`+,-,\times`$ can replace $`s`$.

The direct onset proof would evaluate the prefix algorithm at $`r+H_kP_k^{\mathrm{alg}}`$, which can have a very large representation. The access algorithm keeps only the congruences needed for the previous digits and current cell boundaries. A polynomial-bit auxiliary order has the form

```math
h_*=H_kJT+(r\bmod JT),
```

where $`J=4kdM`$ is the current cell denominator and $`T`$ is the current path denominator. It need not itself be a greedy order. The minor bound on the triangular carry matrix shows that every relevant carry has bounded coordinates. Evaluating at $`h_*`$ therefore produces exactly the carry list for the requested stabilized class. Candidate systems and slack tuples are enumerated as in the prefix algorithm, and their integrality is tested modulo the constructed period. Affine sign stability proves that the selected path is the same path for all sufficiently large orders in the class. Scanning the finite range below $`H_k`$ then gives the least possible starting order for the selected term, in time $`\exp(O(k^2\log^2k))`$ and polynomial space.

## An ordered list for all residue classes

For the entire prefix, a first-match list has one entry for each selected congruence and affine digit tuple. It represents all orders $`h\ge H`$ with

```math
H,\quad\text{total description length},\quad\text{construction time}
\le \exp(O(k^2\log k)),\qquad\text{working space}=k^{O(1)}.
```

Each entry consists of $`h\equiv r\pmod t`$, the polynomials for $`\gamma_1,\ldots,\gamma_k`$, and the affine Euclidean digits. Entries may overlap. They are ordered so the first matching entry gives the greedy prefix. The output is streamed, so the working space does not scale with the total output length. This avoids a table indexed by the full common period.

The construction records at each stage a nonsingular system of tight collision rows, its slacks, cell indices, and multiplier factors. Instead of bounding each factor separately, multiply them along the whole path. If $`U_d`$ is the product of row factors at stage $`d`$, then

```math
\prod_{d=2}^{k-1}U_d\le W^k,
\qquad W=(16k)^{4k}(M+2)^4,
```

and the product of the integer slacks at one stage is bounded by $`d^d d!U_d`$. This keeps the total set of possible paths and affine coefficients within $`\exp(O(k^2\log k))`$. Signs of all relevant affine comparisons stabilize by $`H=2D^4`$ with $`D=W^{8k}`$. Every true greedy path is among the enumerated systems, while the exact collision tests discard inadmissible paths. Sorting the remaining paths by their eventual digit order produces the required list. The same scan below $`H`$ finds the earliest onset of any term.

There is a minimum list containing exactly one row for every genuine digit tuple. If $`N_k`$ denotes the number of distinct affine digit tuples for the prefix, then at least $`N_k`$ explicit labels are needed: a finite label agreeing infinitely often with a given affine tuple must agree identically. Conversely, take one copy of each genuine tuple and test its integrality class. If $`b_E`$ is the least common denominator of the slopes in tuple $`E`$, its integral orders form one congruence class modulo $`b_E`$. On this class the tuple gives an admissible prefix, and ordering the labels by their digit vectors produces a minimum list. Its period is exactly $`\operatorname{lcm}_E b_E`$. This minimum-list construction enumerates the common period and may take doubly exponential time. The efficient first-match list is not claimed to be minimum.

## Lower bounds on the number of labels

Let $`V_j=\binom{2j}{j}/j!`$. The leading-coefficient bounds imply

```math
N_k\ge(2/V_{k-1})^{1/(k-1)}\sim k/(4e),\qquad
\prod_{i=2}^kN_i\ge 2/V_{k-1}.
```

Each genuine label has denominator $`b_E>k/4`$. To see the underlying geometry, multiply the leading digit lattice by $`b_E`$. Every nonzero vector has signed cost at least $`b_E`$, since otherwise it yields a shorter equal-sum relation on a progression carrying the label. At a minimizing top slope, call a translate a contact when one of its positive or negative costs is tight. If a small perturbation lowering the top slope were blocked by no contact, all constraints would remain feasible. Therefore contacts must block every balanced sign direction in the lower digit coordinates. The support size bound from the two budgets gives $`2b_E>k/2`$.

The bound strengthens asymptotically. Contacts with many nonzero coordinates give ternary sign words with bounded same-sign overlap. A positive semidefinite matrix argument for this code yields

```math
\liminf_{k\to\infty}\min_E b_E/k>0.288.
```

Divisibility of the successive denominators then forces a positive proportion of indices in every sufficiently large dyadic block $`[n,2n)`$ to have $`N_i>\lambda i`$ for every $`\lambda<0.288/\log 2`$. Along every sufficiently long genuine label, if $`a_i`$ are the ratios of successive leading coefficients and $`b_i`$ the digit denominators, then the integers $`b_i a_{i-1}`$ have geometric mean greater than $`1.14-o(1)`$. In particular they exceed one at $`\Omega(k/\log k)`$ stages.

These bounds concern explicit affine digit labels. They do not bound the length of arbitrary circuits or term-only representations.

## Consecutive signs

The vector of signs of $`\gamma_i(h+1)-\gamma_i(h)`$ for all $`i\le k`$ has a first-match congruence description of size and construction time $`\exp(O(k^2\log k))`$, valid from order $`\exp(O(k^3\log k))`$. Pair a label class for $`h`$ with a label class for $`h+1`$, intersect the congruences using the Chinese remainder theorem, then take the eventual sign of the difference of the two term polynomials. Bounding the roots of each nonzero difference gives the common threshold. The least onset for these sign vectors can be found by scanning the finite prefix in polynomial working space.

## Reproduction

The algorithmic theorems do not have a computational premise. The included exact arithmetic programs are used for the finite formula tables described in [terms and decreases](terms-and-decreases.md). See [replay instructions](../replay/README.md).
