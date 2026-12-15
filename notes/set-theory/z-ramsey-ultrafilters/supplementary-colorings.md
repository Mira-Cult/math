# Prescribed colorings and thinness

This note gives two consequences of the distance-coloring method. The first is adaptive and concerns one function at a time. The second constructs an ultrafilter for a family of fewer than the pseudointersection number of preassigned colorings.

Write $`\mathbb N_+=\{1,2,\ldots\}`$. A coloring $`c:[\mathbb Z]^2\to r`$ is translation-invariant if its value is unchanged by translating both endpoints by the same integer. Such a coloring is determined by its values on the positive distances.

## Two adaptive colorings

**Theorem.** Let $`U`$ be a nonprincipal ℤ-Ramsey ultrafilter on $`\mathbb Z`$. For every function $`f:\mathbb Z\to\omega`$, one can successively choose two translation-invariant binary colorings so that the first produces a homogeneous member $`A\in U`$ and the second produces a member on which $`f`$ is constant or injective.

The second coloring depends on $`A`$ and on $`f`$. Thus the theorem concerns adaptive tests.

**Proof.** Reflect the ultrafilter if necessary and assume $`\mathbb N_+\in U`$. Use the ternary valuation coloring from the [main proof](paper/paper.tex). Its homogeneous member $`A`$ has the property that, for every $`k\geq1`$, all sufficiently large elements lie in one residue class modulo $`3^k`$.

For each $`k`$, denote that eventual residue class by $`R_k`$. At most one element of $`A`$ belongs to every $`R_k`$. Two distinct such elements would have a nonzero difference divisible by every power of three. Remove this possible point from $`A`$ and keep the name $`A`$. For each $`x\in A`$, some $`k`$ has $`x\notin R_k`$. Only finitely many elements of $`A`$ share $`x`$'s residue modulo $`3^k`$, because all sufficiently large elements lie in $`R_k`$. Increasing the modulus separates $`x`$ from those finitely many elements. Hence some power $`3^m`$ isolates $`x`$ in $`A`$.

Fix $`x\in A`$. For all sufficiently large $`y\in A`$, the distance $`y-x`$ occurs exactly once as a positive difference in $`A`$. Indeed, suppose $`y-x=w-z`$ with $`z<w`$ and $`z,w\in A`$. Then $`w\geq y-x`$, so for large enough $`y`$ both $`y`$ and $`w`$ lie in the eventual residue class modulo the isolating power $`3^m`$. The equality of differences gives $`z\equiv x\pmod{3^m}`$. Isolation forces $`z=x`$, then $`w=y`$.

Color a positive distance by $`1`$ precisely when it occurs exactly once in $`A`$ and the endpoints of that occurrence have unequal $`f`$-values. Give every other distance color $`0`$. Apply the ℤ-Ramsey property and intersect the resulting homogeneous member with $`A`$, obtaining $`B\in U`$. If the homogeneous color is $`1`$, every pair in $`B`$ has unequal $`f`$-values, so $`f`$ is injective on $`B`$. If the color is $`0`$, fix $`x\in B`$. The uniqueness just proved shows that all sufficiently large $`y\in B`$ have $`f(y)=f(x)`$. Removing finitely many elements leaves a member of $`U`$, on which $`f`$ is constant. $`\square`$

## Fewer than the pseudointersection number of prescribed colorings

A set $`T\subseteq\mathbb Z`$ is **$`k`$-thin** if each positive distance is realized by at most $`k`$ increasing pairs from $`T`$. Let $`\mathcal I_k`$ be the ideal of sets covered by finitely many $`k`$-thin sets.

The pseudointersection number $`\mathfrak p`$ is the least size of a family of infinite subsets of a countable set such that every finite intersection is infinite but no infinite set is almost contained in every member. An infinite set almost contained in each member is a pseudointersection. The convention for $`\mathfrak p`$ follows [Rodrigues and Tomita, Definition 1.3](README.md#pseudointersection).

**Theorem.** Let $`\mathcal C`$ be any family of fewer than $`\mathfrak p`$ translation-invariant finite colorings of $`[\mathbb Z]^2`$. In ZFC there is a nonprincipal ultrafilter $`V`$ on $`\mathbb Z`$ such that:

1. for every $`c\in\mathcal C`$, some member of $`V`$ is homogeneous for $`c`$;
2. $`V\cap\mathcal I_k=\varnothing`$ for every $`k\geq1`$;
3. $`V`$ is neither a P-point nor a Q-point.

For a single coloring this gives a homogeneous set outside every $`\mathcal I_k`$. The ultrafilter $`V`$ depends on the family $`\mathcal C`$.

### Cubes in central sets of distances

Use the standard additive semigroup of positive integers and its Stone–Čech compactification. Choose a minimal idempotent $`u`$. A set in $`u`$ is central. The existence of minimal idempotents is part of the compact-semigroup theory in Hindman and Strauss, [Chapter 2, Theorems 2.8–2.9](README.md#hsbook).

We use the finite matrix result of Hindman, Leader, and Strauss, [Lemma 2.8](README.md#hls02). If $`R`$ is a finite rational matrix with no zero rows and with first nonzero entry $`1`$ in each row, then for every central set $`D`$ there is a vector $`w`$ of positive integers such that every entry of $`Rw`$ lies in $`D`$. The rows of $`R`$ may have negative later entries.

For each $`m\geq1`$, let $`R_m`$ have as its rows all nonzero vectors in $`\{-1,0,1\}^m`$ whose first nonzero coordinate is $`1`$. This matrix satisfies the first-entries condition. Applying the matrix result to $`D`$ gives positive integers $`w_1,\ldots,w_m`$. The subset-sum cube
$`Q=\{\sum_{j=1}^m\varepsilon_jw_j:\varepsilon_j\in\{0,1\}\}`$
has $`2^m`$ distinct points, and every positive difference in $`Q`$ belongs to $`D`$. For two distinct binary vectors, orient their difference so that the first nonzero coordinate is positive. The resulting vector is a row of $`R_m`$, so its dot product with $`w`$ is a positive member of $`D`$.

### Color classes and a pseudointersection of cube choices

For each $`c\in\mathcal C`$, translation invariance reduces $`c`$ to a finite coloring of positive distances. Choose a color class $`C_c\in u`$. For $`C\in u`$ define
$`C^*=\{a\in C:C-a\in u\}`$,
where
$`C-a=\{t\in\mathbb N_+:a+t\in C\}`$.
The ultrafilter identity $`u+u=u`$ gives $`C^*\in u`$, and $`C^*-a=(C-a)^*\in u`$ whenever $`a\in C^*`$.

For each positive integer $`m`$ and $`c\in\mathcal C`$, put
$`D_c(m)=C_c^*\cap\bigcap_{a\in C_c^*\cap[1,m]}(C_c^*-a)`$.
This is a finite intersection of members of $`u`$, so it is central. The matrix construction produces an $`m`$-dimensional cube whose positive differences all lie in $`D_c(m)`$.

Consider the countable set of pairs $`(m,Q)`$, where $`Q`$ is a cube of $`2^m`$ distinct subset sums of $`m`$ positive integers. Impose one requirement for each coloring $`c`$, namely that every positive difference in $`Q`$ lie in $`D_c(m)`$. Also require $`m\geq b`$ for each positive integer $`b`$. Every finite set of requirements has infinitely many solutions: take $`m`$ larger than all the finitely many lower bounds and apply the cube construction to the intersection of the corresponding $`D_c(m)`$ sets.

The family of requirements has size less than $`\mathfrak p`$ and every finite intersection is infinite. By the definition of $`\mathfrak p`$, it has an infinite pseudointersection $`H`$. Each coloring requirement fails at only finitely many pairs in $`H`$, and the dimensions of pairs in $`H`$ tend to infinity.

### Joining cubes for each coloring

Start with $`M_0=1`$. Choose distinct pairs $`(m_n,Q)\in H`$ with
$`m_n\geq\max(n,M_{n-1})`$.
Retain $`n`$ generators to obtain an $`n`$-dimensional subcube $`Q_n`$. Set
$`F_n=M_{n-1}+Q_n`$
and
$`M_n=\max F_n`$.
Then $`|F_n|=2^n`$ and its minimum is $`M_{n-1}`$.

Fix a coloring $`c\in\mathcal C`$. All but finitely many chosen cube pairs satisfy its requirement. Let $`r`$ be a stage after which they all do, and set
$`X_c=\bigcup_{n\geq r}F_n`$.
Every internal positive difference of each $`F_n`$ for $`n\geq r`$ belongs to $`C_c^*`$. We verify inductively that every difference between points of the growing union belongs to $`C_c^*`$. Suppose all differences among earlier blocks are in $`C_c^*`$. Let $`M=M_{n-1}`$, choose an earlier $`x<M`$, and put $`a=M-x`$. Then $`a\in C_c^*`$ by induction and $`a\leq M\leq m_n`$. Each nonzero $`q\in Q_n`$ lies in $`D_c(m_n)`$, hence in $`C_c^*-a`$. Thus $`a+q\in C_c^*`$. These are exactly the new cross-block differences. It follows that every positive distance in $`X_c`$ lies in $`C_c`$, so $`X_c`$ is homogeneous for $`c`$.

### Excluding finite covers by thin sets

An $`m`$-dimensional subset-sum cube has at most
$`(3^m-1)/2`$ distinct positive differences. The nonzero coefficient vectors in $`\{-1,0,1\}^m`$ occur in opposite pairs, each of which contributes at most one positive value.

If $`T`$ is $`k`$-thin and $`s_n=|T\cap F_n|`$, then
$`\binom{s_n}{2}\leq k(3^n-1)/2`$.
Therefore
$`s_n\leq 1+\sqrt{k}\,3^{n/2}`$
and
$`s_n/2^n\to0`$.
The same limit holds for a finite union of $`k`$-thin sets. Since $`X_c`$ contains every sufficiently late $`F_n`$, it does not belong to $`\mathcal I_k`$ for any $`k`$.

To construct one ultrafilter that contains all $`X_c`$, partition the positive block indices into infinite sets $`L_1,L_2,\ldots`$. Let $`\mathcal J`$ be the family of all $`T\subseteq\mathbb Z`$ such that for all but finitely many $`j`$,
$`\lim_{\substack{n\to\infty\\ n\in L_j}}\frac{|T\cap F_n|}{2^n}=0`$.
This is a proper ideal. It contains the finite sets, every $`\mathcal I_k`$, and the complement of every $`X_c`$. Extend its dual filter to an ultrafilter $`V`$. Then $`V`$ is nonprincipal, contains every $`X_c`$, and avoids $`\mathcal J`$.

For the Q-point failure, partition positive integers into the dyadic cells $`[2^j,2^{j+1})\cap\mathbb Z`$ and add singleton cells at nonpositive integers. A selector restricted to even-indexed cells is 1-thin, as is its restriction to odd-indexed cells. Indeed, for two selected points in cells of the same parity, the larger exceeds twice the smaller, which makes all distances distinct. The nonpositive part misses every $`F_n`$. Hence every selector lies in $`\mathcal J`$, while all cells are outside $`V`$. The ultrafilter $`V`$ is not a Q-point.

For the P-point failure, let
$`I_n=(M_{n-1},M_n]\cap\mathbb Z`$
and, for each $`j`$, put
$`P_j=\bigcup_{n\in L_j} I_n`$.
Together with the singletons at or below $`M_0`$, these form a countable partition of $`\mathbb Z`$. Each $`P_j`$ belongs to $`\mathcal J`$, since for $`n\notin L_j`$ it meets $`F_n`$ in at most the left endpoint. Any set meeting every $`P_j`$ finitely belongs to $`\mathcal J`$. For $`n\in L_j`$, its intersection with $`F_n`$ has size at most one plus its finite intersection with $`P_j`$. Thus no member of $`V`$ meets every cell finitely, and $`V`$ is not a P-point.

Corona-García, Fernández-Bretón, and Ramos-García ask whether every translation-invariant binary coloring has a homogeneous set outside $`\mathcal I_k`$ ([Question 6.6](https://arxiv.org/html/2606.09761v1#S6)). The construction gives a homogeneous set outside $`\mathcal I_k`$ for every finite $`k`$ simultaneously, and it works for each family of fewer than $`\mathfrak p`$ finite colorings.

This supplementary argument uses the finite first-entries matrix lemma and minimal idempotents cited in the [reference list](README.md#hls02). It is a conventional proof and is not included in the Lean development.
