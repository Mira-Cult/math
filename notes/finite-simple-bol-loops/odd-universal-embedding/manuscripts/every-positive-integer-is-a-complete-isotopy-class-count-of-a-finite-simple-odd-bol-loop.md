# Every positive integer is an exact isotopy-class count for a finite simple proper odd Bol loop

**Status:** Written research proof with author-verified finite controls. This continuation does not inherit independent review from the earlier universal embedding theorem. It is not human-refereed or formally verified.

[Public claim 0142](../../claims/0142.md) · [Pinned research source](https://github.com/Mira-Cult/math-wip/blob/e790efea836c6ec918d8981f100325963b04db64/problems/0323-finite-simple-non-moufang-bol-loops/manuscripts/every-positive-integer-is-a-complete-isotopy-class-count-of-a-finite-simple-odd-bol-loop.md).

**Theorem.** For every $`d\ge1`$ there is a finite simple non-Moufang odd left Bol loop $`S`$ such that **exactly $`d`$** ordinary isomorphism classes of loops are isotopic to $`S`$. These are oriented isotopisms in the usual three-bijection sense, not parastrophes, top-labeled isotopes, an order-histogram separation, or a lower bound on examples. Moreover the $`d`$ types can be indexed by $`j=0,\ldots,d-1`$ so that their entire based automorphism subgroups inside their genuine left multiplication groups are respectively $`C_5^j`$. Under uniform rebasing of the identity with the common row set, the proportion of points of type $`j`$ is

$$
\binom{d-1}{j}(1/3)^j(2/3)^{d-1-j}.
$$

In particular there is no absolute upper bound on the number of ordinary isotypes in an oriented isotopy class of finite simple proper odd left Bol loops. There is no historical priority or minimum-degree assertion.

The two inputs from the [equivariant universal-host theorem](equivariant-universal-simple-odd-bol-hosts-and-their-entire-midpoint-action.md) have different roles. All actual host origins can be moved onto the original $`Q`$ by genuine row-normalizers, and every original row-normalizer extends, giving an **upper** bound. At an origin over $`x`$ the entire group of native automorphisms belonging to $`\mathrm{LMlt}`$ is isomorphic to the stabilizer of $`x`$ in the canonical diagonal of the source row double. Those groups, which are genuine based isomorphism invariants of individual isotopes, give a matching **lower** bound. Neither abstract equality of the left groups nor mere inclusion of permutation groups gives this conclusion.

## 1. A $`3p`$-point source with exactly two native types

Take any prime $`p>3`$ and $`A=\mathbb F_p^2`$. Give $`h`$ of order three the matrix

$$
X=\begin{pmatrix}0&-1\\1&-1\end{pmatrix},
       \qquad T=\begin{pmatrix}0&1\\1&0\end{pmatrix}.
$$

Then $`TXT=X^{-1}`$, $`X^2+X+1=0`$, and $`X-1`$ is invertible. In $`G=A\rtimes\langle h\rangle`$ define $`t`$ by $`T`$ on $`A`$ and $`h\mapsto h^{-1}`$. Put $`H=C_G(t)=A^+`$, the one-dimensional diagonal line, and $`K=I_G(t)`$. For $`k,l\in K`$, if $`kl\in H`$ then $`kl=k^{-1}l^{-1}`$, whence $`k^2=l^{-2}`$, and unique odd roots give $`kl=1`$. The class-square $`K^2`$ is conjugacy-invariant by the full outside involution class in $`G\rtimes\langle t\rangle`$. As $`|K|=[G:H]=3p`$, the actual marks are sharply transitive on all left cosets $`G/H`$ and give a left Bol loop $`Q_p`$.

The marks contain $`h`$ and the negative $`T`$-line. Neither sign line is $`X`$-invariant: on such a line $`T`$ is scalar and $`TXT=X^{-1}`$ would make $`X=X^{-1}`$, hence $`X=1`$, impossible. Thus the negative line and its $`h`$-conjugates span $`A`$, so $`K`$ generates $`G`$; and the positive line is core-free. The true left group is $`G`$. Its canonical paired group on the raw point action is the graph of $`t`$, so its diagonal $`F_0`$ is $`H`$. This group fixes all $`p`$ cosets in $`A/H`$. At every point in the other two $`p`$-point top blocks, $`H`$ intersects the true stabilizer in $`H\cap h^{\pm1}Hh^{\mp1}=1`$. (If $`X^2`$ preserved the line, $`X`$ would as well.)

There are two orbits under **some genuine full-row-normalizing permutations**: right multiplication by any vector in $`A`$ is well-defined on $`G/H`$, centralizes the entire left action, and acts transitively in each top block. The sign $`t`$ preserves $`H,K`$ and interchanges the two other blocks. Thus these permutations have exactly two orbits, sizes $`p,2p`$. No additional row-normalizer can merge them: it conjugates the canonical paired group and its fixed diagonal and transports actual point stabilizers; the orders here are $`p`$ and $`1`$.

## 2. Products, complete host classification and frequencies

For $`k=d-1\ge1`$ take $`Q=Q_5^k`$. The genuine paired group and its diagonal are the direct products of those of the $`k`$ factors: all mixtures of individual rows, including a row on just one coordinate, occur. At a point having exactly $`j`$ coordinates in the fixed $`p`$-point block, the full old diagonal point stabilizer is $`C_5^j`$. The product of the exhibited row-normalizers, together with **all actual permutations of the equal factors**, is transitive on points for each $`j`$. The cardinalities for different $`j`$'s cannot merge under further old equivalences. There are precisely

$$
\binom{k}{j}5^j10^{\,k-j}
$$

source points of this kind.

Now apply the equivariant universal host, preserving the actual based copy of this $`Q`$. Every host origin is equivalent to one source origin, and the displayed transitive permutations on each $`j`$-stratum extend. So there are at most $`k+1`$ host isotypes. At that host origin the entire $`\mathrm{Aut}\cap\mathrm{LMlt}`$ is **exactly** $`C_5^j`$. An isomorphism of two native rebased loops conjugates their full left groups and their based automorphism groups, hence also these intersections. Different $`j`$'s cannot merge. This gives exactly $`k+1`$ throughout the whole isotopy class, not just in a selected list of principal isotopes: every oriented isotope is isomorphic to a single-row-set rebasing by the odd square-root argument in the cited theorem. The two successive diagonal charts have a constant-size fiber, so the source frequencies give exactly the stated host frequencies. For $`d=1`$, start with the nontrivial group $`C_3`$, whose old diagonal is trivial (the canonical paired group is its inverse graph), all of whose origins are row-normalizer-equivalent. The same host theorem applies.

More generally, take distinct primes $`p_i>3`$, multiplicities $`k_i\ge1`$, and the product of $`Q_{p_i}^{k_i}`$. All possible native subgroups $`\prod_i C_{p_i}^{j_i}`$, $`0\le j_i\le k_i`$, occur as the entire based intersection, and the hosted loop has exactly $`\prod_i(k_i+1)`$ isotypes, with the independent binomial frequencies. Within each equal-prime block factor permutations supply the upper bound; orders alone distinguish the different vectors across named primes. The single-class and arbitrarily long-class statements concern constructed finite simple loops, not the inference that such groups characterize isotopes for arbitrary loops.

[Author checker](../code/verify_prescribed_complete_native_isotope_counts.py) · [stdout](../evidence/prescribed-complete-native-isotope-counts.out). The universal conclusion uses the explicit proof, not a factorial-size unperformed enumeration. This source is separately reviewable from the universal and equivariant host theorems.
