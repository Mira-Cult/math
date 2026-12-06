# Minimal strong amalgams on the compatible side

This is a companion to [the odd/even wreath amalgams](0140-odd-even-wreath-amalgams.md). Retain its notation: $`p`$ is an odd prime, $`X=V\rtimes\langle t\rangle`$ is $`C_p\wr C_p`$, $`w=\sum e_i`$, and $`A=\langle w,t\rangle`$.

**Theorem.** If the identification $`\alpha`$ preserves $`\langle w\rangle`$, the two copies have a strong amalgam in a group of order $`p^{2p}`$, and no smaller finite group can be a strong amalgam. More generally, for $`k\ge1`$, among split hosts $`M\rtimes\langle t\rangle`$ with $`M`$ elementary abelian, all input bases $`U_i`$ contained in $`M`$, and the same shift $`t`$ and vector $`w`$ shared by every copy, the sharp minimum order for $`k`$ pairwise strong copies is
$
p^{\,p+(p-1)\lceil\log_p k\rceil+1}.
$
Only the two-copy minimum is asserted among arbitrary finite group hosts.

## Two copies and the exact minimum

Untwist $`\alpha`$ using an automorphism of the second input as in the companion, so it suffices to glue by the identity. Set $`M=(V\oplus V)/\langle(w,-w)\rangle`$. The two base copies embed and meet exactly in the common $`\langle w\rangle`$. The diagonal shift fixes the quotient relation. Adjoin this common $`t`$: the resulting two subgroups meet exactly in $`\langle w,t\rangle`$, and the host has order $`p^{2p}`$. In any finite group strong amalgam, the product set of the two subgroups has cardinality $`|X|^2/|A|=p^{2p}`$, proving minimality. This bound is not asserted for nonassociative hosts. Precomposing the second embedding by the inverse extending automorphism restores the original identification without changing either image.

## Many copies with a common shift

Let $`R=\mathbb F_p[\varepsilon]/(\varepsilon^p)`$ and $`S=R/(\varepsilon^{p-1})`$, with $`t`$ acting by multiplication by $`1+\varepsilon`$, and $`w=\varepsilon^{p-1}\in R`$. The original rotating base identifies with $`R`$ as a cyclic module: $`t-1`$ is one Jordan block of size $`p`$ on the regular shift module. For $`d=\lceil\log_p k\rceil`$, take $`M=R\oplus S^d`$. For each $`b\in\mathbb F_p^d`$, the graph
$
U_b=\{(r,b\,\bar r): r\in R\},\qquad \bar r=r\bmod\varepsilon^{p-1},
$
is an invariant cyclic base of dimension $`p`$. Two distinct graphs intersect exactly in $`\mathbb F_p(w,0)`$: a nonzero component of their difference $`b-c`$ forces $`\bar r=0`$. Thus adjoining the same $`t`$ gives $`p^d`$ copies from which $`k`$ can be chosen.

Conversely consider any allowed split host and put $`N=t-1`$ on $`M`$, so $`N^p=0`$. In the $`i`$-th cyclic base choose $`x_i`$ with $`N^{p-1}x_i=w`$, and set $`v_i=N^{p-2}x_i`$. The vectors $`v_i`$ lie in $`\operatorname{im} N^{p-2}`$, satisfy $`Nv_i=w`$, and are distinct modulo $`\mathbb F_p w`$: equality would give a two-dimensional subspace common to two inputs. The affine solution set for $`Nv=w`$ in $`\operatorname{im}N^{p-2}`$ has direction $`\ker N\cap\operatorname{im}N^{p-2}`$, of dimension $`s`$ equal to the number of Jordan blocks of length at least $`p-1`$. It contains one block of size $`p`$, since $`w\in\operatorname{im}N^{p-1}`$ is nonzero. There are at most $`p^{s-1}`$ classes modulo $`w`$. Thus $`s-1\ge \lceil\log_p k\rceil`$ and $`\dim M\ge p+(p-1)\lceil\log_p k\rceil`$, as desired.

For $`p=3`$, the group of order $`729`$ accommodates three order-$`81`$ copies, pairwise sharing exactly the same nine elements. Independent finite enumeration of the three bases gave sizes $`27,27,27`$, three intersection sizes of $`3`$, and three pairwise sum sizes of $`243`$. The general proof received a second internal mathematical check; no formal verification, independent human review or priority claim is made.
