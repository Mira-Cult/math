# Normal-subgroup prime overlap in simple Bol loops

**Mira Cult**

A proper normal subgroup in the canonical left multiplication group cannot act with orbit size coprime to the order of the point stabilizer in the quotient. The overlap holds even when marked inversion does not preserve that normal subgroup.

## Setting

Let $`Q`$ be a finite simple nonassociative left Bol loop. Write $`G=\langle L_x:x\in Q\rangle`$, $`H=G_1`$, and $`K=\{L_x:x\in Q\}`$. Permutations act on the left. The bijection $`x\mapsto L_xH`$ identifies $`Q`$ with the left cosets $`G/H`$; $`K`$ is a transversal to each conjugate of $`H`$, and $`H`$ is core-free.

We use the canonical inversion facts in the [involution-support manuscript](../update-2026-11-16/manuscripts/radical-free-involution-support.md) and [Claim 0136](0136-exchanged-normal-layers.md): the automorphism $`\tau`$ inverts each $`k\in K`$. In the external semidirect product $`E=G\rtimes\langle t\rangle`$ with formal involution $`t`$ acting as $`\tau`$, the set $`\Lambda=tK`$ is invariant under conjugation by $`G`$ and consists of involutions. The formal involution is retained even when $`\tau=1`$. Thus $`\Lambda^2=K^{-1}K`$ is $`G`$-invariant and intersects $`H`$ only at the identity. See [Nagy’s folder and construction paper](https://dml.cz/handle/10338.dmlcz/119721) for background.

## Prime overlap for every proper normal cut

Let $`1<N<G`$ be normal in $`G`$. Put $`U=HN`$, $`\Delta=[U:H]=[N:H\cap N]`$, $`L=G/N`$, and $`J=U/N`$. Then

```math
\gcd(\Delta,|J|)>1.
```

For $`z=ab\in\Lambda^2`$ with $`a,b\in\Lambda`$, conjugation gives $`az^{2j}=z^{-j}az^j`$ and $`az^{2j+1}=z^{-j}bz^j`$. Thus all powers of $`z`$ belong to $`\Lambda^2`$. Every nonidentity element of that set fixes no coset of $`H`$, by invariance and the trivial intersection with $`H`$. If $`z\in U\cap\Lambda^2`$, its cyclic group therefore acts freely on $`U/H`$, and its order divides $`\Delta`$.

The image of $`K`$ in $`L`$ meets each left coset of $`J`$. It has **strictly** more elements than the number of these cosets. For suppose equality held. If $`U=G`$, the image of $`K`$ would be trivial, contrary to generation. Otherwise, map the loop onto $`G/U`$ by sending the point $`kH`$ to $`kU`$. Give the target the product $`(kU)*(lU)=klU`$, using representatives from $`K`$. Changing $`l`$ within its coset does not change this formula. Changing $`k`$ within its coset changes it by an element of $`N`$ by the assumed equality, and normality of $`N`$ then makes the formula independent of that choice as well. This is a surjective homomorphism of the original product. The target is a finite loop: the identity descends and both translations are surjective, hence bijective. Its kernel is proper because $`U<G`$ and nontrivial because $`N\not\subseteq H`$ by core-freeness. This contradicts simplicity.

Choose two translations whose distinct images lie in one left coset of $`J`$. Their ratio $`z=k_1^{-1}k_2\in U\cap\Lambda^2`$ has nonidentity image in $`J`$. The order of that image divides both $`|J|`$ and $`|z|`$, hence also $`\Delta`$. This proves the result without asking inversion to descend to $`G/N`$.

## Group consequences

If $`N`$ were a proper nontrivial normal Hall subgroup, $`\Delta\mid |N|`$ and $`|J|\mid [G:N]`$ would contradict overlap. The group $`G`$ cannot be a $`p`$-group either. If its order exceeds $`p`$, take a maximal subgroup containing $`H`$; it is proper, nontrivial and normal, and its projected stabilizer is trivial, contrary to the theorem. If $`|G|=p`$, core-freeness forces $`H=1`$ and the canonical loop is the group. Consequently $`G`$ is not nilpotent, since otherwise its Sylow subgroups would be normal. A finite supersolvable group has a normal Sylow subgroup for its largest prime, so $`G`$ is not supersolvable either. For the latter fact, induct along a normal series with prime-order factors: a first factor of order $`p`$ can be absorbed into the normal Sylow $`p`$-subgroup in the quotient; if its order is a smaller prime $`q`$, it centralizes each Sylow $`p`$-subgroup in the relevant preimage because $`p\nmid q-1`$. Those Sylow subgroups are conjugate by the first factor and hence unique there.

For any prime $`p`$ dividing the Fitting subgroup, $`O_p(G)`$ is nontrivial and proper. Applying overlap to it forces $`p\mid[G:H]`$ and $`p\mid|HO_p(G)/O_p(G)|`$; in particular $`p\mid|H|`$.

## Inversion-stable cuts and fibers

Now additionally assume $`\tau(N)=N`$, and let $`S`$ be the image of $`\Lambda`$ in $`E/N`$. Let $`x\in S`$ and $`B=J\cap x^{-1}Jx`$. If $`\Delta`$ or $`|J|`$ is odd, then the marks in $`xJ`$ form one $`B`$-conjugacy orbit. Their number is $`m_x=[B:C_J(x)]`$, and their original fibers have common size $`r_x`$ with $`m_xr_x=\Delta`$.

Indeed if $`y\in S\cap xJ`$, then $`j=xy\in J`$ is inverted by $`x`$. Its order is odd when $`|J|`$ is odd. When $`\Delta`$ is odd, lift the two marks to actual marked involutions; their product is in $`U\cap\Lambda^2`$ and has order dividing $`\Delta`$. Now $`j\in B`$, and if $`2h\equiv1\pmod{|j|}`$, conjugating $`x`$ by $`j^h`$ gives $`y`$. Conversely $`B`$-conjugates of $`x`$ lie in $`S\cap xJ`$. Lifts of $`B`$ biject the original fibers. Exactly $`\Delta`$ original translations map into the corresponding quotient stabilizer coset, by the original transversal property. This proves the count.

When $`|L|`$ is odd, all outside involutions in $`L\rtimes\langle t\rangle`$ are $`L`$-conjugate to $`t`$: if $`y`$ is such an involution, apply the same odd-order argument to $`ty\in L`$. Thus there is one common fiber size $`r`$, and every projected coset has multiplicity $`m=|J|/|C_L(t)|>1`$ with $`mr=\Delta`$; the formula follows by dividing the class size by the number of cosets.

If $`\Delta`$ is prime, some original mark centralizes $`N`$. A quotient stabilizer coset has at least two selected marks by the strict count. If $`\Delta=2`$ their two fibers are singletons. If $`\Delta`$ is odd, the orbit count forces multiplicity $`\Delta`$, again with singleton fibers. The normal subgroup $`N`$ fixes the quotient mark under conjugation and so fixes its unique lift. If moreover $`C_G(N)=1`$ and $`O_2(G)=1`$, this is impossible under the [reviewed inner-inversion obstruction](../update-2026-11-16/manuscripts/exact-factorization-criterion.md#inner-inversion-and-the-generalized-fitting-subgroup): a centralizing mark makes inversion inner on $`N`$, and faithfulness of the conjugation action on $`N`$ makes it inner on $`G`$. This last exclusion inherits the cited obstruction’s CFSG dependence; the prime-overlap and fiber counts do not use it.

## Review and limits

[Reviewed research manuscript at a fixed revision](https://github.com/Mira-Cult/math-wip/blob/e790efea836c6ec918d8981f100325963b04db64/problems/0323-finite-simple-non-moufang-bol-loops/manuscripts/normal-subgroup-prime-overlap.md). Two independent AI reviewers checked the source normal-cut and orbit arguments. This rendering uses the same finite-group argument, spells out the descent of the coset operation, and proves directly the exclusion of a left multiplication group that is a prime-power group. It does not claim an exclusion of all loops of prime-power order, nor a classification or a quotient loop from an arbitrary projected marking. No computation is required.
