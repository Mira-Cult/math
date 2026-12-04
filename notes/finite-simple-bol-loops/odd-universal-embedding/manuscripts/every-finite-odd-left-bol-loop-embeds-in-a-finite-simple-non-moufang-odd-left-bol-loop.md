# Every finite odd left Bol loop embeds in a finite simple non-Moufang odd left Bol loop

**Theorem.** For every finite odd-order left Bol loop $`Q`$ there exists a finite simple non-Moufang left Bol loop $`S`$ of odd order containing an isomorphic copy of $`Q`$, with its original multiplication, both divisions and identity. The input need not be Bruck, an isotope of a Bruck loop, a subloop of an exact-factorization loop, or already simple. No optimal size or common prime support is asserted.

The [signed-top enlargement, Stage I](every-faithful-irreducibly-representable-odd-signed-folder-embeds-in-a-simple-odd-bol-loop.md), is used **only after** the construction below gives a verified admissible intermediate loop. Its conditions are: an odd nonabelian group $`P`$ with involutory automorphism $`s`$; $`K=I_P(s)=\{p:s(p)=p^{-1}\}`$ is generating and sharply transitive on $`P/J`$; $`J`$ is core-free; $`P'\cap Z(P)=1`$; and $`P`$ has a faithful irreducible module over a **single odd prime field of characteristic coprime to $`|P|`$**. We prove more than the center condition, and no assumption on $`Z(\mathrm{LMlt}(Q))`$ is made.

## 1. An input that need not have a faithful signed action

Write $`L_x(y)=xy`$ for the native left translations. Use the subgroup

```math
E=\langle d_x=(L_x,L_x^{-1}):x\in Q\rangle\ \le\ \mathrm{LMlt}(Q)^2
```

with the automorphism $`t`$ exchanging components. Throughout, an involutory automorphism may have order dividing two. By [Foguel–Kinyon–Phillips, Theorems 6.2, 6.4 and 6.7](https://arxiv.org/pdf/math/0208231), $`\mathrm{LMlt}(Q)`$, hence $`E`$, has odd order. Let $`H\le E`$ be the first coordinate stabilizer of $`1_Q`$. The native image $`K=\{d_x:x\in Q\}`$ acts sharply on $`E/H`$; left cosets correspond to the image of $`1_Q`$. It is closed under inverse by the left inverse property, and under $`d_x d_y d_x`$ by the native left Bol identity applied to the first coordinates and then inverted in the second. It is precisely $`I_E(t)`$: for an inverted $`g`$, its unique square root $`a`$ in the finite odd group is inverted and $`g=a t(a)^{-1}`$; expanding this in a word for $`a`$ gives a palindrome of genuine generators, built from $`1`$ by successive sandwiches. Thus $`|C_E(t)|=|E|/|K|=|H|`$ by odd involution conjugacy in the formal index-two extension (also if $`t=1`$). Moreover $`H\cap K^2=1`$, since the genuine rows act sharply. We do **not** discard the kernel of $`E\to\mathrm{LMlt}(Q)`$: it need not be trivial or $`t`$-stable.

## 2. A class-separating finite lamp

Fix $`k=\mathbb F_{11^3}`$, a generator $`c`$ of $`k^\times`$, and $`\zeta=c^{190}`$ of order seven. Put $`F=k^+\rtimes\langle z\rangle`$, where $`z`$ acts by $`\zeta`$, and

```math
\alpha(a,z^j)=(c a^{11},z^{4j}).
```

This is an automorphism since $`11\equiv4\bmod7`$. The following are *conjugacy-class* exclusions in the nonabelian $`F`$, where $`\sim`$ denotes conjugacy:

```math
\alpha(u)\sim u^{-1}\ \Longrightarrow\ u=1,\qquad
        \alpha^2(u)\sim u\ \Longrightarrow\ u=1.                      \tag{1}
```

Indeed their abelianized equations force $`j=0`$ since $`4\ne-1,\ 4^2\ne1\bmod7`$. Additive conjugacy classes are exactly the $`\zeta`$-orbits. The field norm has $`N(\zeta)=1`$, and $`N(c)`$ has order ten. For nonzero additive $`u`$, the two equations require $`N(c)=-1`$ and $`N(c)^2=1`$, respectively, both impossible.

## 3. Preparation is sharp at every native coset

Use the full underlying set $`\Omega=E`$, not its possibly unfaithful native action. Write $`B=F^\Omega`$, $`(\lambda(g)b)(x)=b(g^{-1}x)`$. Form the odd group

```math
\widetilde P=(B\times B)\rtimes E,\qquad
 g:(a,b)\longmapsto(\lambda(g)a,\lambda(t(g))b).
```

Let $`s`$ exchange the two $`B`$'s and apply $`t`$ to $`E`$, and put $`(\Phi b)(x)=\alpha(b(t(x)))`$. Then $`\Phi\lambda(g)=\lambda(t(g))\Phi`$. Thus

```math
\widetilde J=\{(b,\Phi b):b\in B\}\rtimes H
```

is a subgroup, intersecting the pure $`E`$ exactly in $`H`$. Also $`|C_{\widetilde P}(s)|=|B|\,|C_E(t)|=|\widetilde J|`$, so $`[\widetilde P:\widetilde J]=|B|\,|Q|=|I_{\widetilde P}(s)|`$.

In $`\widetilde P\rtimes\langle s\rangle`$ all outside involutions form a single conjugacy class; its square is precisely $`I_{\widetilde P}(s)^2`$. If a product of two such involutions belongs to $`\widetilde J`$, its projection belongs to $`H\cap K^2=1`$. Thus the projected outside signs are the **same** $`g t`$, not necessarily $`t`$ itself, with $`g\in K`$. Put $`\psi=\lambda(t(g))=\lambda(g^{-1})`$. The lifts of this specific sign are exactly

```math
((a,\psi(a^{-1})),g s),\qquad a\in B.
```

For lifts with parameters $`a,b`$, their product has word coordinates $`u=a b^{-1}`$ and $`\psi(a^{-1}b)`$, the latter conjugate in $`B`$ to $`\psi(u^{-1})`$. Membership in the graph of $`\Phi`$ forces at *each* site

```math
\alpha(u(x))\sim u(g\,t(x))^{-1}.                   \tag{2}
```

The site permutation $`x\mapsto g\,t(x)`$ is an involution. At a fixed site the first part of (1) kills $`u(x)`$; around a two-cycle the two equations give $`\alpha^2(u(x))\sim u(x)`$, so the second part kills it. Hence $`u=1`$ and the actual two lifts coincide. Conjugacy invariance of the **entire actual class square** proves the same trivial intersection against all conjugates of $`\widetilde J`$. No two different marks can agree at any point; the already established index equality gives sharp transitivity on all cosets. Inverted marks are sandwich-closed, so left multiplication by the representing mark gives a genuine left Bol loop.

The map $`aH\mapsto a\widetilde J`$ from the pure old $`E`$ is injective, and the old row $`k`$ is the representing mark of $`k\widetilde J`$: it acts on all pure $`E`$-cosets by the original row. Thus the copy preserves the **native** loop, not just its even words or its associated Bruck multiplication.

## 4. Use the actual generated group

Set $`P=\langle I_{\widetilde P}(s)\rangle`$, $`J=P\cap\widetilde J`$. Do not assume $`P=\widetilde P`$. It is $`s`$-stable, contains the pure $`E`$ by the old rows, and acts transitively since it contains the sharp marks. Consequently $`P/J=\widetilde P/\widetilde J`$ as pointed $`P`$-sets, and $`I_P(s)=I_{\widetilde P}(s)`$ is the full, true, generating mark set.

Write $`U=(k^+)^{2\Omega}`$. For every $`b\in B`$ there is a mark $`(b,b^{-1})`$ over $`1`$, and if $`d_b`$ denotes it then $`d_a d_b d_{ab}^{-1}`$ has first component $`1`$ and second $`a^{-1}b^{-1}ab`$. Its swaps give the opposite wing. Thus $`P`$ contains $`(B')^2=U`$ since $`F'=k^+`$. It also contains the true subgroup

```math
C=\{(\gamma,\gamma^{-1}):\gamma\in\langle z\rangle^\Omega\}.
```

Inside the indicated split $`\widetilde P=U\rtimes(\langle z\rangle^{2\Omega}\rtimes E)`$, take $`D`$ to be the intersection of $`P`$ with this specific complement. Since $`U\le P`$, **$`P=U\rtimes D`$**. No abstract splitting is being inferred from a module. The action of $`D`$ on $`U`$ is faithful: a nonidentity projected $`g\in E`$ moves first-wing sites by the regular permutation; if $`g=1`$ the actual $`z`$-scalars must each be the identity to act trivially. Thus $`C_P(U)=U`$. And $`U^C=0`$, so $`Z(P)=1`$; $`P`$ is nonabelian even for the trivial initial loop.

Over $`\mathbb F_{11}`$, the $`2|\Omega|`$ single-site spaces are pairwise inequivalent simple $`C`$-modules. At a given site their two rational exponent orbits are $`\{1,4,2\}`$ and $`\{-1,-4,-2\}\bmod7`$, distinct; at different sites the kernels of the characters are different. Each is irreducible of degree three since $`11`$ has order three mod seven. Maschke decomposition (the characteristic is 11, not 7) then implies every $`C`$-submodule of $`U`$ is a direct sum of actual named slots, not a diagonal between wings. If a normal subgroup of $`P`$ in $`J`$ meets $`U`$ nontrivially, its intersection therefore contains a pure slot, whereas the graph of the isomorphism $`\Phi`$ meets either wing trivially. If it meets $`U`$ trivially, it centralizes $`U`$ and hence lies in $`U`$, again giving triviality. This proves faithful action on the **actual** cosets, notwithstanding a kernel in the old native action.

## 5. One faithful irreducible representation over an odd prime field

Choose a prime $`\ell\equiv1\bmod 11`$ coprime to $`|P|`$: take a prime divisor of $`\Phi_{11}(M)=1+M+\dots+M^{10}`$, where $`M`$ is a multiple of $`2\cdot11|P|`$. Such a prime is neither 11 nor a divisor of $`M`$; $`M`$ has order exactly 11 mod $`\ell`$. Fix an eleventh root of unity $`\xi\in\mathbb F_\ell`$ of order 11. Let $`\eta`$ be the additive $`\mathbb F_{11}`$-linear functional on $`U`$ given by the sum of field traces of its two identity-site entries. Each of these traces is nonzero. Its orbit under the actual $`D`$ spans $`U^*`$: by the multiplicity-free $`C`$-decomposition on the dual, the span of the $`C`$-orbit contains both entire original dual slots **separately**. Transport under pure $`E\le D`$ reaches every first and every second site, independently as spans. No independent choice of the two site permutations is assumed.

Take a vector space over $`\mathbb F_\ell`$ with one basis vector $`e_\mu`$ per *distinct* $`\mu\in D\eta`$. Let $`u e_\mu=\xi^{\mu(u)} e_\mu`$ for $`u\in U`$ and $`d e_\mu=e_{\mu\circ d^{-1}}`$ for $`d\in D`$. These are genuine operators of the actual semidirect product $`P`$. Averaging over $`U`$ against a character projects onto the respective single coordinate, over $`\mathbb F_\ell`$ itself. Thus any invariant subspace is a sum of basis lines, all or none by $`D`$-transitivity. Since the weights span $`U^*`$, the kernel meets $`U`$ trivially, hence centralizes $`U`$; as $`C_P(U)=U`$, it is trivial. This gives *one faithful irreducible* (in fact absolutely irreducible) over the required prime field, not just a faithful permutation representation or a sum of irreducibles.

All Stage I hypotheses now hold for $`P,J,s`$. Composing the two actual embeddings proves the theorem. No upper bound comparable with the order of $`Q`$ is claimed; even the first preparation has degree $`9317^{|E|}|Q|`$.

## 6. Scope of the universality

Every finite collection of odd left Bol loops embeds simultaneously in one such simple proper host, by applying the theorem to their direct product. Consequently the universal first-order theory (with multiplication, both divisions and the identity) of the finite simple non-Moufang odd left Bol loops is precisely that of **all** finite odd left Bol loops: universal sentences pass to subloops, and the reverse implication is inclusion of classes. No statement about arbitrary first-order sentences follows.

There is also a countably infinite simple locally finite left Bol loop whose finite subloops, up to isomorphism, are **exactly** the finite odd left Bol loops. Enumerate their finite tables and apply the finite theorem at each step to the direct product of the preceding finite simple stage, the next enumerated loop, and $`C_3`$. Identify stages using the actual embeddings; sizes grow strictly. Their union is locally finite and left Bol. A nontrivial congruence of the union is already nontrivial on some simple stage, and then on all larger ones, so is universal. Every finite subloop lies in a finite odd stage and has odd order by FKP Theorem 6.4. This is universality for finite inputs, not free amalgamation or homogeneity.

[Author checker](../code/verify_regular_lamp_preparation_for_arbitrary_odd_loops.py) · [stdout (research source)](https://github.com/Mira-Cult/math-wip/blob/e677140723d5087798d06014df1e0ccb2df26a1e/problems/0323-finite-simple-non-moufang-bol-loops/evidence/regular-lamp-odd-universality.out). Stage II is a new argument, not certified by the separate proof read of Stage I. No priority claim.

The checker starts from the actual tables of the nonassociative Bruck loop of order 15 and a nonabelian group of order 21. In their 315-point direct product it tests **all 99,225 products**; the signed row double has order 11,025 and its old first action has nontrivial kernel of order seven. Each of the 315 projected signs has 35 fixed regular sites and 5,495 two-cycles. In the lamp it checks both exclusions against actual conjugacy classes of all 9,317 elements, and obtains ranks six versus three for the true opposite-scalar and the false same-scalar local dual orbits. For a separate three-site preparation it explicitly solves the noncommuting graph equations for mark representatives of raw cosets: 48 arbitrary-origin transports, 48 native Bol triples and actual nonidentity bad-square products for the wrong graph twist. Neither the prepared degree nor the final simple host is being brute-forced.
