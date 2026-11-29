# Actual stabilizer restrictions for one-packet crossed Bol cores

**Mira Cult**

This result concerns a normalized class-two profile in the odd reciprocal two-prime setting. It detects collisions in the group itself, not just in a quotient of the group. It does not cover every nonabelian core or determine a least loop order.

For the ambient two-axis setup, see the [two-axis necessity audit](../reviews/first-degree-prime-pair-upstream-necessity-audit.md). The [sharp abelian minimum](0135-higher-cyclic-abelian-cores.md) treats a different core class.

## Hypotheses

Let $`D`$ be a finite odd-order group with an involutory automorphism $`t`$, signed marks $`\Lambda=\{a\in D:t(a)=a^{-1}\}`$, and an actual stabilizer $`H`$ satisfying $`H\cap\Lambda^2=\{1\}`$. Inside $`D`$ take a $`t`$-stable class-two normal $`p`$-group $`N`$ for an odd prime $`p`$. Write its elementary Frattini subgroup as $`F=F_1\oplus F_2\subseteq Z(N)`$. In the physical coordinates in use, the axes $`P_1,P_2`$ have $`P_i\cap F=F_i`$, first quotients $`V_i=P_i/F_i`$, and there is a Hall-fixed elementary abelian upper sector $`C`$. The axes and $`C`$ generate $`N`$, $`t`$ exchanges the two axes and preserves $`C`$, and $`P_1C`$ has unique axis–upper coordinates, with first-stage quotient $`V_1\oplus C`$. Write $`C_0=C\cap Z(N)`$. Superscripts $`+`$ and $`-`$ denote the two eigenspaces for $`t`$ in a $`t`$-stable elementary abelian group.

Take cyclic Hall factors $`B_i`$ of odd prime order $`q`$, with $`\operatorname{ord}_q(p)=n=p^k`$ and $`k\ge3`$. On axis $`i`$, both $`V_i`$ and $`F_i`$ are single irreducible degree-$`n`$ modules for $`B_i`$. The crossed bracket $`[c,-]`$ with $`c\in C`$ takes $`V_i`$ to $`F_i`$ and is $`B_i`$-equivariant. The axes' internal brackets need not vanish. **The normalized actual row hypothesis** is that $`W=H\cap N`$ is contained in $`P_1C`$ and projects onto $`C`$. Put
```math
K=W\cap P_1,\qquad U=KF_1/F_1,\qquad S=W\cap F_1.
```
The first-stage image of $`W`$ defines a linear map $`\gamma:C\to V_1/U`$: choose any actual row above $`c`$, then take its first coordinate modulo $`U`$.

## Which negative rows must have a first label?

Under these hypotheses,
```math
C^-\cap\ker\gamma\subseteq C_0,\qquad
\dim C^-\leq\operatorname{codim}_{V_1}U+\operatorname{codim}_{F_1}S.
```
In fact the physical lower label gives a linear injection $`C^-\cap\ker\gamma\hookrightarrow F_1/S`$.

Take $`c\in C^-\cap\ker\gamma`$. Multiplication of its row by an element of $`K`$ removes the first-axis first coordinate, giving an actual row $`w=cf\in W`$ with $`f\in F_1`$. Suppose $`c\notin C_0`$. At least one crossed bracket for $`c`$ is nonzero, since the axes and $`C`$ generate $`N`$. By sign exchange both are nonzero. Each is an isomorphism by irreducibility. Thus conjugation by suitable moving-axis elements carries $`t(w)=c^{-1}t(f)`$ to $`w^{-1}=c^{-1}f^{-1}`$: the two lower corrections can be prescribed independently. Internal axial brackets do not enter this conjugation, since the element being conjugated has no first coordinate on either axis.

In $`D\rtimes\langle t\rangle`$, there is therefore an outside inverter of $`w`$. Take the subgroup of elements whose conjugation on $`w`$ equals inversion exactly when their image in $`\langle t\rangle`$ is nontrivial, and equals the identity otherwise. It is a subgroup because inversion on the cyclic subgroup $`\langle w\rangle`$ has order two. Its intersection with $`D`$ has odd order and index two, since an outside inverter exists. A Sylow $`2`$-subgroup therefore supplies an outside involution $`z`$ that inverts $`w`$. Consequently $`zw`$ is another outside involution. Writing $`z=at`$ and $`zw=bt`$ shows $`w=ab^{-1}\in\Lambda^2`$, contradicting actual avoidance.

It follows that $`c`$ is central. All the surviving rows with first coordinate zero above $`C^-\cap\ker\gamma`$ lie in the central elementary group $`C_0 F_1`$. Their lower labels are additive modulo $`S`$. If a label vanishes, one can remove it using $`S`$ and obtain the pure inverted $`c\in H`$, impossible unless $`c=1`$. This proves the injection; rank–nullity proves the inequality.

## How much of two crossed attachments can be shared?

For this part add the following hypotheses. The physical axes are abelian, $`S\ne F_1`$, and $`W\cap C_0=\{1\}`$. The actual physical index is
```math
\log_p[P_1:K]=k+\dim C^- .
```
There is a top action $`R`$ on $`C,V_i,F_i`$ respecting the crossed maps, with $`tRt=R^{-1}`$ on $`C`$. Its conjugation on each $`B_i`$ has order $`n`$, and $`R^n`$ acts trivially on $`V_i,F_i`$. These are explicit additional requirements of the normalized reciprocal chart, not consequences asserted for arbitrary marked groups.

Let $`T_i=\ker(C\to\operatorname{Hom}_{B_i}(V_i,F_i))`$ and $`\ell=\dim C/(T_1+T_2)`$. Then
```math
\left\lfloor\frac{\ell}{2}\right\rfloor+\dim C_0^+\le k,
\qquad\text{and in particular}\qquad \ell\le 2k+1.
```

To prove this, put $`d=\operatorname{codim}_C T_1`$, the same as for $`T_2`$ by sign exchange, and $`u=\dim(T_1/C_0)`$. We have $`T_1\cap T_2=C_0`$ and $`\ell=d-u`$. Project $`W\cap (P_1C_0)`$ into $`P_1`$. Because $`W\cap C_0=\{1\}`$, the projected subgroup has index logarithm $`k+\dim C^- -\dim C_0`$. Let $`U_0`$ be its image in $`V_1`$. Taking brackets with actual lifts of all $`c\in C`$ proves $`[C,U_0]\subseteq S`$: the axes are abelian and the remaining upper component of the second row is central. Fix a nonzero functional on $`F_1`$ vanishing on $`S`$. Its composition with the crossed maps has rank $`d`$, since every nonzero crossed map is invertible. Hence $`\operatorname{codim}U_0\ge d`$ and the index bound gives $`d+\dim C_0\le k+\dim C^-`$.

For the sign count, if a crossed image is nonzero, the corresponding irreducible Hall modules are isomorphic and their Hom space is one-dimensional over $`\mathbb F_{p^n}`$. After identification its top action is scalar times Frobenius of order $`n`$, with scalar norm one (the $`n`$th power acts trivially on both graded modules). Indeed the faithful irreducible action of $`B_i`$ supplies this field structure and identifies the conjugation on it. Finite-field Hilbert 90 removes the scalar, and a normal basis gives one cycle of length $`n=p^k`$, hence one unipotent block in characteristic $`p`$. The crossed image and its quotient $`C/(T_1+T_2)`$ are therefore each a single block or zero. On the radical chain of the latter the signs alternate: modulo higher order, conjugating $`R-1`$ gives $`R^{-1}-1\equiv -(R-1)\bmod (R-1)^2`$. At most $`\lceil\ell/2\rceil`$ negative dimensions remain in this quotient. The two disjoint kernel parts modulo $`C_0`$ are exchanged by the sign, contributing exactly $`u`$ negatives. Therefore
```math
d+\dim C_0^+\le k+u+\lceil\ell/2\rceil.
```
Substituting $`d=u+\ell`$ yields the asserted bounds. They constrain the *common* upper directions, not the sum of all moving upper directions. They do not exclude the other core profiles or settle existence.

## Review boundary

The two results are extracted from an independently reviewed restricted precursor, not from the later growing central-kernel manuscript. This note makes the actual-row normalization and physical index explicit hypotheses; it does not claim an independent rederivation of chart normalization for every higher-rotation core. It does not claim the later nonzero-top carry or quinary band estimates, a complete nonabelian classification, or historical priority.

AI models assisted the proof, its independent mathematical review, and the public exposition. Public claim 0137 traces to proof revision `e42207e5d02e731a5e76f7c53c93cac33053a0fb` and review record `ef8bcb613f4acf5d72e5e8b346ab837a2414200d` in problem 0323. The revisions are provenance; the argument above does not require access to them.
