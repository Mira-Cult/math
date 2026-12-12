# Cone-avoiding c.e. steps for the three-block arithmetic staircase

The new ingredient is a c.e. step $`w<d`$ satisfying the ambient guard $`N(w,d)`$ while omitting a prescribed $`x\nleq w`$. It need not be the jump of $`w`$. This distinction removes the wrong-input problem for long staircases: even a nonzero $`x`$ very far below the intended finite jump can be kept out of every preparatory step.

Combined with [the nonhigh auxiliary theorem](nonhigh-auxiliary.md) and the previously reviewed ANR-supported compiler, this gives uniform parameter-free pure-order $`\Pi_3`$ definitions for **every arithmetical Turing degree**, from an arithmetic specification of a representative with any given finite jump bound. The result and all claims below presuppose the indicated mathematical dependencies, not formal verification.

## 1. A single escape function against all array-recursive tracers

Fix a base oracle $`W`$ of degree $`w`$. Write

```math
m_W(k)=\max\{k,\text{ last stage of change of }W'\upharpoonright k\}
```

for the usual array modulus from an increasing $`W`$-computable enumeration of the jump; use zero if there is no change. Take an ordinary pairing $`\langle n,s\rangle\ge n,s`$ increasing in $`s`$. We use the standard fact that for any $`u\ge w`$ array recursive (AR) over $`w`$, each total $`u`$-computable numerical function is eventually bounded by $`m_W`$; see [Cai, Definitions II.2.2 and II.2.5](https://richardashore.github.io/theses/MingzhongCai_S.pdf#page=25). Equivalently, one can use any fixed standard indexing of the jump in that criterion.

**Claim.** Given any $`x\nleq w`$, there is a $`W`$-c.e. set $`D`$ with $`d=\deg(W\oplus D)`$ omitting $`x`$, and a total $`f\le_T W\oplus D`$ which has **no** uniformly $`U`$-c.e. trace of width $`n+1`$ for **any** $`U`$ of degree $`u\ge w`$ AR over $`w`$. Here a trace is a sequence of finite sets $`T_n`$, uniformly enumerable from the oracle, with $`f(n)\in T_n`$ and $`|T_n|\le n+1`$.

We will construct a total $`W`$-computable approximation $`f_s(n)`$, nondecreasing in $`s`$, with limit $`f(n)`$. On infinitely many unbounded winning inputs $`n`$, it will satisfy

```math
t_0=n,\quad t_{j+1}=1+m_W(\langle n,t_j\rangle),\qquad
 f_{t_j}(n)\ge t_j\quad(0\le j\le n+1).                         \tag{1}
```

These are **semantic** stages; the construction will not decide them.

First see why this suffices. Suppose $`T_n`$ were such a trace. On input $`\langle n,s\rangle`$, using $`U`$ find the first enumerated number of $`T_n`$ at least $`f_s(n)`$. This is a total $`U`$-computable function, since $`f_s(n)\le f(n)`$ on **all** inputs, including losing ones. It is therefore bounded by $`m_W(\langle n,s\rangle)`$ for all sufficiently large paired inputs. Fix a winning $`n`$ so large that the bound holds for all $`s`$ at this $`n`$. The answers at $`s=t_j`$ belong to the same $`T_n`$; the answer at $`t_j`$ is at least $`t_j`$ and, for $`j\le n`$, strictly less than $`t_{j+1}`$. There are $`n+2`$ distinct answers, impossible. In particular the claim forces $`d>w`$, since $`w`$ itself is AR over $`w`$.

## 2. Building the approximation and omitting the cone

Let $`m_{W,s}(k)`$ be the same maximum using only changes through stage $`s`$. Define $`t_{0,s}=n`$, $`t_{j+1,s}=1+m_{W,s}(\langle n,t_{j,s}\rangle)`$ for the input $`n`$ in question. The stage values are nondecreasing in $`s`$ by monotonicity of the modulus in both arguments, and strictly increasing in $`j`$. Each has the indicated finite limit by induction. In fact $`t_{j,s}=t_j`$ for $`s\ge t_j`$: the prior value has stabilized and all relevant changes occurred by $`t_j-1`$. Thus the computable-in-$`W`$ target

```math
F_s(n)=\min(s,t_{n+1,s})
```

increases weakly, stabilizes, and has $`F_{t_j}(n)=t_j`$ for all stages in (1).

If $`x\le w'`$, fix a binary $`W`$-computable approximation $`X_s\to X\in x`$; otherwise no cone-avoidance requirements are needed since $`d\le w'`$. In the former case use the following finite-injury priority order:

```math
R_0,\ P_0,\ R_1,\ P_1,\ldots .
```

Here $`R_e`$ prevents $`\Phi_e^{W\oplus D}=X`$, and $`P_e`$ obtains one winning input. With no $`R_e`$'s simply run the positive requirements. At stage $`s\ge1`$ visit the first $`s`$ requirements in priority order. All data and actions are computable in $`W`$.

* On each appointment $`P_e`$ takes a never-before-used input $`n>s`$, and a fresh marker outside all higher restraints. Before appointment an input's value is zero. While active, starting at stage $`n`$, follow $`F_s(n)`$ exactly. On **each** strict increase of this row enumerate its current marker into $`D`$ and give it a new fresh marker outside all higher restraints. Every marker location in the entire construction is used at most once. A positive enumeration resets lower-priority restraints and cancels lower appointments; canceled inputs are frozen permanently at their current values and cannot be reassigned. A canceled $`P_j`$ can take a different input on its next visit.
* A requirement $`R_e`$ watches the length through at most $`s`$ of initial agreement of the stage computation $`\Phi_{e,s}^{W\oplus D_s}`$ with $`X_s`$. On a new record since its latest reset it preserves all the indicated $`D`$-uses, keeping earlier restraints as well, and cancels all lower-priority appointments. The current oracle approximation includes earlier enumerations at that stage. Later lower appointments select fresh markers above these restraints. Only a higher-priority enumeration can spoil the preserved computations.

Define $`f_s(n)`$ by the resulting row values at the end of stage $`s`$. The rows are nondecreasing and each is bounded by the limiting target, so the limit exists. Moreover $`f\le_T W\oplus D`$: simulate through stage $`n`$ to see whether the input was ever appointed (it cannot be newly appointed later). An unappointed or already frozen row is settled. For an active row ask $`D`$ about its marker. A negative answer makes the current value final, including the possibility of later cancellation. A positive answer allows waiting for its actual enumeration, then repeating with the new state. Only finitely many strict increases can occur on that input; no marker can later be recycled. Use value zero on any never-appointed small inputs.

By induction each requirement is injured only finitely often and acts only finitely often. A final appointment of $`P_e`$ has finitely many increases. For $`R_e`$, after higher actions end, infinitely many record expansions would compute $`X`$ from $`W`$: hardwire the last-injury cutoff, wait for an expansion covering the desired bit, and use the protected value. Later unbounded expansions agree with that same value, hence it equals the limit bit. This contradicts $`x\nleq w`$. Finitely many records imply the attempted reduction is not total and correct, since any longer true initial segment would eventually be seen. Each final $`P_e`$ appointment follows the target from stage $`n`$ onwards, so all the mutually distinct final inputs satisfy (1). This proves the claim.

**Optional lowness, with the same omission.** Insert $`L_e`$ between $`R_e`$ and $`P_e`$ (retain $`L_e`$ even when the $`R`$'s are absent). Until reset by a higher-priority enumeration, $`L_e`$ acts once upon first seeing $`\Phi_{e,s}^{W\oplus D_s}(e)\downarrow`$: preserve the finite $`D`$-use, cancel all lower appointments, and set its flag to one. A reset clears its restraint and flag. The preceding induction still applies: a final $`L_e`$ acts at most once, and its computation cannot then be injured. A divergent final computation therefore leaves flag zero, and a convergent one eventually has a protected use. The $`W`$-computable stage flags converge to $`(W\oplus D)'`$, giving $`d'=w'`$ by the relative limit lemma and monotonicity. No uniform enumeration of the true markers or of the winning rows follows.

## 3. The honest edge

For $`w<d`$ let $`N(w,d)`$ denote the following pure-order predicate with ambient quantifiers:

```math
\forall u,z,H\ \exists v\
 \left[
 \neg(w\le u\le z\land d\le z<H)\ \lor\
 w<v<u\ \lor\ (u\le v<H\land v\nleq z)
 \right].
```

It excludes a strong minimal cover of any $`z\ge u,d`$ in the cone above $`u`$ when $`u=w`$ or $`u`$ is minimal over $`w`$. As in [the subhalting compiler, §2](../proof.md), every such $`u`$ is AR over $`w`$: a non-AR minimal extension would be c.e. over a proper intermediate base by the relative Cai–Shore theorem, impossible by relative splitting.

Take $`d`$ from the claim. Then $`p=d\vee u`$ is c.e. over $`u`$. If it were AR over $`u`$, it would be c.e. traceable over $`u`$ by the relativized c.e. theorem of Ishmukhametov, as recorded in [Cai, Theorem XI.1.5](https://richardashore.github.io/theses/MingzhongCai_S.pdf#page=149). In particular $`f\le_T p`$ would have a $`U`$-c.e. trace of width $`n+1`$. If the traceability statement is given with another fixed order, apply it to consecutive finite tuples of $`f`$ and project: choose strictly increasing $`U`$-computable endpoints $`a_0=0,a_1,\ldots`$ so the old width at $`j`$ is at most $`a_j+1`$ for $`j\ge1`$, patching the initial finite block. This contradicts §1. Thus $`p`$ is array nonrecursive (ANR) over $`u`$; the same holds above $`p`$, so no such $`z`$ has a relative strong minimal cover, by the relative ANR cupping theorem. This proves $`N(w,d)`$ with $`x\nleq d`$.

## 4. The finite arithmetic staircase

For every $`w<d`$ satisfying $`N(w,d)`$, if $`d`$ is AR over $`w`$ then

```math
d'\ge w''.                            \tag{2}
```

Indeed otherwise the [nonhigh auxiliary theorem](nonhigh-auxiliary.md) supplies a minimal $`u`$ over $`w`$ with $`d\vee u`$ c.e. traceable over $`u`$, and hence with a strong minimal cover there, contrary to $`N`$. For an absolutely AR degree $`d`$, the same absolute $`0'`$-weak-truth-table majorant works relative to every $`w\le d`$ via $`0'\le_m W'`$; so (2) always applies to an absolutely AR upper endpoint.

Fix $`k\ge1`$, and write $`0^{(k)}`$ for the genuine $`k`$-th jump. At any positive $`x`$, a staircase is

```math
b_0=0,\qquad b_j<b_{j+1},\quad N(b_j,b_{j+1})\ (0\le j<k-1),
 \qquad b_{k-1}\le m<d=m\vee x,\qquad N(m,d).
```

Every such $`x`$, including $`x\le0^{(k-1)}`$, has a staircase. Apply §3 repeatedly, always omitting $`x`$. Then use the [two-bit joining construction](two-way-decoding.md) relative to $`b_{k-1}`$ with $`x\nleq b_{k-1}`$ to get $`m\ge b_{k-1}`$ and $`m'=m\vee x=d`$. The genuine jump satisfies $`N`$ by the cited subhalting compiler, §2.

If $`0<x\le0^{(k)}`$, every such staircase has an absolutely ANR $`d`$. Otherwise all its rows are absolutely AR by downward closure. Applying (2) to successive edges and using jump monotonicity gives $`b_j'\ge0^{(j+1)}`$, whence $`x\le m'`$. Thus $`m<d\le m'`$. Relative AR over $`m`$ gives $`d''=(d\vee m')'=m''`$ by the totality bound from the cited §2, contradicting $`d'\ge m''`$ from (2) on the final edge. In particular no bounded complementation subformula is needed in this version.

For completeness, let $`R(\bar x)`$ be any degree-invariant arithmetic predicate on finitely many representative tapes, supported where all its coordinates are at most $`0^{(k)}`$. For a nonzero tuple, a wrong trial chooses a positive coordinate $`x_i`$ and a staircase for it, and requires the [ANR-supported compiler, §2](supported-compiler.md) sign

```math
\neg\bigl(R(\bar x)\land \bigvee(\bar x,d)
                                \text{ is absolutely ANR}\bigr).
```

At a false tuple any positive coordinate works; at a true tuple no such trial passes by the preceding paragraph. At the all-zero tuple require instead the closed numerical sign $`\neg R(\bar0)`$ via the same standard arithmetic tables. Bottom is a leading degree certified by a universal lower test; positivity is then a strict comparison. The finitely many leading rows, pure universal leastness for the final join and the $`\forall\exists`$ tests $`N`$ combine with each corresponding $`\Sigma_3`$ sign in one pure $`\exists\forall\exists`$ expression by finite conjunction and disjunction with independent bound variables. Negating defines $`R`$ by a pure $`\Pi_3`$ formula. The operations on syntax are effective; the choice of the actual witnesses in §§1–3 is not asserted effective. Taking degree equality to an arithmetically specified representative gives the stated singleton result.

## Review and scope

The 12,045-byte draft received independent checks of all four sections, including the finite-stage clocks, threshold search on arbitrary losing rows, finite-injury readback, relative trace-width conversion, honest activation and the finite high-jump induction. The optional lowness paragraph and precise citations in the 12,890-byte revision received a separate check by the coordinating and auxiliary readers. The construction asserts existence of the actual steps, not a uniform operator producing their witnesses. This note uses only finite staircases; any argument using an infinite chain requires its own verification.
