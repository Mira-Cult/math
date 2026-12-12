# One arithmetic cap on a countable N-chain forces an ANR anchor and three-block arithmetic in both signs

The result is conditional on the mathematical inputs specified here, in particular the nonhigh auxiliary theorem and the earlier anchored arithmetic compiler; it is not a formal verification. There are two separate assertions.

* There is a pure-order, parameter-free $`\Sigma_3`$ formula $`E(h)`$ true of $`0'`$ such that **every** $`h`$ satisfying it is array nonrecursive (ANR).
* Every ordinary arithmetic relation on finitely many representative reals invariant under Turing equivalence in each coordinate has **both** a pure $`\Pi_3`$ definition and a pure $`\Sigma_3`$ definition on the whole Turing degrees. The two syntactic translations are effective; there is no support assumption or prescribed finite-jump bound on the input tuple.

The anchor argument uses a whole countable chain in one arithmetic cap. No witness needs to keep the free inputs out of a cone, and the final input-dependent joining step of the finite staircase is not used.

## 1. Low honest steps

All degrees and relative notions in the semantic arguments are genuine. Write $`w<d`$ for $`w\le d\land d\nleq w`$. For $`w<d`$, use the ambient pure-order test

```math
N(w,d):\ \forall u,z,H\ \exists v\
 \left[\neg(w\le u\le z\land d\le z<H)\ \lor\
        w<v<u\ \lor\ (u\le v<H\land v\nleq z)\right].
```

It forbids a strong minimal cover of any $`z\ge u,d`$ in the cone over $`u`$, whenever $`u=w`$ or $`u`$ is minimal over $`w`$. For fixed $`w`$, the test is upward closed in $`d`$.

**Low-step lemma.** For each $`w`$ there is $`d>w`$ c.e. over $`w`$, with $`d'=w'`$, satisfying $`N(w,d)`$.

We give the low variant of the [marker-winner construction, §§1–3](arithmetic-staircase.md). Fix $`W\in w`$. Let $`m(k)`$ be the least $`s\ge k`$ with the standard increasing $`W`$-enumeration of $`W'`$ correct below $`k`$. Its stage approximation $`m_s(k)`$ takes the maximum of $`k`$ and the latest change stage below $`k`$ through stage $`s`$, using zero if none. Pairing $`\langle n,t\rangle`$ is at least both entries and increasing in $`t`$.

For an input $`n`$ consider the semantic times

```math
t_0=n,\qquad t_{j+1}=1+m(\langle n,t_j\rangle).
```

Use $`m_s`$ instead for the stage values $`t_{j,s}`$. These increase weakly in $`s`$, strictly in $`j`$, and $`t_{j,s}=t_j`$ whenever $`s\ge t_j`$, by induction. Thus

```math
F_s(n)=\min(s,t_{n+1,s})
```

is nondecreasing and eventually constant; at $`s=t_j`$ for $`0\le j\le n+1`$ it equals $`t_j`$.

Build a $`W`$-c.e. set $`D`$ and a nondecreasing-in-stage $`W`$-computable approximation $`f_s(n)`$ to a total $`f\le_T W\oplus D`$. Interleave requirements

```math
L_0,P_0,L_1,P_1,\ldots .
```

At stage $`s\ge1`$ visit the first $`s`$ in order, using the latest approximation to $`D`$.

* $`L_e`$ protects the first witnessed convergence of $`\Phi_e^{W\oplus D_s}(e)`$ since its last reset, restraining the $`D`$-use and canceling lower positive appointments when it installs that restraint. Look for computations for at most $`s`$ steps. A higher enumeration resets it.
* At appointment $`P_e`$ takes an unused input $`n>s`$ and a fresh marker outside all higher restraints. Unappointed inputs have value zero. While active, from stage $`n`$ onward the row tracks $`F_s(n)`$. Every strict increase enumerates its marker into $`D`$, takes a new globally fresh one outside higher restraints, and resets all lower requirements. Canceled rows are frozen permanently at their current values; their inputs and markers are never reused. A canceled requirement can be reappointed on a new row.

Each requirement settles by finite injury. After higher actions cease, a negative requirement protects at most one convergence; a positive one's final row increases only finitely often. The protection flags converge to the actual jump of $`W\oplus D`$: a final protected computation is true and any true computation is eventually visible. Thus $`d=\deg(W\oplus D)`$ has $`d'=w'`$. For $`f(n)`$, simulate through stage $`n`$, after which that input cannot receive a new appointment. If still active, ask the final $`D`$ about the current marker. A negative answer settles the value even if the row is later canceled; a positive one permits waiting for its actual increase and repeating. Only finitely many increases occur. All final positive appointments give distinct winning inputs $`n`$ with $`f_{t_j}(n)=t_j`$ for $`0\le j\le n+1`$.

No $`u\ge w`$ array recursive (AR) over $`w`$ can c.e. trace $`f`$ with width $`n+1`$. Otherwise with $`U\in u`$ and such a uniformly $`U`$-c.e. trace $`T_n`$, return on $`\langle n,s\rangle`$ the first value enumerated into $`T_n`$ at least $`f_s(n)`$. This is total since $`W\le_T U`$ and $`f_s(n)\le f(n)`$ even on losing inputs. By the [relative array modulus criterion, Cai II.2.2–7](https://richardashore.github.io/theses/MingzhongCai_S.pdf#page=25) it is eventually bounded by $`m(\langle n,s\rangle)`$. At a sufficiently large winning $`n`$, the answers for $`s=t_j,\ 0\le j\le n`$ belong to the disjoint intervals $`[t_j,t_{j+1})`$, and the last answer for $`s=t_{n+1}`$ is at least $`t_{n+1}`$. That gives $`n+2`$ distinct elements of $`T_n`$, impossible. In particular $`d>w`$, by taking $`u=w`$ if $`f`$ were $`W`$-computable.

For $`u=w`$ or $`u`$ minimal over $`w`$, $`u`$ is AR over $`w`$ by [Cai, Corollary III.4.3](https://richardashore.github.io/theses/MingzhongCai_S.pdf#page=45) and relative c.e. splitting: a non-AR minimal degree would itself be c.e. over the base, which is impossible. Now $`d\vee u`$ is c.e. over $`u`$. If it were AR over $`u`$ it would be c.e. traceable there by the [c.e. equivalence used in the marker lemma](arithmetic-staircase.md). A fixed $`U`$-computable width can be changed to $`n+1`$ by tracing consecutive tuples with sufficiently large starting indices and patching an initial finite block. This contradicts the preceding paragraph. Thus every $`z\ge u,d`$ is ANR over $`u`$ and has no strong minimal cover there, by the [relative ANR cupping theorem, recalled by Cai, p. 34](https://richardashore.github.io/theses/MingzhongCai_S.pdf#page=46). This proves the low-step lemma.

## 2. An arithmetic cap cannot contain an AR imitation

Use the order test

```math
\operatorname{Small}(h):\quad
         \forall z\quad z\vee h\ \text{is not a minimal cover of }z .
```

This is the exact class $`\mathcal C_\omega`$ whose downward closure is the arithmetical degrees by [Jockusch–Shore, as stated by Shore, p. 2](https://richardashore.github.io/papers/pdf/defjump22.pdf#page=2). In particular each individual Small $`h`$ is below some finite jump, with no uniform bound asserted. It is **not** the test that $`h`$ itself is not a minimal cover. It is pure $`\Pi_2`$: for every $`z,t`$ require some $`r`$ with

```math
z\nleq t\ \lor\ h\nleq t\ \lor\ t\le z\ \lor\
 (z\le r\land h\le r\land t\nleq r)\ \lor\ z<r<t .
```

At the true join the fourth disjunct cannot hold; at a strict overestimate the actual join pays it. The halting degree $`K=0'`$ is Small, since $`z\vee K`$ is c.e. over $`z`$ and if strictly above it is not minimal by relative Sacks splitting.

Let $`E(h)`$ assert Small and the existence of a nonempty linearly ordered subset $`L\subseteq[0,h]`$ with no greatest member and with $`N(w,d)`$ for every strict pair $`w<d`$ in $`L`$. The syntax is supplied in §3.

Honest occupation at $`h=K`$ follows by starting at $`b_0=0`$ and choosing $`b_{j+1}`$ by the low-step lemma at $`b_j`$. Each $`b_j'=K`$, so each $`b_j\le K`$. Adjacent guards imply all the required guards by upward closure. This is an ordinary countable choice, not a uniform enumeration from $`K`$.

Conversely suppose $`E(h)`$ and $`h`$ is absolutely AR. Choose a strictly increasing sequence $`b_0<b_1<\cdots`$ in $`L`$. All its entries are absolutely AR. Also $`b_{j+1}`$ is AR over $`b_j`$: an absolute $`0'`$-weak-truth-table majorant still works over any smaller base by the uniform many-one reduction of $`0'`$ to that base's jump. By [the nonhigh auxiliary theorem](nonhigh-auxiliary.md), the test $`N(b_j,b_{j+1})`$ now forces

```math
b_{j+1}'\ge b_j'' .
```

Indeed otherwise the theorem supplies an actual $`u`$ minimal over $`b_j`$ with $`b_{j+1}\vee u`$ c.e. traceable over $`u`$, hence possessing the very relative strong minimal cover excluded by $`N`$. Inductively

```math
h'\ge b_j'\ge 0^{(j+1)}\qquad(j\in\mathbb N),
```

starting with $`b_0'\ge0'`$. But Small gives $`h\le 0^{(r)}`$ for some finite $`r`$; then $`h'\le 0^{(r+1)}`$, contradicting strict increase at $`j=r+1`$. Hence **every occupied cap is ANR**. No effective join at a limit ordinal is used.

## 3. The exact block direction

For the chain part of $`E(h)`$ apply the [bounded countable-table interface, §2](relative-activation-table.md) on the **actual principal** $`[0,h]`$, using both physical cut parameters equal to $`h`$. Here the table is simpler: in addition to the signed comparison table take one arbitrary signed unary predicate on its row names. Require it to respect order aliases and, on the numerical names, require the fixed first-order conditions

```math
\exists i\,L(i),\qquad
 \forall i,j\,[L(i)\land L(j)\Rightarrow (i\le j\lor j\le i)],\qquad
 \forall i\,[L(i)\Rightarrow \exists j(L(j)\land i<j)] .
```

The comparisons in this display are the **projected order**, not the order of numerical indices. The cited signed-subformula check pays these conditions with the existing leading packet and universal–existential audit. The chart is onto the actual cut, and arbitrary countable labels may be supplied on a true chart.

Only the $`N`$-clauses use external degrees. Universally open two positive labels, their proposed lifts and projected rows $`w,d`$, and arbitrary $`u,z,H`$. A malformed opening has a failed address sign or an existential discrepancy. In particular a proposed lift $`s=p\vee n_i`$ is checked by upper signs and universal leastness, and a proposed projection $`w`$ by $`w\le h,s`$ and $`\forall r[(r\le h\land r\le s)\Rightarrow r\le w]`$; failures need only one final order witness. On true openings with $`w<d`$ impose the quantifier-free disjunction in $`N`$ with final reply $`v`$. Positive labels are opened using their actual typed evidence. The true handles exist by the whole-principal interface. Hence all true marked pairs face their **ambient** tests. Conversely any such countable chain supplies the labels, and its true ambient replies suffice. The Small test joins the same universal–existential tail. Consequently $`E(h)`$ is a fixed pure $`\exists\forall\exists`$ formula. There is no infinite string of quantifiers and no demand for the numerical list to be computable from its cap.

## 4. Removing the support condition on the arithmetic compiler

For each arithmetic invariant $`R(\bar x)`$, invoke the [ANR-supported arithmetic-tuple compiler, §2](supported-compiler.md) on the arithmetic relation

```math
R(\bar x)\ \land\ \bigvee(\bar x,h)\text{ is ANR}.
```

The support promise holds by construction. Denote the resulting pure $`\Sigma_3`$ **negation** by $`S_R(\bar x,h)`$. Then, without any restriction on the tuple,

```math
\neg R(\bar x)
             \quad\Longleftrightarrow\quad
           \exists h\, [E(h)\land S_R(\bar x,h)].
```

If $`R`$ is false use $`h=K`$; if $`R`$ is true any occupied cap is ANR and its join with the tuple remains ANR. The right side is pure $`\Sigma_3`$ by merging independent packets and their tests, with $`h`$ in the first block. This gives the $`\Pi_3`$ sign of $`R`$; apply the identical construction to the arithmetic predicate $`\neg R`$ for the opposite sign. This includes zero tuples and nonarithmetical input degrees.

For example, the true jump graph and both jump comparisons now have both block signs on arbitrary inputs. Each arithmetically specified representative gives both signs for its degree equality, uniformly in the arithmetic specification. This does not assert that every real, or every degree, has an arithmetic singleton definition. Nor is the anchor test itself claimed to isolate $`K`$.

**Review record.** The independent gate reviewer checked §§1–2 of the 12,545-byte draft, the adversarial reviewer checked §§2–4, and the coordinator checked §§1–4 including the original Small statement and the true signed-chart and arithmetic signs. The mathematical text is unchanged.
