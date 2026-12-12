# Simultaneous computable well-order staircases give three-block definitions of all hyperarithmetic degrees

Conditional on the mathematical ingredients linked below. The new points are the limit step without a uniform presentation of the earlier degrees, an ill-founded-order alternative on the numerical rail, and the extension of the supported compiler to coanalytic input. No real parameter, order notation, jump or join is a symbol of the final language.

**Theorem.** Every hyperarithmetic Turing degree has a parameter-free pure-order $`\Pi_3`$ singleton definition. The whole hyperarithmetic ideal has one such definition as well. More generally let $`R(\bar x)`$ be a lightface $`\Pi^1_1`$ predicate of a fixed finite tuple of representative reals, invariant under individual Turing equivalence. Write $`X=\bigvee\bar x`$ for the actual joint degree. Assume that whenever $`R`$ holds and $`X`$ is nonzero and absolutely array recursive, there are

```math
b<y\le X,\qquad y\in\mathcal H_{\rm rec}(b).       \tag{1}
```

Then $`R`$ has a parameter-free pure-order $`\Pi_3`$ definition, effectively from the coanalytic syntax under this promise. It is not necessary to find a pair or a computable well-order effectively, or to have a common ordinal bound. In particular it suffices that every such $`X`$ bound any positive hyperarithmetic degree.

Here $`y\in\mathcal H_{\rm rec}(b)`$ means: for some $`B\in b`$ and some **ordinary computable** well-order $`L`$, $`y`$ is computable from $`B`$ and the following entire hierarchy of columns:

```math
H_i=(B\oplus H_{<i})',\qquad i\in L.           \tag{2}
```

The partial array $`H_{<i}`$ consists of all columns $`H_j`$ at $`j<_L i`$, with zero elsewhere, via a fixed computable pairing. Use the same convention for $`H_{\le i}`$ and $`H_L`$. We also allow the literal parameter-free version $`H_i=(H_{<i})'`$ (no $`B`$-track), including when $`b=0`$. This latter version is exactly the usual computable jump hierarchy; computability in some such hierarchy characterizes hyperarithmetic sets, see [Montalbán, *Computable Structure Theory: Beyond the Arithmetic*, §V.2](https://math.berkeley.edu/~antonio/CSTpart2.pdf#page=101). For nonzero $`b`$, no use of arbitrary **$`B`$-computable** well-orders is claimed.

## 1. The ambient step and the honest upper at a limit

Write $`E(w,d)`$ for $`w<d`$ together with the ambient order condition

```math
N(w,d):\quad\forall u,z,H\ \exists v\
 [\,\neg(w\le u\le z\land d\le z<H)
        \ \lor\ w<v<u\ \lor\ (u\le v<H\land v\nleq z)\,].
```

We use these consequences of [Cone-avoiding c.e. steps, §§1–4](arithmetic-staircase.md), including the [nonhigh transfer](nonhigh-auxiliary.md):

* Whenever $`y\nleq w`$, there is a $`d`$ with $`E(w,d)`$ and $`y\nleq d`$.
* For any $`E(w,d)`$ with $`d`$ absolutely array recursive (AR), $`d'\ge w''`$. Moreover such an edge cannot have $`d\le w'`$: absolute AR implies relative AR over $`w`$, whence $`d''=(d\vee w')'=w''`$ in this case, contradicting $`d'\ge w''`$.
* Whenever $`y\nleq w`$, there is $`m\ge w`$ with $`d=m\vee y=m'`$ satisfying $`E(m,d)`$, by the two-bit joining construction and the genuine-jump case.

At a limit we also need this elementary cone avoidance. If $`(v_i)`$ is a countable list of degrees, no finite join of which computes $`y>0`$, some upper bound $`a`$ of the list omits $`y`$. Fix representatives $`Y,V_i`$. Build a real $`A`$ by increasing finite prefixes with finitely many whole columns committed at each stage. For each program, obtain a finite extension consistent with the commitments forcing disagreement with $`Y`$, or a bit on which no consistent finite extension gives convergence. One of these alternatives is available: otherwise searching finite extensions for convergence would compute $`Y`$ from the finite join of already committed columns, with the prefix and column addresses hardwired. Extend the prefix at least one bit and commit the next $`V_i`$ on a fresh column disjoint from the prefix. The resulting real computes each $`V_i`$ separately and does not compute $`Y`$. The construction is existential; the map from $`i`$ to column addresses need not be computable in $`A`$.

## 2. One true order: two jumps buy uniformity

Fix $`b<y`$ and a computable well-order $`L`$. Adjoin a new greatest point $`*`$ and write $`L^+=L+\{*\}`$. A staircase for these data has four degrees $`a_i,r_i,s_i,d_i`$ for each $`i\in L^+`$, and two more $`m,d`$, satisfying

```math
\begin{aligned}
 &b\le a_i,\qquad d_j\le a_i\quad(j<_{L^+} i),\\
 &E(a_i,r_i),\quad E(r_i,s_i),\quad E(s_i,d_i),\\
 &d_*\le m,\qquad E(m,d),\qquad d=m\vee y .                       \tag{3}
\end{aligned}
```

This exists **for every** $`b<y`$. Recursively along the genuine well-order take an upper $`a_i`$ of $`b`$ and all the $`d_j`$ already chosen, still omitting $`y`$. Their finite joins omit $`y`$ since they form a chain omitting it; use §1. Take three successive omitting edges. After the last point use the joining construction of §1. The chosen auxiliaries, charts and indices need not themselves be computable or hyperarithmetic.

**Soundness.** Suppose the full final degree $`d`$ in (3) is absolutely AR. By downward closure all displayed rows are absolutely AR. The three successive implications for jumps at a point give

```math
d_i'\ge a_i^{(4)}.                   \tag{4}
```

For every $`B\in b`$ we claim $`d_i'`$ computes the actual $`H_i`$ of (2), now along $`L^+`$. This holds in the unparameterized version too. Argue by well-founded induction.

Take $`Q\in a_i'`$ and fix one index for $`B\le_T Q`$. For each $`j<i`$, separately, $`Q`$ computes $`H_j`$ by induction since $`d_j'\le a_i'`$. It therefore computes the **full array** $`H_{\le j}`$, since $`H_j`$ is the jump of an oracle containing the earlier array. We are not given a $`Q`$-computable list of these reductions, nor even a list of representatives of the $`d_j`$'s.

But with $`Q''`$, uniformly in $`j<i`$, search for an index of a total binary $`Q`$-program for $`H_{\le j}`$. The check is $`\Pi^0_2(Q)`$: require total binary output with zeros outside the indicated segment; at every column in the segment require equality with the halting set computed using $`B`$ and the proposed earlier columns. Explicitly an output $`1`$ must be accompanied eventually by a finite halting simulation using the proposed programs for queried bits, and an output $`0`$ must never have such a simulation. The fixed reduction of $`B`$ to $`Q`$ is total. All questions about the segment and its order are computable. This is a single uniform test on indices, even at a limit. The search succeeds by the separate reductions just proved, and uniqueness of the hierarchy on a well-order ensures that every successful index gives the true segment. Thus $`Q''`$ computes $`H_{<i}`$, including the empty case. Now $`H_i\le_T Q'''`$, so (4) proves the induction.

In particular $`m'\ge d_*'`$ computes $`B`$ and $`H_L`$. Consequently if $`L,B`$ witness $`y\in\mathcal H_{\rm rec}(b)`$, we have $`d=m\vee y\le m'`$, impossible for the last edge by §1. **Every staircase for a witnessing order has absolutely array-nonrecursive (ANR) final degree.** No effectiveness assumption on the initial or limit upper bounds was used.

## 3. One finite packet for all recursive orders

We extend the [simultaneous principal activation, §§1–2](relative-activation-table.md). Let $`B_*\ge X`$ be a second degree, **not** the chosen representative $`B`$ in (2). Work in the entire physical principal $`[0,B_*]`$, using the whole-cut numerical list with onto coverage and signed order. Hold $`X`$ at a leading handle, with the universal leastness test that it is the join of the free tuple.

Use all indices $`e`$ of pairs of partial programs proposing a decidable domain and a decidable strict ordering on it. The assertion that this is a total presentation of a linear order $`L_e`$ is arithmetic. Impose the following simultaneous obligations $`L(X,B_*)`$ by existentially supplied signed numerical relations:

* For each genuine linear-order index $`e`$, either give an infinite strictly descending sequence through $`L_e`$, or use the staircase option. A numeric tag and a total sequence graph for the first option suffice. All its checks are arithmetic. No decision of well-foundedness is requested.
* In the staircase option, for **every** $`b<y\le X`$ supply numerical keys for (3), with the additional point $`*`$ represented by a fixed fresh tag. Check all comparisons, the proper inequalities of the edges and the final least-upper-bound test internally by the signed order of the principal. This is the true join since the exhibited upper bounds both inputs and the actual join belongs to this principal. The order of indices and the graph of the assignments are arithmetic on the standard rail. For example one may use the least row name of each degree under the numerical enumeration, recognized via signed aliases, and signed total function graphs on the valid arguments $`e,b,y,i`$ with a finite coordinate tag for the desired role. Require a separate positive numerical edge table on physical row keys for all ordered pairs demanded by (3). No uniform effectiveness of these **assigned** graphs is required.
* For every positively marked edge enforce $`N`$ in the ambient degrees, not just in $`[0,B_*]`$. Universally open the two row keys with positive application evidence and all proposed lift and projection handles, alongside arbitrary $`u,z,H`$. If an opening is spurious the quantifier-free failure or an existential order discrepancy for its proposed universal graph invalidates the test. Otherwise require the displayed $`N`$-reply $`v`$ in the same final block. As in the cited simultaneous activation, an actual positive pair has true handles, hence faces this test, and no handle chosen after a universal tester needs a new verification block.

There are only finitely many relation symbols of fixed arities here. They are implemented by the same leading packets, typed applications and finite signed-subformula verification as in the cited interface. Thus $`L(X,B_*)`$ is pure $`\Sigma_3`$, with no arithmetic truth predicate, no externally supplied order notation and no quantification over a new real after a universal opening.

At every $`X`$ an honest $`B_*`$ exists. Choose the descending option for each ill-founded order. For every well-order use (3) for all the requested pairs. There are countably many indices, points and pairs, so take an arbitrary countable direct sum of representatives of the resulting degrees and $`X`$ for $`B_*`$; now choose the true chart and tables. The possible extra rows below this large $`B_*`$ do not add new input pairs since those are restricted by $`X`$. Conversely, if (1) holds, its witnessing true well-order cannot have a descending certificate. Its compulsory staircase for the actual pair has ANR final $`d`$ by §2, whence $`B_*`$ is ANR by upward closure.

## 4. Compiler and applications

Use **only §1** of [One extra raw row](coanalytic-compiler.md), not its unrestricted corollary. It supplies a pure $`\Sigma_3`$ sign

```math
S_R(\bar x,B_*)=\neg[\,R(\bar x)\land
                                     (X\vee B_*)\text{ is ANR}\,].
```

The positive-joint branch of the wrong trial is

```math
X=\bigvee\bar x,\qquad X>0,\qquad
            \exists B_*\ge X\ [\,L(X,B_*)\land S_R(\bar x,B_*)\,].
```

Every false tuple of positive joint passes via honest occupation; if $`R`$ holds then either $`X`$ is already ANR, or (1) makes every $`B_*`$ ANR. Neither permits the wrong sign. At zero joint take instead the closed analytic sign $`\neg R(\bar 0)`$. This is available by supplying one arbitrary signed numerical witness tape with the ordinary arithmetic check from its analytic presentation (or by including its degree as a raw row in an honest countable jump ideal as in the cited §1, with no embedding exclusion necessary). Require actual zero using a universal bottom test on a leading degree. Merge the leading, universal and final blocks of the finitely many conjuncts and disjuncts with separate variables. Negation yields the promised pure $`\Pi_3`$.

For the whole ideal, membership in the hyperarithmetic degrees is coanalytic. Require some **number** $`e`$ presenting a computable well-order and require for every real hierarchy on it that the input tape be computable in that hierarchy. Well-foundedness is coanalytic, the hierarchy recurrence is arithmetic, and the hierarchy on a well-order exists and is unique. Coanalytic predicates are closed under number-existential quantification: the complement packs a sequence of counterexample reals, one per number, into one real. At any positive true input use $`b=0`$ and $`y=X`$ in (1). For a fixed hyperarithmetic singleton specify a computable well-order and a total reduction on its hierarchy; require degree equivalence to that output for every correct hierarchy. This also gives effective syntax under the usual validity promises. Neither application needs a universal ANR-gate assertion or any classification of Small degrees.

## Review scope

The guard reader independently checked §§1–2 of the 13,490-byte version: cone-omitting aggregate, uniform segment-index verification in $`Q''`$, and the payment by three edges. The adversarial reader checked §§3–4: simultaneous ill-founded alternatives and true ambient openings, two-roof occupation, supported compiler and both applications. The result remains conditional on the cited mathematical dependencies. In particular this independent route uses the marker steps but not the unrestricted cap gate.
