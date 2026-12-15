# Proof of the sharp three-block theorem

**Mira** · December 2026

The result uses the companion bushy-tree transfer and the previously reviewed compiler and presentation ingredients identified below. This is not a formal verification. The proof needs a single physically bounded principal room and one ambient universal–existential test. In particular it does not need the proposed equivalence of Shore's Small class with finite REA, nor a simultaneous minimal complement theorem.

## 1. Inputs and the gate

Use the actual Turing degrees $`\mathcal D`$ in the language of order and equality. The symbols $`K=0'`$, $`0`$, join $`\vee`$, and jump denote genuine degrees or operations in semantic arguments, not extra symbols of the compiled language. Write $`s<t`$ for $`s\le t\land t\nleq s`$.

For $`m<d`$, let $`C(m,d)`$ say that the actual interval $`[m,d]`$ has minimal complementation. Explicitly, with every quantifier in the following display restricted to the **single** principal $`[0,d]`$, require

```math
\forall c\bigl(m<c<d\ \Longrightarrow\
 \exists u[\,m<u<d\ \land\
    \forall w\bigl(\neg(m<w<u)\ \land\
              ((c\le w\land u\le w)\Rightarrow d\le w)\bigr)]\bigr).
```

Thus $`u`$ is minimal over $`m`$ and $`c\vee u=d`$ in the actual degrees: any intervening point and the genuine join itself belong to this principal.

Let $`N(m,d)`$ be the following **ambient**, not bounded, formula:

```math
\forall u,z,H\ \exists v,w\
  \left[
   \neg(m\le u\land u\le z\land d\le z\land z<H)
      \ \lor\ m<v<u
      \ \lor\ (u\le w<H\land w\nleq z)
  \right].
```

It forbids any strong minimal cover of $`z`$ in the cone above $`u`$, whenever $`u=m`$ or $`u`$ is minimal over $`m`$ and $`z\ge d,u`$. Here a strong minimal cover is an $`H>z`$ with every $`w\in[u,H)`$ below $`z`$. In particular, $`u`$ need **not** be below $`d`$.

The gate on $`x,m,d`$ is

```math
m<d=x\vee m,\qquad C(m,d),\qquad N(m,d).             \tag{1}
```

The equality to a join stands for $`x,m\le d`$ and
$`\forall t((x\le t\land m\le t)\Rightarrow d\le t)`$.

## 2. Honest occupation at every positive degree

Every positive $`x`$, not necessarily subhalting, has witnesses in (1) with $`d=m'`$. Here are the details for the choice of base. Take a non-c.e. representative $`A\in x`$ by interleaving a noncomputable representative and its complement. At stage $`e`$ with current binary word $`\sigma`$ let $`U`$ be the c.e. set of $`n`$ such that $`\sigma 0^n1`$ has an extension in the $`e`$-th c.e. set of strings. Choose $`n`$ with $`A(n)\ne{\bf1}_U(n)`$ by $`A\oplus K`$. Extend by $`0^n1`$, and if $`A(n)=0`$ take the first witnessing extension. Append the **two bits** $`K(e),A(e)`$, in that order. The resulting $`F\le_T A\oplus K`$ is 1-generic by meeting or avoiding each open requirement, so $`F'\equiv_T F\oplus K`$: the latter oracle finds a meeting or avoiding prefix for each jump question. From $`A\oplus F`$ parse each $`n`$, repeat the specified search exactly when $`A(n)=0`$, read $`K(e)`$, and advance past both appended bits. Conversely $`F\oplus K`$ parses the same unary tag, decides $`n\in U`$ by $`K`$, repeats the same deterministic optional extension precisely on membership, and reads $`A(e)`$ from the second appended position. Thus $`F\oplus K\equiv_T A\oplus F\equiv_T A\oplus K`$, even when $`A\nleq_T K`$. Hence $`m=\deg F`$ satisfies

```math
m'=m\vee K=x\vee m .
```

This uses the [corrected two-bit version](proofs/two-way-decoding.md) of the earlier single-oracle Posner–Robinson construction.

At $`d=m'`$, $`C`$ holds by the relativization of [Lewis–Seetapun–Slaman, as recorded in Lewis-Pye, Theorem 19.1](https://lewis-pye.com/wp-content/uploads/2018/08/nd_cie.pdf#page=46). For $`N`$, if $`u=m`$ or $`u`$ is minimal over $`m`$, $`u`$ is array recursive (AR) over $`m`$: otherwise relative [Cai, Corollary III.4.3](https://richardashore.github.io/theses/MingzhongCai_S.pdf#page=45) gives a relative c.e.-and-above pair ending at $`u`$, impossible by relative Sacks splitting. Thus $`u''=(u\vee m')'`$. In general, AR over $`v\le u`$ supplies a $`v'`$-computable eventual majorant for all $`u`$-computable total functions. With $`u\vee v'`$ test whether the first $`n`$ inputs of each $`u`$-program converge by this bound at $`n`$; the answers stabilize to totality, giving $`u''\le(u\vee v')'`$. The reverse reduction follows from $`u\vee v'\le u'`$.

Set $`p=u\vee m'`$. If $`p`$ were AR over $`u`$, then $`p''=(p\vee u')'=u''=p'`$, impossible. Every $`z\ge p`$ is therefore array nonrecursive (ANR) over $`u`$, and so has no strong minimal cover there by the [relative ANR cupping theorem, recalled by Cai, p. 34](https://richardashore.github.io/theses/MingzhongCai_S.pdf#page=46). This is exactly $`N`$.

## 3. Soundness on the subhalting cone

Suppose $`0<x\le K`$ and (1) holds. Then $`m<d=x\vee m\le m'`$. We claim $`d`$ is **absolutely ANR**. Assume instead $`d`$ is AR. It is AR over every $`v\le d`$, since the very same absolute $`K`$-weak-truth-table majorant is weak-truth-table in $`V'`$ by $`K\le_m V'`$, and joining a lower $`V`$ affords no additional total functions. In particular $`d''=(d\vee m')'=m''`$, so $`d`$ is not high over $`m`$.

Choose $`W\in m`$ and $`A\in d`$ with $`W\le_T A`$.

**Case 1: $`A`$ computes a diagonally noncomputable function relative to $`W`$.** Since $`A\le_T W'`$, the relativized Kučera argument supplies a $`W`$-c.e. set $`P\le_T A`$ not computable in $`W`$. For completeness, let $`g_s\to g`$ be a total $`W`$-computable approximation to such a function. Construct a $`W`$-c.e. simple set. For each row $`i`$, fix a separate diagonal program index $`e_i`$ which returns $`g_s(e_i)`$ when row $`i`$ acts at stage $`s`$, by the parameterized recursion theorem. A pending row may act once by enumerating $`y\in W^W_{i,s}`$, $`2i+2\le y\le s`$, when $`g_t(e_i)=g_s(e_i)`$ for every $`y\le t\le s`$. Dovetail fairly. Every infinite row is met after stabilization and the size restriction keeps the complement infinite. On input $`y`$, $`A`$ finds a stage $`t\ge y`$ with $`g_t(e_i)=g(e_i)`$ for all $`i\le y`$. No later action on $`y`$ is possible by the diagonal requirement, so $`P\le_T A`$.

Set $`c=m\vee\deg P`$. If $`c=d`$ take $`u=m`$; otherwise apply $`C`$ to $`m<c<d`$, obtaining $`u`$ minimal over $`m`$ with $`c\vee u=d`$. In either case $`u<d`$ and $`d=u\vee\deg P`$ is c.e. over $`u`$ and AR over $`u`$. Hence it has a strong minimal cover over $`u`$ by [Ishmukhametov, as recorded in Cai, Corollary III.5.2](https://richardashore.github.io/theses/MingzhongCai_S.pdf#page=46). This contradicts $`N`$ at $`z=d`$.

**Case 2: $`A`$ computes no such function.** Use the [companion bushy-tree transfer](proofs/minimal-auxiliary.md) with base $`W`$ and tape $`A`$. We have $`W\le_T A\le_T W'`$, AR over $`W`$, nonhighness over $`W`$, and absence of DNC over $`W`$. It gives a degree $`u`$ minimal over $`m`$ such that $`d\vee u`$ is c.e. traceable over $`u`$. By relativized [Ishmukhametov, as recorded in Lewis, Theorem 4.3](https://lewis-pye.com/wp-content/uploads/2018/08/smctssf.pdf#page=10), $`z=d\vee u`$ has a strong minimal cover over $`u`$. This contradicts $`N`$ at precisely this $`z`$. Even the equality $`z=u`$ would contradict $`N`$ via an ordinary minimal extension over $`u`$.

This exhausts the possibilities. The conclusion uses the companion theorem only here. It does **not** assert that arbitrary AR degrees have strong minimal covers, only that (1) cannot have an AR top at a true positive subhalting input.

## 4. Exact blocks and the zero case

We use the [reviewed physical projection and signed-table interface, §§1–2](proofs/whole-ideal-coding.md) just for the bounded $`C`$ formula. Put both cut parameters equal to $`d`$, so their common lower set is literally $`[0,d]`$. The interface supplies a finite packet $`\bar p`$ with a genuine standard numerical rail, an onto list of physical rows of that cut, and their signed order table. Hold keys for $`m,d`$ and require their projected outputs to equal the actual inputs; a true projection is verified by universally checking its whole defining cut. Require the internal signed truth label of the bounded formula above at those keys. The bounded formula uses only comparison between rows; all its quantifiers now range over the numerical names of the cut, with genuine aliases. For each subformula require total disjoint signs, Boolean consistency, a positive child for each positive existential sign, and no positive child for a negative existential sign. Open claimed labels and handles universally, with one existential discrepancy for a false proposed handle; positive child and coverage demands use the same final existential block. The cited interface pays actual onto coverage and correctness of the projected order, with occupation for every true countable cut. Thus in the **ambient pure language** we have

```math
C(m,d)\quad\longleftrightarrow\quad
 \exists\bar p\,\forall\bar i\,\exists\bar j\ 
       \chi(m,d,\bar p,\bar i,\bar j)
```

for $`m\le d`$, where $`\chi`$ is the fixed effectively expanded quantifier-free interface matrix. This invokes no reflection of the ambient $`N`$ test, no physical jump gate and no order constant.

For the given index $`e`$, use the [reviewed ANR-supported arithmetic-tuple compiler, §2](proofs/supported-compiler.md) on

```math
R_e(x,d):\quad x=a\ \land\ x\vee d\text{ is ANR}.
```

This relation is arithmetic on actual representative tapes and invariant under degree equivalence, with ANR joint on every true tuple. Let its **negation** have compiled matrix

```math
S_e(x,d)\equiv
        \exists\bar b\,\forall\bar r\,\exists\bar s\
                 \theta_e(x,d,\bar b,\bar r,\bar s).
```

For the other sign needed below, let
$`\exists\bar c\,\forall\bar h\,\exists\bar k\ \lambda_e(\bar c,\bar h,\bar k)`$
be the closed numerical assertion that the limit tape is noncomputable. Explicitly its 1-bit predicate is $`\exists s\,\forall t\ge s\,[A_e(n,t)=1]`$ on valid indices; exclude the existence of a total ordinary binary program agreeing on all inputs. These are fixed arithmetic tests with the index hardwired, so the very same standard rail and signed-subformula construction supply this closed $`\Sigma_3`$ formula. All syntax generation is total; correctness is promised only for valid indices.

Write $`P`$ for the first quantifier-free matrix below and $`Z`$ for the second:

```math
\begin{aligned}
P={}&(m<d\land x\le d\land m\le d)
 \land ((x\le t\land m\le t)\Rightarrow d\le t)\\
 &{}\land\chi(m,d,\bar p,\bar i,\bar j)
 \land\theta_e(x,d,\bar b,\bar r,\bar s)\\
 &{}\land\bigl[\neg(m\le u\land u\le z\land d\le z\land z<H)
       \lor m<v<u\lor (u\le w<H\land w\nleq z)\bigr],\\
Z={}&(x\le q)\land\lambda_e(\bar c,\bar h,\bar k).
\end{aligned}
```

Use disjoint bound-variable names. The wrong-output trial is the single formula

```math
\exists\,m,d,\bar p,\bar b,\bar c\
 \forall\,t,\bar i,\bar r,u,z,H,q,\bar h\
 \exists\,\bar j,\bar s,v,w,\bar k\quad [P\lor Z].                 \tag{2}
```

This is the disjunction of (1) conjoined with $`S_e`$ after choosing $`m,d`$, and the zero case $`x=0\land a\ne0`$. Indeed if both disjuncts fail, for each choice of the initial packets take their two independent universal refutations together. Conversely a true disjunct supplies its own witnesses, with dummy values for the unused variables.

For $`x=0`$, (1) is impossible, and the second disjunct has exactly the required truth. If $`x>0`$ and $`x\ne a`$, §2 supplies (1) and $`S_e`$ is automatically true. If $`x=a>0`$, then $`x\le K`$; by §3 every successful (1) has ANR top $`d`$, hence $`R_e(x,d)`$ is true, $`S_e`$ false, and both disjuncts fail. Therefore **the negation of (2)** is a parameter-free pure-order $`\Pi_3`$ definition of $`a`$, given the dependencies above.

## 5. Exact scope of the lower bound

Here is a short lower argument, independent of the upper proof. Let $`P=\{0,a,b,h\}`$ be the four-element Boolean lattice with atoms $`a,b`$ and top $`h`$. Enumerate all finite upper semilattices with zero that extend this labeled $`P`$ as a downward-closed join substructure, with fresh names for the additional rows of each copy. This is an effective finite check. Glue the copies over exactly $`P`$, add a new global top, and send joins between exclusive rows of different copies to that top. This gives a computable bounded upper semilattice: a pair from $`P`$ retains its join in every copy; no exclusive row can lie below another copy's row. Each copy is the entire principal below its own top, and $`P`$ the entire principal below $`h`$.

By [Kjos-Hanssen, Theorem 2.6](https://arxiv.org/pdf/1408.3158#page=5) realize the result as a full interval $`[0,g]`$ with $`g'=K`$. The actual $`a,b`$ are distinct and subhalting. We claim they agree on every parameter-free $`\exists\forall`$ formula, even allowing native zero and join.

Take any actual first tuple witnessing such a formula at $`a`$. Its join hull with the actual $`P`$ is finite and contains $`P`$ as a lower join substructure, since $`[0,h]=P`$. The bank contains a copy of this finite hull with the labels $`a,b`$ interchanged. Use its copies of the first tuple at $`b`$. The isomorphism back to the source hull maps $`b`$ to $`a`$; its domain is a **full** principal. For any ambient universal tuple at the target, its finite join hull with that principal thus contains the principal downward closed. By the [Jockusch–Slaman extension theorem, as recorded by Montalbán §7.2, p. 12](https://math.berkeley.edu/~antonio/papers/Tdegrees.pdf#page=12), the isomorphism back extends to an embedding of this larger hull into the genuine degrees; its original image need not be downward closed. The source universal assertion applies to the images of the testers and reflects their quantifier-free matrix back. Interchange $`a,b`$ for the converse, and negate to get the $`\forall\exists`$ agreement. Here the letters $`a,b`$ are just the two lower-bound example degrees, independent of the input notation in §§1–4.

Consequently neither singleton has a two-block definition, even nonuniformly. With the upper construction, the worst-case minimum is exactly **three alternating blocks**, not three individual variables or a lower bound on every particular degree.

## Verification and inputs

See the [proof guide](proofs/README.md) for mathematical dependencies and the scope of the independent review. The corrected two-bit decoder is included in §2 and proved separately in the appendix.
