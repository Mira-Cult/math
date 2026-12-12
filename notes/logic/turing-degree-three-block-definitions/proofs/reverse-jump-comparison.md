# The relative jump comparison

This proof excerpt supplies the numbered construction used in the three-block argument. Section numbers are retained so the proof references stay exact.

## 1. A relative activation

Write $`K=0'`$. All statements concern the genuine Turing degrees. Arithmetic relations on degrees mean ordinary arithmetic predicates of representative tapes invariant under replacing each tape by a Turing-equivalent one. Blocks here are finite alternating blocks of degree quantifiers; no jump, zero, join or degree constant belongs to the final language.

Use $`C(m,d),N(m,d)`$ from [the bounded complementation gate, §§1–4](../proof.md). For $`m<d`$, the first asks that every strict interior point of $`[m,d]`$ have a complement there minimal over $`m`$. The second forbids a strong minimal cover of any $`z\ge u,d`$ in the cone over $`u`$, whenever $`u=m`$ or $`u`$ is minimal over $`m`$. Use the following actual predicate:

```math
P(b,x,m,d):\quad b\le m<d,\quad d=m\vee x,\quad C(m,d),\quad N(m,d).
```

It has pure $`\Sigma_3`$ syntax: $`C`$ has the signed bounded-interval certificate, $`N`$ is ambient $`\Pi_2`$, and the least-upper-bound test is universal. Its two properties are:

1. At every $`x\nleq b`$ it is occupied, with some $`d=m'`$.
2. If $`x\le b'`$, **every** occupation has an absolutely array nonrecursive (ANR) $`d`$.

For the first, take $`B\in b`$ and choose $`A\in x`$ not c.e. in $`B`$, by interleaving a representative and its complement. Apply the [two-bit corrected joining construction](two-way-decoding.md) relative to $`B`$. For clarity, at stage $`e`$ with current word $`\sigma`$, let $`U`$ be the $`B`$-c.e. set of $`n`$ such that $`\sigma0^n1`$ has an extension in the $`e`$-th $`B`$-c.e. set of strings. Choose the first $`n`$ with $`A(n)\ne{\bf1}_U(n)`$. Append $`0^n1`$, take the first witnessing extension exactly when $`A(n)=0`$, then append **both** $`B'(e),A(e)`$. The resulting $`F\le_T A\oplus B'`$ is 1-generic over $`B`$, so for $`m=\deg(B\oplus F)`$ we have $`m'=m\vee b'`$: meeting or avoiding each $`B`$-c.e. convergence set can be recognized with $`F\oplus B'`$. From $`A\oplus B\oplus F`$ one parses each tag and repeats the optional search using $`A(n)`$, reading the first appended bit. Conversely $`B'\oplus F`$ decides the optional search by $`n\in U`$, reading the second bit. Thus $`m'=m\vee x`$. At this genuine jump the cited gate proof gives $`C,N`$.

For the second, any occupation has $`m<d=m\vee x\le m'`$. In §3 of the cited proof the **only** use of the absolute subhalting input bound is this last inequality. To spell out the substitution: if $`d`$ were absolutely array recursive (AR), it would be AR over every $`u\le d`$. In particular it is nonhigh over $`m`$ since $`d\le m'`$ and $`d''=(d\vee m')'=m''`$. If $`d`$ computes a diagonally noncomputable function relative to $`m`$, the relative subhalting argument there supplies $`m<c\le d`$ c.e. over $`m`$. Use $`u=m`$ if $`c=d`$, otherwise use $`C`$ to complement $`c`$ by $`u`$ minimal over $`m`$. Then $`d`$ is c.e. and AR over $`u`$, contradicting $`N`$ by its relative strong minimal cover. In the other case the [companion auxiliary theorem](minimal-auxiliary.md) gives $`u`$ minimal over $`m`$ with $`d\vee u`$ c.e. traceable over $`u`$, again contradicting $`N`$. No relativization of the absolute arithmetic compiler, and no assertion that an arbitrary degree AR over one oracle is absolutely AR, is involved.

## 2. Reverse comparison and finite lists

Use the [ANR-supported arithmetic-tuple theorem, §2](supported-compiler.md). For every arithmetic relation $`R(\bar a)`$ and each fixed number of extra inputs $`\bar d`$, it supplies a pure $`\Sigma_3`$ formula for

```math
S_R(\bar a,\bar d):=\neg\bigl(R(\bar a)\ \land\
                 \bigvee(\bar a,\bar d)\text{ is ANR}\bigr).
```

The relation inside the negation is arithmetic and has the required true support. The notation includes $`\bar d`$ empty. ANR is upward closed, by the definition using domination of total functions.

For $`R(b,x)`$ the arithmetic relation $`x\le b'`$, its negation is exactly

```math
x\nleq b\quad\land\quad
          \exists m,d\,[P(b,x,m,d)\land S_R((b,x),d)].
```

In fact $`x\le b`$ already implies $`R`$. At any false input there is an occupation and $`S_R`$ holds independently of its top. At a true input every occupation has ANR top so $`S_R`$ fails. This is a pure $`\Sigma_3`$ formula, as required for the opposite sign. The same argument with $`x\le b`$ as an extra **disjunct** of the wrong trial handles every arithmetic $`R`$ supported on $`x\nleq b,\ x\le b'`$, with arbitrarily many other free coordinates.

**Finite-list theorem.** Suppose a fixed finite family of pure $`\Sigma_3`$ predicates $`T_i(\bar a,\bar b,\bar x)`$ nominates nonempty finite lists $`(b_j,x_j)_{j<k_i}`$; the lengths are fixed by syntax. Require $`x_j\nleq b_j`$ for each nominated pair. Assume that “there is no nomination” also has a pure $`\Sigma_3`$ expression $`D(\bar a)`$. Suppose only that at every true tuple of $`R`$ whose joint is AR,

* a nomination exists, and
* **each** nomination includes **at least one** pair with $`x_j\le b_j'`$.

Then $`R`$ has a pure $`\Pi_3`$ definition. A wrong trial is

```math
\begin{split}
 &(D(\bar a)\land S_R(\bar a,\varnothing))\\
 {}\lor{}&
 \bigvee_i\exists \bar b,\bar x,\bar m,\bar d\,
 \left[T_i(\bar a,\bar b,\bar x)\land
       \bigwedge_{j<k_i}P(b_j,x_j,m_j,d_j)\land S_R(\bar a,\bar d)\right].
\end{split}
```

Every false tuple passes: if nominated, activate **all** the pairs independently, without guessing which would be useful at true tuples. At a true tuple with ANR joint every $`S_R`$ fails. At a true AR tuple the first line is impossible, and the second has at least one ANR top in any full activation, again excluding $`S_R`$. Independent packet variables and separate universal tests combine the finite disjunctions and conjunctions in one $`\exists\forall\exists`$ prefix. This is effective from the indicated syntax; no test of the semantic support promises is needed.

When a nomination is $`\Sigma_2`$, its nonexistence is $`\Pi_2`$, which suffices. For nominations first-order internal to a single genuine principal specified by an input, both nomination and nonexistence can instead be certified by signed bounded tables as in the gate proof, using the corresponding first-order existential closure for the latter's negation. In particular, on any family of degrees $`h`$ with between one and $`k`$ minimal nonzero degrees below or equal to $`h`$, **at least one** subhalting, every arithmetic invariant relation supported on that family is pure $`\Pi_3`$. List all such minima with base zero and use the bounded first-order assertion that they exhaust the minima. Zero is just the minimum of the principal. There is no need to identify which minimum is small. The argument does not license an unbounded list of simultaneous activations.
