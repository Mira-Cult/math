# A minimal auxiliary makes the whole array-recursive non-DNC join relatively c.e. traceable

We use the condition and splitting theorem in §§2–4 of [Bounded coordinate deletion](bushy-tree-splitting.md), abbreviated **BD**. The key extra step is a computable choice of instructions for an entire sequence of finite convergence tests. It lets us meet domination requirements at a stronger oracle without changing the working base of the minimality construction.

**Theorem.** Suppose $`W\le_T A\le_T W'`$, $`A`$ is array recursive over $`W`$, and $`A`$ computes no diagonally noncomputable function relative to $`W`$. Then there is a single $`U`$ such that:

1. $`\deg U`$ is minimal over $`\deg W`$, and $`U\nleq_T A`$;
2. $`A\oplus U`$ is hyperimmune-free over $`A`$;
3. $`A\oplus U`$ is c.e. traceable over $`U`$. In fact the same computable bound $`(n+2)^2`$ works for every total numerical function computed by this join.

Consequently the degree of the join has a strong minimal cover **in the cone above $`U`$**. No claim about an absolute strong minimal cover of the join is made. In particular, (3) does not follow here just by citing the degree bounds in (1)–(2); we keep a specific finite list of $`A`$-prefixes at the same $`U`$.

## 1. A computable instruction real

Write $`m_W(n)`$ for the least $`s\ge n`$ by which the standard increasing $`W`$-enumeration of $`W'`$ is correct on the first $`n`$ bits. Array recursiveness means every total $`f\le_T A`$ is eventually bounded by $`m_W`$; see [Cai, Definitions II.2.2, II.2.5 and Corollary II.2.7](https://richardashore.github.io/theses/MingzhongCai_S.pdf#page=25).

First, no total $`F\le_T A`$ eventually dominates all total $`W`$-computable functions. Indeed, the totality problem for $`A`$-programs is limit computable in $`W'`$: test at $`n`$ whether all computations on inputs $`0,\ldots,n`$ halt within $`m_W(n)`$ steps, using $`A\le_T W'`$. A total program's maximum runtime on these inputs is $`A`$-computable, and a partial program eventually always fails the test. Hence $`A''\le_T W''`$ by the limit lemma and completeness of totality. A dominant $`F`$ as above would, by the same test with bound $`F(n)`$ on $`W`$-programs, give $`W''\le_T A'`$, contradicting $`W'''\nleq_T W''`$.

We need the following relative form of the non-engulfing argument of [Brendle, Brooke-Taylor, Ng and Nies, Theorem 3, after Rupprecht](https://www.cs.auckland.ac.nz/~nies/papersnew/BrendleBrookeNgNies_Cichon_recursion_theory.pdf#page=10):

> For each uniformly $`A`$-c.e. sequence of dense open subsets $`O_i`$ of Cantor space, there is a **$`W`$-computable** real $`Z`$ lying in every $`O_i`$.

Here is the argument. For every total $`f\le_T A`$ there are infinitely many $`m`$ with $`\Phi_m^W(m)\downarrow=f(m)`$, since otherwise one could hardwire finitely many corrections to make $`f`$ diagonally noncomputable over $`W`$. Using $`A`$, find such an $`m\ge n`$ and let $`Q(n)`$ bound its verified diagonal runtime. Take an increasing $`W`$-computable $`R`$ with $`R(n)>Q(n)`$ infinitely often, by non-domination. The $`W`$-computable function simulating $`\Phi_m^W(m)`$ for $`R(m)`$ steps (default zero) agrees with $`f`$ infinitely often.

For every $`m`$, compute in $`A`$ a binary word $`\sigma_m`$ with

```math
[\tau\sigma_m]\subseteq\bigcap_{i\le m}O_i
                   \qquad(\tau\in 2^m).
```

Successively extend one suffix for finitely many pairs $`(\tau,i)`$, using density and positive open evidence. Let $`q`$ be strictly increasing, $`W`$-computable, with $`q(m)>m`$ always and $`q(m)>m+|\sigma_m|`$ infinitely often. Put $`a_0=0,\ a_{j+1}=q(a_j)`$. There are unboundedly many $`j`$ admitting a pair $`(m,\sigma_m)`$ with

```math
a_j\le m<a_{j+1},\qquad m+|\sigma_m|<a_{j+2}.
```

Indeed take any of the infinitely many successes at $`m`$, and use $`q(m)\le q(a_{j+1})`$.

At each $`n`$, compute in $`A`$ a list of $`3n+1`$ such pairs with indices $`j\ge n`$ at pairwise distance at least two. Use the preceding agreement result to get a $`W`$-computable predictor for the coded lists, correct infinitely often. At step $`n`$ discard a malformed prediction (checking only list format, lengths, locations and separation, not the truth of the words). Otherwise select one predicted pair with support $`[a_j,a_{j+2})`$ disjoint from all previously selected supports. Each of at most $`n`$ previous supports rules out at most three possible indices, so one is available. Place its predicted word at position $`m`$; fill all unused bits with zero. The resulting $`Z`$ is $`W`$-computable since nothing at steps $`n>k`$ can change bit $`k`$. Infinitely many selected words are true $`\sigma_m`$'s at unbounded locations; these put $`Z`$ in every $`O_i`$. The real need not be chosen uniformly in indices for the family.

## 2. The common underlying tree and the recorded events

Use the finite alphabets and costs of BD §5, with **every** event required to carry the true prefix, not just the unrecognizable last event. In $`W`$-computable stage order list all events $`(n,s)`$, $`n\ge2`$, where $`s=n`$ or $`s>n`$ is a stage when $`W'`$ changes below $`n`$ in its increasing enumeration. Break ties effectively. Each row has at most $`n+1`$ events; its last stage is exactly $`m_W(n)`$. The row number $`n`$ thus tends to infinity in event order, without any effective tail bound being needed.

At physical level $`t`$ for event $`(n,s)`$, the alphabet $`D_t`$ consists of all sets of at most $`n`$ binary words of length $`s`$. For $`L\subseteq D_t`$ use cost

```math
c_t(L)=\min\{|P|:P\subseteq 2^s,\ \forall R\in L\ (P\nsubseteq R)\}.
```

The full cost is $`n+1`$; monotonicity and subadditivity follow by taking unions of witnesses, and a singleton costs one. On the full tree let $`p(t)=n+1,\ g(t)=2`$, and forbid every string displaying a set omitting $`A\upharpoonright s`$ at any event it has reached. This is $`A`$-decidable, upward and $`2`$-small: in a finite tree with successor cost at least two, one can always continue with a set containing a prescribed single word.

We use BD conditions with $`B`$ required $`A`$-c.e. In detail, $`S`$ is an above-stem $`W`$-c.e. tree with each nonterminal node enumerating all its children at once; successor cost is at least $`p`$ there. The forbidden upward subset $`B`$ contains all terminals and is $`g`$-small over the stem. Here $`p>g\ge2`$ from the stem on, $`p/g\to\infty`$, and both thresholds are $`W`$-computable. A set is $`g`$-big if it contains all leaves of a finite tree above the specified root with successor cost at least $`g`$ at every nonleaf; small means not big. Close $`B`$ under roots of such witnesses within $`S`$ and their extensions as in BD §2. This preserves $`A`$-enumerability. Then $`T=S\setminus B`$ is pruned, and $`B`$ is $`g`$-small at every viable node, meaning every node in $`T`$. BD §§2–4 supply extensions deciding each minimality requirement over $`W`$ while preserving these conventions, in particular $`A`$-enumerability of the prohibitions. No oracle for $`T`$ is used by the resulting $`W`$-decoders.

## 3. Hyperimmune-freeness at the stronger oracle

Given a condition, handle a numerical functional $`\Psi^{A\oplus G}`$, where $`G`$ will be the path. As in BD take $`b=\lfloor\sqrt{pg}\rfloor`$ and trim to a viable stem where throughout the tail $`p>100b,\ b>100g`$. For input $`n`$ put

```math
C_n=\{\tau\in S:\Psi^{A\oplus\tau}(n)\downarrow\},
```

with positive evidence using no path entries beyond $`\tau`$. These sets are uniformly $`A`$-c.e. and upward within $`S`$.

If some $`C_n`$ is $`12b`$-small above a viable $`\rho`$, restrict to $`\rho`$, forbid $`B\cup C_n`$ and close at threshold $`13b`$. This is a condition by subadditivity of smallness and forces partiality. Otherwise $`C_n\cap T`$ is $`11b`$-big over every viable node for every $`n`$: subtract $`B`$, which costs at most $`g\le b`$ in the smallness inequality.

In this latter case allocate disjoint finite bit blocks of a Cantor real $`Z`$ to **all** possible finite nodes $`\tau`$, in $`W`$-computable order, each block coding an arbitrary subset of the next alphabet $`D_{|\tau|}`$ by its characteristic string. Construct the selected tree $`S_Z`$ from the current stem. When $`S`$ enumerates a node's whole successor list, keep exactly the indicated subset if it is a subset of that list of cost at least $`b(|\tau|)`$; otherwise keep the whole list. A terminal never enumerates a list. Thus $`S_Z`$ is $`W\oplus Z`$-c.e. with all-at-once children, cost at least $`b`$ at nonterminals, and all terminals inherited from $`S`$.

Let $`O_n`$ consist of instruction reals admitting the following finite certificate. Starting at the current stem, expand selected child lists in full at each internal node, with positive evidence for the corresponding list in $`S`$. At each leaf present either positive evidence for $`B`$, or a computation witnessing $`C_n`$ with its numerical value. These are uniformly $`A`$-c.e. open sets of instructions, since any finite certificate uses finitely many bits of $`Z`$ and only positive enumeration or computation facts.

They are dense. Given finitely many prescribed bits, choose a depth strictly beyond every node with any of its block prescribed, and beyond the stem. Fill earlier blocks consistently. Expand down to that depth, stopping at nodes in $`B`$; this finite expansion exists since every other node has a list. There is no demand for an effective test deciding when to stop. At each viable frontier node graft a finite $`b`$-bushy witness for $`C_n\cap T`$, available by the preceding bigness. Its internal nodes have completely free blocks, and we can prescribe precisely its child sets, independently across the disjoint subtrees. The resulting finite tree and its positive leaf evidence certify membership under a finite extension of the prescribed bits.

By §1 choose one $`W`$-computable $`Z`$ in all these open sets. Now $`S_Z`$ is $`W`$-c.e. with the required presentation. Retain $`B\cap S_Z`$ at threshold $`g`$ (closing again if desired); smallness persists under restriction, all terminals are covered, and $`b/g\to\infty`$. With oracle $`A`$ we can compute $`W`$ and this fixed $`Z`$. On input $`n`$, find the first bar certificate for $`Z`$ and return the maximum of its recorded output values, including zero by default. This gives a total $`A`$-computable bound. Every surviving path in the selected tree passes through a leaf of the certificate, and that leaf cannot be in $`B`$. Hence its computation is bounded as required. Subsequent extensions preserve this fact.

Interleave these steps for all $`\Psi`$ with BD's steps for every binary $`W`$-oracle functional. Extend stems strictly and also avoid the countably many $`A`$-computable paths, one at a time: after closure each viable node has viable successor cost at least $`p-g+1\ge2`$ for the current thresholds, so a different child may be fixed. Such finite stem choices need not be uniform. The union $`G`$ is a surviving path for every earlier condition. Put $`U=W\oplus G`$. Minimality over $`W`$ is as in BD §4 and $`U\nleq_T A`$. Since $`A\oplus U\equiv_T A\oplus G`$, every total function from this join is bounded by an $`A`$-computable function.

## 4. Transfer to an actual relative c.e. trace

Fix **this same** $`U`$. On row $`n\ge2`$, enumerate in $`U`$ all words displayed by $`G`$ at the events of row $`n`$. The event stream is computable in $`W\le_T U`$. This gives a uniformly $`U`$-c.e. list of at most $`n(n+1)`$ words, one of which is

```math
A\upharpoonright m_W(n).
```

We do not decide which event is last or which word is correct.

For a total $`f=\Phi^{A\oplus U}`$, let $`v(n)`$ be one plus the largest queried $`A`$-position, or zero if none. This is total and computable in $`A\oplus U`$. By §3 it is bounded by a total function computable in $`A`$, hence eventually by $`m_W(n)`$ by array recursiveness. For each word enumerated on row $`n`$ dovetail the simulation on input $`n`$ with that finite word on the $`A`$-track and the **actual** infinite $`U`$ on the other track. Abandon a simulation when it attempts an out-of-range $`A`$-query. Enumerate its output if it halts within the supplied word. This adds at most one value per word; neither runtime nor $`U`$-use needs a bound. For all sufficiently large $`n`$, the listed true prefix suffices and the resulting values include $`f(n)`$. Hardwire the finite initial exceptions as singleton rows instead. This is a uniformly $`U`$-c.e. trace for $`f`$ of width at most $`(n+2)^2`$. The bound works for all total functions, not just the tape $`A`$; the choice of finite corrections is not asserted uniform in a program index.

Finally apply the relativized c.e.-traceability theorem of Ishmukhametov (see [Cai, Theorem XI.1.4](https://richardashore.github.io/theses/MingzhongCai_S.pdf#page=149)). In degree notation, with $`u=\deg U,\ d=\deg(A\oplus U)`$, there is $`v>d`$ such that every $`z`$ with $`u\le z<v`$ satisfies $`z\le d`$. This is the exact relative cover used here.

## Independent checks

The exact 13,192-byte review draft passed Adversary on §1, root on §3, and Race on §§2 and 4, including the transfer using the actual event lists and the relative scope of the strong cover. Guard contributed the instruction-real idea in §3 and checked the combined text. The separate BD splitting theorem has its own independent checks. These results require the array-recursion and non-DNC hypotheses displayed at the start.
