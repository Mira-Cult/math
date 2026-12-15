# An external-output anchor and a two-block ordinary-ideal chart

**Scope.** This supplies a $`\Pi_2`$ trial verifier for a real-coded join/order isomorphism onto an actual **ordinary** countable exact-pair ideal. It supplies genuine external-output witnesses for arbitrary bounded lists, using the independent incidence realization proved below. It does **not** authenticate true target jump closure or give a fixed finite-base-jump representative of an arbitrary chart map. Thus it does not complete a three-block singleton definition.

## 1. A genuine initial incidence host independent over a fixed degree

**Claim.** Let $`L`$ be a computably presented countable bounded upper semilattice and let $`B`$ be any fixed Turing degree. There is a true initial realization $`\ell\mapsto \widehat\ell`$, $`L\cong[0,g]`$, such that

```math
\begin{array}{ll}
 d,e\le B,\ d\nleq e &\Longrightarrow d\nleq e\vee g,\\[2mm]
 \ell\nleq m\text{ in }L &\Longrightarrow \widehat\ell\nleq B\vee\widehat m.
\end{array}
\tag{1}
```

No effectiveness in $`B`$ of the **sequence of finite choices** or bound on $`g`$ is asserted.

Use the actual countable initial-segment construction of [Lachlan–Lebeuf](https://doi.org/10.2307/2272227), with the tree proof spelled out in [Robert Lebeuf's thesis, §§3–5](https://www.academia.edu/143948659/Countable_initial_segments_of_the_degrees_of_unsolvability). The following are the precise tree ingredients we use:

* A stage tree is recursively given relative to a recursive sequential representation of the current finite stage of $`L`$. A node cone $`T_\sigma`$, with the reindexed signature tail, is an acceptable subtree (the finite-node restriction preceding Lemma 3.1), and acceptability is transitive.
* Lemma 3.3 below any acceptable tree provides the usual initiality requirement for a Turing functional of the branch. Section 4's construction first takes acceptable subtrees at its current stage; Lemma 4.1 passes from such a tree to the next enlarged finite stage. In particular an additional finite stem restriction may be inserted before that passage; the original proof already does this for differentiation.
* In Lemma 3.2 two signatures can be chosen equal modulo the input coordinate $`m`$ but different modulo $`\ell`$ when $`\ell\nleq m`$. Their extensions with a common signature suffix remain congruent modulo $`m`$, while the exhibited difference modulo $`\ell`$ persists. This follows from differentiation of the sequential table and the equivalence-preservation property of acceptable trees.
* By Lemma 3.1 and the transition lemma, a coordinate representation fixed when the coordinate first occurs and its current-stage representation are uniformly Turing equivalent on the relevant paths, with fixed reductions for those particular trees. In the proof in §4 this is used explicitly by replacing a requirement for an oracle index $`e`$ by its translated index $`e'`$.

Here is how to interleave the additional requirements into that construction. Since the old interval below $`B`$ is countable, choose representatives $`D,E`$ for each pair $`d,e`$ of the first line of (1), and a fixed representative of $`B`$. At an old-cone requirement against $`\Phi_k^{E\oplus X}=D`$, where $`X`$ is the literal branch, search possible finite prefixes of branches of the current recursive tree. If a stem forces a wrong output, restrict to it. If on some argument no extension gives a halting computation, divergence is already forced. Otherwise, in the absence of a wrong output, each $`D(n)`$ can be computed from $`E`$ by searching for any halting finite transcript along that tree, contrary to $`d\nleq e`$. A fixed recursive tree index is a finite program constant in this contradiction; it does not introduce an oracle for $`B`$.

For the second line, schedule every index against the **fixed reference representatives** of $`\ell,m`$. At its scheduled stage translate the proposed reduction to current coordinate names using the fixed pathwise comparisons just noted, carrying the additional oracle $`B`$ unchanged. Take a congruent-mod-$`m`$, different-mod-$`\ell`$ pair as in Lemma 3.2 and choose an already distinguished output position of the $`\ell`$-projection. If no extension on the first side gives a computation at that position, the first side forces divergence. If there is such an extension, append its same signature suffix on the other side. The two finite $`m`$-oracles agree on the tested use and the $`B`$-oracle is common, so the output must be wrong at one of the two different $`\ell`$-positions. Restrict to that side. The ordinary equality/differentiation predicates are on the actual projected branches, not on labels imported from another tree. This is exactly the finite differentiation argument with an extra oracle in the computation; only the *choice* of the finite stem may depend on $`B`$. Killing indices on changing representatives without the translation would not prove (1).

Interleave these countably many requirements with all the original initiality requirements. Each added step is an acceptable finite restriction of the current individual recursive tree, even though the sequence of chosen restrictions may be nonrecursive. The same nested-branch limit and Lemmas 3.1, 3.3, 4.1 give the original initial realization; the two extra suites of restrictions give (1). In the bounded case the top coordinate already represents the full branch, or equivalently has its usual fixed representative in this construction.

For the static incidence lattice of [the numeral-trial lemma](standard-numerals.md), reserve a disjoint role of numeral key atoms $`n_i`$. In that abstract lattice no atom of this role is below a finite join of other atoms of the role: the closure can add a breaker but no new numeral. Apply the second line of (1) also to that **finite join** as the input coordinate. The realized structure then satisfies

```math
n_j\nleq B\vee\bigvee_{i\in F} n_i\quad(j\notin F,\ F\text{ finite}),
\tag{2}
```

including $`F=\varnothing`$. Pairwise independence alone would not suffice.

## 2. Realizing arbitrary external output projections

Fix any countable list $`d_i\le B`$. In the actual principal ideal $`S=[0,B\vee g]`$, let $`\Gamma`$ be the closure of join ideals under **both** rules $`n_i\in J\Longleftrightarrow d_i\in J`$. Make the one-generator end extension as in the [corrected simultaneous omitter construction](standard-numerals.md#2-producing-one-simultaneous-true-omitter-chart): above a new $`h`$, the degree $`h\vee a`$ is represented by $`\Gamma([0,a])`$ ordered by inclusion, with joins obtained by closing the ideal generated by the union. The old-to-new comparison $`d\le h\vee a`$ says $`d\in\Gamma([0,a])`$; there is no new element below an old one. This is a countable upper semilattice end extension generated by $`h`$, realized over the **actual old $`S`$** by [Jockusch–Slaman, Theorem 3.1](https://doi.org/10.2307/2275332).

For $`a\le B`$, $`\Gamma([0,a])`$ is precisely the ideal generated by $`a`$ and $`\{n_i:d_i\le a\}`$. For any finite join of these generators, (2) excludes every foreign key, and the first line of (1) excludes every new lower bound below $`B`$, since all key joins lie below $`g`$. Thus the displayed generated ideal already satisfies both rules. In particular its intersection with $`[0,B]`$ is $`[0,a]`$. Also the two rules guarantee $`\Gamma([0,n_i])=\Gamma([0,d_i])`$, even if the list has repetitions. Hence the actual realized degrees satisfy

```math
\begin{split}
 &d,e\le B,\quad d\le e\vee h \ \Longrightarrow\ d\le e,\\
 &h\vee n_i=h\vee d_i,\qquad B\wedge(h\vee n_i)=d_i .
 \end{split}
```

The second equality of meets is ambient: its common lower bounds all lie below $`B`$, in the actual old ideal. One-way rules would give the meet in some cases but not equality of lifts, which is required in the separation verifier.

## 3. What this gives in a $`\Pi_2`$ trial

Use the [two-block standard numeral trials](standard-numerals.md) on the true incidence host. The main numeric roles can carry real-row bits, ordinary numerical formulas for reducibility, quotient equality, and verified numerical join tables, using positive $`\Sigma_1`$ table and complement decoders. For genuine outputs, take any bounded list of actual desired degrees and use §2 on its distinct output-key role, with the static sorted correspondence to the principal row labels. This external $`h`$ and the internal omitter chart use separate code parameters; quantifier tests of one do not presume computations using the other.

On trial data, add the [anchor, principal separation, prescribed joins/order, and onto separation checks](onto-projections.md#1-principal-projections-and-onto-certificates-by-relative-separation). Their hypotheses now hold for this numeric interface: numeral roles are genuine standard sorts on accepted trials and tables have positive $`\Sigma_1`$ decoders. The trial uses universal handles for true joins; failing a join graph is $`\Sigma_1`$ and can enter the alternative existential clause. For onto separation, one can use the actual degree $`h\vee d`$ supplied universally as in the cited proof. For a genuine list enumerating the specified range ideal, all checks hold because $`h\vee n_i=h\vee d_i`$.

The resulting verifier is truly $`\Pi_2`$ for a standard real-coded upper semilattice with genuine literal output degrees and an isomorphism onto a true ordinary ideal given by an exact pair. It does not assert that the image of a true jump ideal is jump closed, or that the isomorphism obtained in an accepted trial has an arithmetic representative relative to a fixed finite jump of the original base. Those are distinct absolute requirements of the singleton lock.
