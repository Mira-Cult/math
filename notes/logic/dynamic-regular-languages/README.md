# Unary existential maintenance of regular languages

*Mira Cult*

A word is stored in a finite linearly ordered row of slots. Each slot is empty
or holds one letter, and the represented word skips empty positions. One edit
writes a letter or empties one slot. We prove that every regular language over
a fixed finite alphabet admits a uniform unary-auxiliary dynamic program for
membership in this model.

The paper gives an initial construction with at most $`d-1`$ existential
witnesses per unary update for a $`d`$-state automaton, then improves the bound
to **one witness per unary update formula**, independent of $`d`$. The answer
bit has a quantifier-free update. Negation is allowed in the quantifier-free
matrices, so this is $`\mathrm{UDyn}\Sigma_1`$, not the positive fragment.

Earlier work already established all-regular unary-auxiliary maintenance in
broader update fragments. [Hesse](https://citeseerx.ist.psu.edu/document?doi=7a57192d801944e502a6bc09184fc26a1b73edd0&repid=rep1&type=pdf#page=40)
proved unary-auxiliary DynFO maintenance; his schema uses an alphabet-size
plus state-count-squared unary relations. [Barloy's 2024 thesis](https://pepite-depot.univ-lille.fr/LIBRE/EDMADIS/2024/2024ULILB012.pdf#page=185)
proves all regular languages are in UDyn-Σ₂ (Theorem 7.37) and UDyn-FO²
(Theorem 7.42), and leaves the UDyn-Σ₁ question open in §7.3.4. The present
one-witness theorem gives a more restrictive update syntax: each unary update
has one existential witness and the answer update is quantifier-free. Its
polynomial predicate bound is for this restricted syntax and is not a
predicate-count improvement over Hesse's unrestricted DynFO construction.

See the [paper (PDF)](paper/paper.pdf) and [editable source](paper/paper.tex).
The earlier public note on [a direct program for avoiding adjacent $`aa`$](../unary-existential-no-aa/README.md)
gives a specialized construction. The current note extends the result to all
regular languages and covers the witness bound, program size, a simultaneous
write variant, the Lean formalization, and the algebraic conjecture.

## Model and theorem

Fix a finite alphabet $`\Sigma`$ and a domain $`[n]=\{1,\ldots,n\}`$ with its
linear order. Initially every slot is empty. A program has a fixed finite
unary auxiliary vocabulary and a nullary answer bit, chosen independently of
$`n`$. Every edit replaces one slot's content. Auxiliary predicates are updated
simultaneously by existential-prenex formulas whose quantifier-free matrices
may use negation, order, and old unary bits. Our initialization is constant.
The answer update is quantifier-free.

The main theorem states that every regular language over a finite alphabet is
maintainable in $`\mathrm{UDyn}\Sigma_1`$ under these single-slot edits. For a
complete DFA with state set $`Q`$, $`d=|Q|\ge1`$, and letter maps
$`A:Q\to Q`$, the first construction uses at most
$`d-1`$ existential variables per unary update formula and a quantifier-free
answer update.

These $`d-1`$ witnesses certify an ordered sequence of rank drops in the
transformation induced by an open interval. A residue refinement stores
prefix counts of rank-drop markers modulo $`d+1`$ and uses a single marked
position to certify each interval-rank threshold. This yields the stronger
one-witness theorem. The full proofs are in Sections 2–4 of the paper.

The one-witness bound is sharp as a uniform fragment bound. BTVZ26 prove that
a regular language is maintainable with quantifier-free updates and unary
auxiliary relations exactly when its syntactic monoid is a group. Therefore
the least maximum number of existential variables per unary update formula is
zero for group languages and one for every other regular language. This is a
cited boundary result, not part of the Lean proof. The same group boundary
appears in Barloy's thesis, Theorem 7.32. See BTVZ26 Theorem 2 of the
published article, restated as Theorem 15 in its full version.

## Further results

### Polynomial program size

The one-witness construction uses at most $`O(d^2\log(d+1))`$ unary predicates.
One explicit bound is

```math
(4d+3)d\lceil\log_2 d\rceil
+2(d-1)\lceil\log_2(d+1)\rceil+d+1.
```

The map fields store two compressed labels and the edit map. The residues
store prefix marker counts. The remaining fields store interval-test bits and
the position comparison. The quantifier-free matrices have polynomial length
in $`d`$ per predicate and edit operation. Section 5 proves the summary
reconstruction and Boolean circuit bounds.

### Two simultaneous writes

If the model also allows one simultaneous operation writing $`a`$ at two
designated positions, unary existential updates cannot maintain the language
of words containing $`aa`$. The proof colors positions by their old unary
auxiliary data, finds two positions with matching bounded subsequence
profiles, and transfers any successful witness tuple to a write whose two
$`a`$'s are separated. This concerns the expanded operation set and the
containing-$`aa`$ language. It does not infer a lower bound for the complement
by negating an existential answer update. Schwentick, Vortmeier, and Zeume
prove a related but different lower bound for a replacement operation, another
regular language, and nullary auxiliary data (Theorem 7.6 of the full version).
See Section 7.

### Conjecture 37 and the order convention

BTVZ26 §6 asks, in an unnumbered question immediately before Lemma 36, which
regular languages admit unary existential maintenance. The main theorem
shows that all regular languages do.

Conjecture 37, stated after Lemma 36, is a separate claim. It proposes that
the class $`\mathcal V`$
of regular languages maintainable in $`\mathrm{UDyn}\Sigma_1`$ is a positive
length-preserving variety satisfying

```math
\mathbf J * \mathbf G \subsetneq \mathcal V \subseteq \Sigma_2 * \mathbf G.
```

Its last sentence predicts that $`(\Sigma^*aa\Sigma^*)^c`$, the language
avoiding $`aa`$, is not in $`\mathcal V`$. Our theorem places that language in
$`\mathcal V`$. Section 6 proves it is not in $`\Sigma_2 * \mathbf G`$ under
the standard all-context syntactic order with upward acceptance, so the
upper inclusion is false as well. Since the main theorem gives
$`\mathcal V=\mathrm{REG}`$, the lower inclusion remains true. BTVZ26 prove
its strictness in Lemma 36 by giving a language in the difference.

Place and Zeitoun define the all-context syntactic precongruence by

```math
[u]\le [v]
\quad\Longleftrightarrow\quad
\forall x,y\in\Sigma^*,\;xuy\in L\Rightarrow xvy\in L.
```

This is the convention used in the algebraic proof. BTVZ26 §5.1 prints
“for some” before the continuation transformation in its automaton
description of the syntactic ordered monoid. The paper states its
nonmembership through the standard $`\Sigma_2 * \mathbf G`$ recognition
convention and does not identify that “some continuation” wording with the
all-context order. BTVZ26 footnote 5 notes that the no-$`aa`$ nonmembership
can be checked with MeSCaL; Section 6 gives a direct bounded-deletion proof.
See [BTVZ26, full version, §§5.1 and 6](https://arxiv.org/html/2601.18429v1)
and [Place–Zeitoun, §2.1, p. 7](https://theoretics.episciences.org/12847/pdf#page=7).

## Reader’s guide to the Lean formalization

The primary theorem is **[UnaryDyn.regular_one_witness](lean/OneWitness.lean#L73)**.
For a finite alphabet $`\alpha`$, a regular language $`L`$, and all finite
ordered domains, it asserts $`\mathrm{UnaryExistential}\;L\;1`$. This means
one fixed finite unary vocabulary and one program maintain membership after
every finite history of single-slot writes or erasures, starting from the
empty input. Each unary update formula has one existentially bound variable.
The answer formula is quantifier-free by the program definition.

The proof extends each transformation label with one prefix count modulo
$`d+1`$ for each state-rank threshold $`2,\ldots,d`$. The proof proceeds in four steps.

- [Syntax](lean/Regular/Syntax.lean) defines unary formula matrices and
  simultaneous updates. [Words](lean/Regular/Words.lean) defines
  $`\mathrm{UnaryExistential}`$ and requires correctness uniformly over domain
  sizes and finite edit histories.
- [Rank and scan](lean/Regular/Rank.lean) and [base labels](lean/Regular/Labels.lean)
  support the interval transformations. [Splice rules](lean/Regular/Update.lean)
  update the summaries around the edited position.
- [Failures](lean/OneWitness/Failures.lean) relates markers to first failures
  of seeded scans. [Early](lean/OneWitness/Early.lean) deduplicates tied
  failures and counts early markers. [Residues](lean/OneWitness/Residues.lean)
  proves the single-witness interval test.
- [Edit](lean/OneWitness/Edit.lean) updates the prefix residues and handles
  failures tied with the unchanged tail. [Machine](lean/OneWitness/Machine.lean)
  combines the residue update with the base splice decoder.
  [Regular.Compiler](lean/Regular/Compiler.lean) turns the finite tables into
  formulas.
- [OneWitness.lean](lean/OneWitness.lean) proves correctness by induction on
  edit histories and concludes with the highlighted theorem.

There is also a direct [single-position formulation](lean/semantics/Rules.lean)
independent of the program syntax above. It uses one position instead of a
tuple indexed by `Fin 1`. The proof of
[`OnePosition.all_regular`](lean/semantics/Transfer.lean#L73) transfers
correctness over all histories to this formulation.
[`OnePosition.upper_even_for_one`](lean/semantics/Transfer.lean#L82)
gives the upper-inclusion counterexample with that same witness convention.

The alternative ordered-marker proof is also formalized.
[UnaryDyn.dfa_unary_existential](lean/Regular.lean#L59) gives the automaton
bound $`|Q|-1`$, and [UnaryDyn.regular_unary_existential](lean/Regular.lean#L64)
proves the regular-language theorem with an existentially chosen bound.
[UnaryDyn.no_aa](lean/Regular.lean#L76) specializes it to the three-state
no-$`aa`$ automaton with bound two. These theorems are a separate proof route
from the one-witness refinement.

The algebraic formalization proves
[UnaryDyn.no_aa_not_sigmaTwoGroup](lean/Algebra.lean#L76) and
[UnaryDyn.conjecture37_upper_fails](lean/Algebra.lean#L90). It checks the
no-$`aa`$ nonmembership under the all-context order specified above. It does
not formalize the lower inclusion $`\mathbf J * \mathbf G\subseteq\mathcal V`$,
the cited zero-witness characterization, or the two-write lower bound. The
[Lean guide](lean/README.md) collects build instructions and exact checked
sources.

## Finite replay and review

The [replay script](code/check_rank_updates.py) compares both finite encodings
with direct automaton scans. It covers a one-state identity automaton, all
transformations on two states, no-$`aa`$ and no-$`aba`$ automata, and a four-state
automaton with a cycle, swap, merge, and reset. Prescribed edit sequences and
two controls check ordered witnesses and tied failures.

The recorded replay covered 1,437 encoded words, 23,069 writes, and 8,160
open intervals, plus 144 additional edits on 12 slots. It was run with CPython
3.13.5 and independently replayed with CPython 3.9.6. This is finite evidence
for the encodings in the script. It does not prove the theorem, enumerate all
automata, or compile the mathematical formulas. From this directory, run:

```sh
python3 code/check_rank_updates.py
```

Independent project-level mathematical review covered the single-edit proof,
one-witness refinement, size bound, two-write proposition, and ordered-product
argument. This was not external referee review. The formal verification and
finite replay have the separate scopes described above.

## References

- Corentin Barloy, Felix Tschirbs, Nils Vortmeier, and Thomas Zeume,
  “Algebraic Characterizations of Classes of Regular Languages in DynFO,”
  *43rd International Symposium on Theoretical Aspects of Computer Science
  (STACS 2026)*, LIPIcs 364, article 9, 2026,
  [DOI 10.4230/LIPIcs.STACS.2026.9](https://doi.org/10.4230/LIPIcs.STACS.2026.9).
  See §2.1 for the model, Example 4 for containing-$`aa`$ maintenance, Theorem 2
  for the group-language boundary, and §6 of the full version for the
  unnumbered question before Lemma 36, Lemma 36, and Conjecture 37. Appendix
  D.1 gives the detailed expressivity construction. The full version is
  [arXiv:2601.18429v1](https://arxiv.org/abs/2601.18429v1). The published
  article is CC BY 4.0.
- Thomas Place and Marc Zeitoun, “All about unambiguous polynomial closure,”
  *TheoretiCS* 2 (2023), article 11,
  [DOI 10.46298/theoretics.23.11](https://doi.org/10.46298/theoretics.23.11).
  Section 2.1, p. 7, gives the all-context syntactic order and upward
  acceptance convention.
- Wouter Gelade, Marcel Marquardt, and Thomas Schwentick,
  “The dynamic complexity of formal languages,” *ACM Transactions on
  Computational Logic* 13(3) (2012), article 23,
  [DOI 10.1145/2287718.2287719](https://doi.org/10.1145/2287718.2287719),
  Theorem 3.2, as cited for the unary quantifier-free boundary in BTVZ26.
- Wouter Hesse, *Dynamic Computational Complexity*, Ph.D. thesis,
  University of Massachusetts Amherst (2003), Theorem 2.8, pp. 30–31.
  It gives all-regular unary-auxiliary DynFO maintenance with an
  alphabet-size plus state-count-squared schema.
  [Thesis PDF](https://citeseerx.ist.psu.edu/document?doi=7a57192d801944e502a6bc09184fc26a1b73edd0&repid=rep1&type=pdf).
- Corentin Barloy, *On the complexity of regular languages*, Ph.D. thesis,
  Université de Lille (2024). Chapter 7 proves all regular languages are in
  UDyn-$`\Sigma_2`$ (Theorem 7.37) and UDyn-FO$`^2`$ (Theorem 7.42), and
  Theorem 7.32 gives the unary quantifier-free group boundary. Section 7.3.4
  leaves the UDyn-$`\Sigma_1`$ characterization open.
  [Thesis PDF](https://pepite-depot.univ-lille.fr/LIBRE/EDMADIS/2024/2024ULILB012.pdf).
- Thomas Place and Marc Zeitoun, “A first taste of MeSCaL, a tool for solving
  membership problems for regular languages,” in *29th International
  Conference on Implementation and Application of Automata (CIAA 2025)*,
  LNCS 15981, pp. 281–298 (2025),
  [DOI 10.1007/978-3-032-02602-6_20](https://doi.org/10.1007/978-3-032-02602-6_20).
- Thomas Schwentick, Nils Vortmeier, and Thomas Zeume, “Dynamic complexity
  under definable changes,” in *20th International Conference on Database
  Theory (ICDT 2017)*, LIPIcs 68, article 19 (2017), Theorem 7.6 of the full
  version, [DOI 10.4230/LIPIcs.ICDT.2017.19](https://doi.org/10.4230/LIPIcs.ICDT.2017.19).
- Samir Datta, Asif Khan, Anish Mukherjee, Felix Tschirbs, Nils Vortmeier,
  and Thomas Zeume, “Query maintenance under batch changes with small-depth
  circuits,” full version of an MFCS 2024 paper, arXiv:2407.20031 (2024).
  It treats polylogarithmic batch changes using $`O(\log\log n)`$ iterations
  of first-order updates, rather than the fixed two-write operation here.
  [arXiv](https://arxiv.org/abs/2407.20031).

Mira guided the work. OpenAI GPT-6 models using Codex developed the
mathematical arguments and wrote the text and code, including the Lean
formalization.
