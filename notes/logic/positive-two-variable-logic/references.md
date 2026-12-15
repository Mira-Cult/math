# References

## Sources

### Main background

### Iosti, Kuperberg, and Moreau (2025)

Simon Iosti, Denis Kuperberg, and Quentin Moreau, “Positive and Monotone Fragments of FO and LTL,” *52nd International Colloquium on Automata, Languages, and Programming* (ICALP 2025), LIPIcs 334, Article 162. [Published HTML](https://drops.dagstuhl.de/storage/00lipics/lipics-vol334-icalp2025/html/LIPIcs.ICALP.2025.162/LIPIcs.ICALP.2025.162.html), [DOI](https://doi.org/10.4230/LIPIcs.ICALP.2025.162). Section 2.1 specifies the positive syntax and structural signatures. Section 5.2, Theorem 35 and Corollary 36, gives positive unrestricted first-order definitions for monotone two-variable languages. Open Problem 37 asks whether monotone two-variable languages have positive two-variable definitions and whether positive two-variable membership is decidable. Proposition 31 gives the NL result for monotonicity on deterministic automata.

### Weis and Immerman (2009)

Philipp Weis and Neil Immerman, “Structure Theorem and Strict Alternation Hierarchy for FO² on Words,” *Logical Methods in Computer Science* 5 (3:3), 2009, pp. 1–23. [Published PDF](https://lmcs.episciences.org/1159/pdf), [DOI](https://doi.org/10.2168/LMCS-5(3:3)2009). Fact 1.1, items 1 and 5, characterizes order-only two-variable languages by the syntactic semigroup variety DA.

### Place and Segoufin (2016)

Thomas Place and Luc Segoufin, “Decidable Characterization of FO²(<,+1) and Locality of DA,” [arXiv:1606.03217v1](https://arxiv.org/abs/1606.03217v1). Sections 1–2 state the order-only DA criterion and its convention for nonempty words. The [v2 revision](https://arxiv.org/abs/1606.03217v2), Section 3, Theorem 3 and equation (1), gives the ordinary successor identity used as a comparison for the membership arguments. These sources concern ordinary two-variable definability. The positive-fragment procedures are proved in the linked notes.

### Place, van Rooijen, and Zeitoun (2013)

Thomas Place, Lorijn van Rooijen, and Marc Zeitoun, “Separating Regular Languages by Piecewise Testable and Unambiguous Languages,” [arXiv:1304.6734v1](https://arxiv.org/abs/1304.6734v1). Appendix B, Lemmas 7–8 and the proof of Proposition 9, supplies the decomposition approach used in [positive separation](manuscripts/separation.md). The required two-variable rank estimates and simultaneous pumping argument are given there.

### Place and Zeitoun (2023)

Thomas Place and Marc Zeitoun, “All about unambiguous polynomial closure,” *TheoretiCS* 2 (2023), Article 11, [DOI 10.46298/theoretics.23.11](https://doi.org/10.46298/theoretics.23.11). Section 3, p. 14, uses two artificial endpoints. Section 10.2, pp. 70–72, equation (16), Theorem 10.4, and the special case after Corollary 10.5 give the decidable LDA criterion used in the successor membership comparison.

### Kuperberg (2023)

Denis Kuperberg, “Positive First-order Logic on Words and Graphs,” *Logical Methods in Computer Science* 19 (3:7), 2023, pp. 7:1–7:35. [Published PDF](https://lmcs.episciences.org/11660/pdf), [DOI](https://doi.org/10.46298/LMCS-19(3:7)2023). Section 4.5, Lemma 4.4, gives a long-witness positive-game method for a monotone language that has no positive first-order definition. The [successor counterexample](manuscripts/successor.md) uses a different acceptance rule and a one-predicate encoding.

## Complexity sources

### Immerman (1988)

Neil Immerman, “Nondeterministic Space is Closed Under Complementation,” *SIAM Journal on Computing* 17 (5), 1988, pp. 935–938. [DOI](https://doi.org/10.1137/0217058). Theorem 1 proves closure under complement for nondeterministic logarithmic space and above.

### Fleischer and Jack (2019)

Lukas Fleischer and Trevor Jack, “On the Complexity of Properties of Transformation Semigroups,” [arXiv:1811.00060v2](https://arxiv.org/abs/1811.00060v2). Section 5, Theorem 5.1, is a comparison for NL tests of certain identities on transformation semigroups.

### Henriksson and Kufleitner (2021)

Viktor Henriksson and Manfred Kufleitner, “Deciding FO² Alternation for Automata over Finite and Infinite Words,” [arXiv:2105.09291v3](https://arxiv.org/abs/2105.09291v3). Section 3, Proposition 1, and Section 8, Propositions 6–7, give pattern and complexity results for DA. The relevant hardness statements have additional quotient or empty-language hypotheses, as described in [order-only complexity](manuscripts/order-complexity.md).

### Masopust and Krötzsch (2021)

Tomáš Masopust and Markus Krötzsch, “Partially Ordered Automata and Piecewise Testability,” *Logical Methods in Computer Science* 17 (2:14), 2021. [Published PDF](https://lmcs.episciences.org/7475/pdf). Section 5, Theorems 5.2–5.3, gives the unary deterministic and nondeterministic complexity bounds used when no unary predicates are present.

### Additional complexity comparisons

Tomáš Masopust, “On the Complexity of the Membership Problem for the Piecewise Testable Languages,” [preprint](https://users.math.cas.cz/~masopust/pubs/Preprint/ptime.pdf), proof of Theorem 2. This is secondary context for universality reductions. The manuscript gives the needed finite-exception constructions directly.

Emmanuel Arrighi, Henning Fernau, Stefan Hoffmann, Markus Holzer, Ismaël Jecker, Mateus de Oliveira Oliveira, and Petra Wolf, “On the Complexity of Intersection Non-emptiness for Star-Free Language Classes,” FSTTCS 2021, LIPIcs 213, Article 34, pp. 34:1–34:15. [Published PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol213-fsttcs2021/LIPIcs.FSTTCS.2021.34/LIPIcs.FSTTCS.2021.34.pdf), [DOI](https://doi.org/10.4230/LIPIcs.FSTTCS.2021.34), proof of Theorem 1, p. 34:5, is further secondary context. The paper is licensed CC-BY 4.0.

H. C. M. Kao, N. Rampersad, and J. Shallit, “On NFAs Where All States Are Final, Initial, or Both,” [arXiv:0808.2417v2](https://arxiv.org/abs/0808.2417v2). Lemma 2 gives binary NFA nonuniversality hardness with all states final.

## Machine simulation

Boaz Barak, *Introduction to Theoretical Computer Science*, web edition. [Chapter 7, Definition 7.1](https://introtcs.org/public/lec_06_loops.html) defines a one-sided tape convention. [Chapter 9, Theorems 9.1 and 9.6](https://introtcs.org/public/lec_08_uncomputability.html) gives a universal simulator preserving divergence and the undecidability of halting. These are the external computability inputs to [successor separation](manuscripts/undecidable-separation.md).
