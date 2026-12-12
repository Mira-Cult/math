# References

## The original problem and current context

- Harold N. Gabow, [Decomposing symmetric exchanges in matroid bases](https://doi.org/10.1007/BF01580672), *Mathematical Programming* 10 (1976), 271–276.
- Daniel Kotlar and Ran Ziv, [On Serial Symmetric Exchanges of Matroid Bases](https://arxiv.org/abs/1110.1826v3), *Journal of Graph Theory* 73 (2013), 296–304, especially Definition 2.1, Lemma 3.1, Conjecture 3.2, and Theorem 3.3.
- Sean McGuinness, [Serial Exchanges in Matroids](https://doi.org/10.1016/j.disc.2021.112679), *Discrete Mathematics* 345 (2022), 112679. The cited author copy is available [here](https://faculty.tru.ca/smcguinness/matroidserialexchange.pdf).
- Kristóf Bérczi, Bence Mátravölgyi, and Tamás Schwarcz, [Reconfiguration of basis pairs in regular matroids](https://arxiv.org/abs/2311.07130), *Journal of Combinatorial Theory, Series B* 177 (2026), 105–142.
- Dániel Garamvölgyi, Ryuhei Mizutani, Taihei Oki, Tamás Schwarcz, and Yutaro Yamaguchi, [Towards the Proximity Conjecture on Group-Labeled Matroids](https://doi.org/10.4230/LIPIcs.ICALP.2025.85), ICALP 2025, article 85.
- Taihei Oki and Tamás Schwarcz, [Generalizing the Multiple Exchange Property for Matroid Bases](https://arxiv.org/abs/2511.16021v3), arXiv:2511.16021v3.
- Hannaneh Akrami, Siyue Liu, Roshan Raj, and László A. Végh, [Matroids are Equitable](https://doi.org/10.1007/s00493-026-00217-y), *Combinatorica* 46 (2026), article 22. Conjecture 1.14 records Gabow's cyclic-window formulation; its equitability theorem has a different conclusion.

## Serial prefixes

- **OS.** Taihei Oki and Tamás Schwarcz,
  [Generalizing the Multiple Exchange Property for Matroid Bases](https://arxiv.org/pdf/2511.16021v3),
  arXiv:2511.16021v3 (28 July 2026). Section 1.1, p. 3 states
  Conjecture 1.3, the prescribed-subset version, and reports that even
  existence of a serially exchangeable subset of size four was open
  in general. Theorem 1.6 on p. 5 permits requiring labels on
  both sides in a multiple exchange, with a rank bound on the
  size of the exchanged sets. The [acyclicity criterion](manuscripts/acyclic.md)
  fixes one exchanged set exactly and imposes required and forbidden
  labels on the other under a support hypothesis.
  Corollary 3.4(b) and Remark 3.5 allow gaps in the sizes
  along a nested exchange chain. Theorem 1.8 concerns reachability
  under a representation and characteristic hypothesis, without a
  prescribed path length. These are comparisons with the stated results,
  with no dependence on their proofs.

## A topological completion argument

- **B.** Karol Borsuk, [Drei Sätze über die n-dimensionale euklidische Sphäre](https://doi.org/10.4064/fm-20-1-177-190),
  *Fundamenta Mathematicae* 20 (1933), 177–190. Satz II,
  p. 178, with the notation from p. 177. An odd continuous map
  from the four-sphere to $`\mathbb R^4`$ must vanish, since some
  antipodal points have the same image.

## Random bases

- **MR.** Sean McGuinness,
  [Serial exchanges in random bases](https://arxiv.org/pdf/2305.01085v1),
  arXiv:2305.01085v1 (1 May 2023), Theorem 1.5 on p. 3 and the
  sampling description in §2 on p. 4. The comparison in
  [random vector-space bases](manuscripts/random-bases.md) uses the
  vector-space model of the numbered theorem. The abstract uses
  broader wording. Problem 4.1 on p. 13 concerns arbitrary binary
  matroids. These locators are for the preprint.

## Prescribed and composite exchanges

The following preprint versions fix the numbering used in the
[split](manuscripts/split-prefix.md), [regular](manuscripts/regular-last.md)
and [gluing](manuscripts/gluing.md) arguments. Source inspection covers
the cited statements and indicated portions of proofs. It does not
constitute a full audit of the source papers.

- **KZ.** Daniel Kotlar and Ran Ziv,
  [On Serial Symmetric Exchanges of Matroid Bases](https://arxiv.org/pdf/1110.1826v3),
  Definition 2.1, Lemma 3.1, Conjecture 3.2 and Theorem 3.3 (multiple
  exchange, serial exchange of a prescribed subset and the pair case).
- **K.** Daniel Kotlar,
  [On Circuits and Serial Symmetric Basis-Exchange in Matroids](https://arxiv.org/pdf/1110.5166v6),
  Theorem 3.4, p. 6 (three exchanges without a prescribed triple).
- **MS.** Sean McGuinness,
  [Serial Exchanges in Matroids](https://doi.org/10.1016/j.disc.2021.112679),
  *Discrete Mathematics* 345 (2022), 112679. Locators here use the
  [author copy](https://faculty.tru.ca/smcguinness/matroidserialexchange.pdf)
  with SHA-256
  `a341d1caf03c17c09e4853b6bb959286c02e67c9fb3d803f7a236f6de913af4b`.
  See the definition preceding Conjecture 1.2 on p. 2, Theorem 1.5 on
  p. 3 (finite-field reduction), Problem 2.4 and Theorem 3.1 on p. 11
  (universal rank bound question and prescribed triples in binary
  matroids).
- **BS.** Kristóf Bérczi and Tamás Schwarcz,
  [Exchange distance of basis pairs in split matroids](https://arxiv.org/pdf/2203.01779v3),
  §2, (H1)–(H4), Propositions 4 and 5, §3, Lemma 6 and the proof of
  Theorem 7, Claims 8–11 and the construction after Claim 13.
  Corollary 14 gives the full exchange without a prescribed subset.
- **BMS-W.** Kristóf Bérczi, Bence Mátravölgyi and Tamás Schwarcz,
  [Weighted exchange distance of basis pairs](https://arxiv.org/pdf/2211.12750v1),
  proof of Theorem 2, properties (a)–(c) and footnote 2 on printed
  p. 7 for the split obstruction. See p. 4 for the spike definition and
  Section 5, Theorem 10 for weighted exchange in spikes.
- **BMS-R.** Kristóf Bérczi, Bence Mátravölgyi and Tamás Schwarcz,
  [Reconfiguration of basis pairs in regular matroids](https://arxiv.org/pdf/2311.07130v1),
  Theorem 1.2 (regular case), §2 definitions of sums, Figure 1(a)
  and Theorem 2.4 (Seymour's decomposition), §3.2 and Lemma 3.4
  (tight sets and 2-sums), Theorem 4.3 and Remark 4.4 (prescribed last
  element in graphic matroids), Proposition 5.5 and its proof
  ($`R_{10}`$), and Proposition 5.7 and its proof (4-regular graphic part).
  Section 5.3 uses a graphic prescribed-last exchange in a regular 3-sum.
- **CS.** Henry Crapo and William Schmitt,
  [A unique factorization theorem for matroids](https://arxiv.org/pdf/math/0409099v1),
  Proposition 3.3 (basis criterion for the free product).
- **BSav.** Joseph E. Bonin and Thomas J. Savitsky,
  [An infinite family of excluded minors for strong base-orderability](https://arxiv.org/pdf/1507.05521v1),
  Lemma 7.2 (principal extension criterion) and Proposition 7.3
  (comparison with $`k`$-base-orderability).
- **DW.** Guoli Ding and Haidong Wu,
  [Characterizing binary matroids with no $`P_9`$-minor](https://arxiv.org/pdf/1410.0954v1),
  Figures 1 and 2, the starfish construction and Theorem 1.2 on
  pp. 3–4. The [binary proof](manuscripts/binary-last.md) uses this
  classification only for the excluded minor case. Its computation
  described on p. 4 has not been repeated here.
- **GMOSY.** Dániel Garamvölgyi, Ryuhei Mizutani, Taihei Oki,
  Tamás Schwarcz and Yutaro Yamaguchi,
  [Towards the Proximity Conjecture on Group-Labeled Matroids](https://doi.org/10.4230/LIPIcs.ICALP.2025.85),
  ICALP 2025, LIPIcs 334, article 85, Proposition 4.3 and its following
  paragraph. The authors note that their computer-assisted result implies
  Gabow's assertion up to rank five. The [rank-five note](manuscripts/rank-five.md)
  proves that consequence directly, without the stronger SI-ordering
  classification or a rerun of their computation.
- **CM.** Amanda Cameron and Dillon Mayhew,
  [Excluded minors for the class of split matroids](https://arxiv.org/pdf/1707.02239v1),
  Theorem 1.4 and preceding definition of $`S_0`$ on p. 3, Proposition
  1.5 on p. 4. These statements are used only for the comparison of
  classes in [the two-minor criterion](manuscripts/six-obstructions.md).
  Figure 1 on p. 4 identifies the six-element matroid $`S_3`$ in
  [the paired minor criterion](manuscripts/paired.md).

## Related conjectures

- Guus P. Bollen and Jan Draisma, [An online version of Rota’s basis conjecture](https://arxiv.org/abs/1312.5953), arXiv:1312.5953. Conjecture 1.1 in §1 states the vector-space version.
- Douglas S. Stones and Ian M. Wanless, [How not to prove the Alon–Tarsi conjecture](https://doi.org/10.1215/00277630-1543769), *Nagoya Mathematical Journal* 205 (2012), 1–24. Its introduction states the even-order Latin-square parity conjecture.

## Recent adjacent exchange and algorithmic results

These results postdate some of the pinned literature above. They concern
exchange-graph connectivity or decomposition algorithms; they do not replace
the exact-length serial or prescribed-order comparisons in the manuscripts.

- Yuhang Bai and Shenggui Zhang, [Exchange distance of basis sequences in split matroids](https://arxiv.org/pdf/2612.05473v1), arXiv:2612.05473v1 (3 December 2026), §1.1 and Theorem 1. For sequence length two the bound is the full rank-length exchange in split matroids, with no prescribed first subset.
- Eren Ercan, [White's conjecture, exchange defects and sharp Gröbner bounds for matroids](https://arxiv.org/pdf/2612.02473v1), arXiv:2612.02473v1 (11 November 2026), Theorem A. Its White-connectivity conclusions for regular, split, spike, excluded-minor, and rank/corank-≤5 classes allow arbitrary path length.
- Balagopal Komarath and Rahul C. S., [Polynomial Exchange Distance of Basis Sequences in Graphic Matroids](https://arxiv.org/pdf/2612.14264v1), arXiv:2612.14264v1 (9 December 2026), Theorem 1. It gives an $`O(kr^4)`$ path bound for compatible length-$`k`$ graphic basis sequences.
- Mujin Choi, Tuukka Korhonen, and Sang-il Oum, [Branch-width of represented matroids in matrix multiplication time](https://arxiv.org/pdf/2605.14428v2), arXiv:2605.14428v2 (13 July 2026), abstract and §1.1. For finite-field representations it finds a width-$`k`$ branch decomposition or certifies branch-width greater than $`k`$ in $`O_{k,\mathbb F}(n^2)+O(n^\omega)`$ time; this addresses decomposition discovery, not exchange scheduling.

## Matrix-ordering comparison

- Pengwei Hao, [Customizable triangular factorizations of matrices](https://doi.org/10.1016/j.laa.2003.12.023), *Linear Algebra and its Applications* 382 (2004), 135–154, Lemma 3, p. 138. A nonsingular matrix admits a row permutation whose leading principal submatrices are all nonsingular. This one-sided statement does not impose simultaneous complementary-minor or two-matroid tests.
