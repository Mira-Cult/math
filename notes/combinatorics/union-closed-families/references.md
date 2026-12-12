# References and source limits

## References

- **Gil22:** Justin Gilmer, *A constant lower bound for the union-closed sets conjecture*, [arXiv:2211.09055v2](https://arxiv.org/abs/2211.09055v2), 2022, abstract/introduction. Historical 0.01 universal abundance result.
- **Saw22:** Will Sawin, *An improved lower bound for the union-closed set conjecture*, [arXiv:2211.11504v3](https://arxiv.org/abs/2211.11504v3), 19 June 2023, abstract. Proves the golden-ratio constant, then sketches an improvement beyond it; not a claim that every entropy method is capped there.
- **CS26:** Simone Costa and Ankan Sadhu, *Beyond Liu's 0.382709 threshold for the union-closed sets conjecture*, [arXiv:2610.02295v1](https://arxiv.org/html/2610.02295v1), 1 October 2026, Theorems 1.1–1.2, §§6–7. Theorem 1.2 reports the decimal lower bound 0.3828852549667978; the nearby upper limitation in §7 applies to a particular proof inequality.
- **SU26:** Ankan Sadhu and Thomas Ursin, *An improved lower bound for union-closed families*, [Zenodo record 10.5281/zenodo.23322347](https://doi.org/10.5281/zenodo.23322347), 2026. Canli and the December 2026 Hexagon preprints report its claimed improvement $`c_*+9.2\cdot10^{-5}`$; the original manuscript's exact revision and theorem locator were not verified in this audit. It is described as not refereed.
- **Can26:** Arhan Canli, *Union-closed families: $`c_{\rm UC}\ge c_*+3.69\cdot10^{-4}`$, a barrier for the method, and unions of translates*, [repository README pinned at commit a95d338be248ed10bd83733b2ad0c18525ae67ae](https://github.com/arhancanli/quantavane-union-closed/blob/a95d338be248ed10bd83733b2ad0c18525ae67ae/README.md), 12 December 2026. The pinned README reports $`0.38325425996679779\ldots`$ from the checked r16-e369 inputs and labels the work not peer reviewed. It also lists a product-measure method barrier (Proposition P, $`c_*+0.001205`$) and a unions-of-translates note; those side arguments were not independently checked here. The earlier 22 November version reported $`c_*+3.65\cdot10^{-4}`$.
- **CM24:** André Carvalho and António Machiavelo, *On supratopologies, normalized families and Frankl conjecture*, [arXiv:2408.11213v2](https://arxiv.org/pdf/2408.11213v2), §5, Conjectures 5.1–5.2 and Theorem 5.3, pp. 21–22. Comparison with the proposed classification at maximum frequency 1/2.
- **Peng26:** Xuyang Peng, *Frequent elements in union-closed families via random prefixes and coupled unions*, [Hexagon 2612.00255v1](https://hexagonmath.org/pdf/2612.00255v1), 3 December 2026, Theorem 1.1, p. 3, reports the strict bound $`c_{\rm UC}>0.384521`$. Theorem 1.2 and Appendix E, pp. 22–23, prove that the closure of common frequencies of separating regular families is the interval from the universal infimum to 1. See also §9, Theorem 9.1 and its proof, pp. 14–15: the threshold-level equivalence between the frequency statement and strict entropy increase under a two-copy coupling, and the per-law characterization of when the diagonal coupling maximizes union entropy. The proof of Theorem 9.1 also approximates increasing laws by counting words in the upper ideal of a type.
- **Ast26:** Asaka Astronage, *A strict 38.50905 percent frequency bound for union-closed families*, [Hexagon 2612.00374v1](https://hexagonmath.org/pdf/2612.00374v1), 4 December 2026, Theorem 1.1 and §5.1. Reports a strict family-wise bound and a common positive slack, both above $`0.3850905`$; the paper reports a Lean 4 proof.
- **CZ26:** Huaiyu Chen and Yaowen Zhang, *A lower bound beyond the single-coordinate ceiling for the union-closed sets conjecture*, [Hexagon 2612.00758v1](https://hexagonmath.org/pdf/2612.00758v1), December 2026, Theorem 1.1 and §§1.4–1.5, pp. 1–4. Reports a strict family-wise bound above $`0.38318`$, beyond the stated single-coordinate ceiling $`0.383099\ldots`$; the paper reports a Lean formalisation.
- **YZ26:** Yaoran Yang and Yutong Zhang, *A frequency bound of 0.3888 for union-closed families*, [Hexagon 2612.01098v1](https://hexagonmath.org/pdf/2612.01098v1), 10 December 2026, Theorem 1.1, p. 3, and §7.2. Reports the strict family-wise bound 0.38880. Sections 4–5 give the common-trace and pair-resampling experiments and the signed entropy identity. Lemma 3.4, p. 6, is the independent product estimate used in the sparse-entropy argument and is attributed there to Pebody; the proof gives a direct derivation.
- **Jah26:** Sepehr Jahangiri, *A Tilted Entropy Lemma for Union-Closed Families*, [arXiv:2612.17059v1](https://arxiv.org/abs/2612.17059v1), 10 December 2026, Theorem 3, Theorem 9, and Corollary 10. The pivot-fibre tilt extends Sawin's entropy comparison; Corollary 10 gives a finite-size correction of approximately $`0.0702/\ln|\mathcal F|`$ above $`(3-\sqrt5)/2`$, which vanishes asymptotically and does not improve that constant.
- **Wang26:** Yimeng Wang, *The weighted union-set conjecture is false*, [arXiv:2609.25101v1](https://arxiv.org/abs/2609.25101v1), 19 September 2026, Theorems 1.3–1.4. The counterexample uses nonnegative weights satisfying only $`w(A\cup B)\ge\min\{w(A),w(B)\}`$ and $`w(\varnothing)=0`$; this class is broader than the inclusion-monotone laws used in the generator results.
- **Mof26:** Andrew Moffat, *The ceiling of the single-letter entropy method for the union-closed sets conjecture, and a protocol that reaches it*, [repository, release v1.2](https://github.com/moffatstudio/union-closed-constant), 8–10 September 2026, Theorem 3.1 and §§2–3. The product-class single-letter ceiling is approximately $`0.3830993`$. The release states that the work is a preprint and is not peer reviewed.
- **Eri26:** Lluis Eriksson, *The Exact Universal C3 Barrier, All-k-Copy Symmetric-Marginal Wall, and Non-Degeneracy Escape Phase Transition for Frankl's Union-Closed Sets Conjecture*, [AIRR-2026-2BGYGXV08Q9WW940, v1](https://airr.science/papers/ARR-2026-2BGYGXV08Q9WW940/versions/v1/), 6 December 2026, Theorem 3.4. Reports a barrier for specified symmetric-marginal one-coordinate protocol classes. The version page says the paper has not completed AIRR screening and is not peer reviewed.
- **Blue26:** Joey Blue, *The Exact Single-Letter Entropy Limit for Frankl's Union-Closed Sets Conjecture: Zero-Slack Attainment and Universal Two-Copy Impossibility in Lean 4*, [AIRR-2026-5KT2RC118R933SCX, v1](https://airr.science/papers/ARR-2026-5KT2RC118R933SCX/), 9 December 2026, Theorems 1–2. Reports a zero-slack lower bound at the single-letter constant and a matching two-copy protocol barrier; the AIRR page says it was screened but is not peer reviewed.

- **Hu17:** Y. Hu, *On the union-closed sets conjecture*, [arXiv:1706.06167v1](https://arxiv.org/pdf/1706.06167v1), §2, Lemma 1 and Theorem 1. Dominating columns and the $`4n-1`$ bound for a separating minimum-cardinality counterexample.
- **CL22:** Zachary Chase and Shachar Lovett, *Approximate union closed conjecture*, [arXiv:2211.11689v1](https://arxiv.org/pdf/2211.11689v1), Corollary 3.2 and proof of Claim 4.1. The two-variable entropy inequality uses the golden-ratio constant in reciprocal notation.
- **Long26:** Christopher D. Long, *Small members of union-closed families on fifteen points*, [Hexagon 2612.01187v1](https://hexagonmath.org/pdf/2612.01187v1), 10 December 2026, §§2 and 4, especially (1) and Lemma 3 on pp. 2–3. The row deletion, projection and independent-union arguments are used here at variable ground size with proofs given. The finite numerical certificates play no role.

- **Long26b:** Christopher D. Long, *Frankl-completeness of linear set systems*, [Hexagon 2612.01186v1](https://hexagonmath.org/pdf/2612.01186v1), 10 December 2026, Theorems 1 and 2, §§3–4. The linear $`k`$-uniform sufficient condition applies to every ordinary union-closed extension, with the exact threshold in the regular case.

- **Knill94:** Emanuel Knill, *Graph Generated Union-closed Families of Sets*, [arXiv:math/9409215v1](https://arxiv.org/pdf/math/9409215v1), Theorem 3.1, p. 11. The unweighted assertion for edge-generated families in the intersection-closed formulation.
- **HG26:** *Solved conjectures*, [Lean verification checkpoints, part 2](https://itsdavis.com/solved-conjectures/docs/lean-checkpoints-2/), “Complete Frankl high-girth frequency theorem”, source revision `f421f4434ffc8117a57a14b99c19818e76dcfd8e`, theorem `FranklHighGirth.high_girth_generator_frequency`. Reports a bound of $`0.518208`$ at each point for $`k`$-uniform generators, $`k\ge3`$, with three occurrences per point and incidence girth at least sixteen.

- **Davis26:** Cinna Davis, [*Point frequencies for generators with large incidence girth*](https://itsdavis.com/solved-conjectures/results/frankl-generator-families/high-girth/), section “Counting by canonical generator selections for large generators”, displayed [source revision](https://github.com/1337isnot1337/solved-conjectures/commit/c68431b525b20a8c3e3fe25e4a73da8c35b051bf) `c68431b525b20a8c3e3fe25e4a73da8c35b051bf`. Reports a lower bound of $`0.657`$ at every point for linear $`k`$-uniform generators, $`k\ge15`$, with exactly three occurrences per point.

- **BS13:** Henning Bruhn and Oliver Schaudt, *The journey of the union-closed sets conjecture*, [arXiv:1309.3297v2](https://arxiv.org/pdf/1309.3297v2), §3.1, Conjecture 1 and Theorem 2, pp. 5–6. Ordinary lattice equivalence. Also Theorem 21 and §6.4 on Reimer’s average size theorem.
- **Rodaro12:** Emanuele Rodaro, *Union-Closed vs Upward-Closed Families of Finite Sets*, [arXiv:1208.5371v2](https://arxiv.org/pdf/1208.5371v2), 13 October 2012, §3, Corollary 1 and Proposition 2. Rising rows and disjoint intervals, used for comparison in the [mixed pair proof](manuscripts/mixed-upward.md).
- **V04:** Theresa P. Vaughan, [*Three-sets in a Union-Closed Family*](https://combinatorialpress.com/article/jcmcc/Volume%20049/vol-049-paper%206.pdf), J. Combin. Math. Combin. Comput. **49** (2004), 73–84, Theorem 2.21, pp. 81–82. Three distinct triples through a common point suffice for the ordinary conjecture.

- **Ho26:** Boon Suan Ho, *A generalization of Boppana's entropy inequality*, [arXiv:2601.19327v1](https://arxiv.org/pdf/2601.19327v1), §2, (7)–(8) and §3, Lemma 4. The logarithmic mean identity for the derivative test.

- **BB07:** Paul Balister and Béla Bollobás, *Projections, Entropy and Sumsets*, [arXiv:0711.1151v1](https://arxiv.org/pdf/0711.1151v1), §5, Theorem 7, pp. 9–10. Uniform covers for the sum of finite sets in a commutative semigroup, using lexicographically first representatives.

## Verification limits

The decimal bounds reported in [CS26], [Peng26], [Ast26], [CZ26], and [YZ26]
are cited as statements of their specified versions. Their computational
supplements or formal developments were not replayed for this collection.
The theorem statements and proof descriptions are linked above so readers can
distinguish each reported bound from the verification evidence available
here. The [Peng26](https://hexagonmath.org/2612.00255v1) paper supplies both
the regularization input used by the balanced-family argument and the
unrestricted entropy-coupling criterion discussed in
[causal unions](manuscripts/causal-unions.md). Its Lean development was not
replayed here.

The cited statements from [Hu17] and [CL22] provide inputs to the projection
and entropy arguments. The [Long26] finite-case computations are not used in
the proofs here. The [Long26b] comparison concerns Frankl-completeness of a
generating system, a stronger property than the frequency bound for its own
generated family. The proof in
[linear generators](manuscripts/linear-generators.md) is independent of that
comparison.

The [HG26](https://itsdavis.com/solved-conjectures/docs/lean-checkpoints-2/)
statement reports a fully Lean-verified high-girth frequency theorem. This
collection cites it for scope comparison; its Lean development was not
replayed here. The [Davis26](https://itsdavis.com/solved-conjectures/results/frankl-generator-families/high-girth/)
counting argument is likewise cited as a comparison. The local product proof
includes its own argument, and no Lean verification is claimed for that
comparison. For linear $`k`$-uniform systems with exactly three
occurrences per point and $`k\ge15`$, the local-product estimate
$`0.818`$ and the Davis estimate $`0.657`$ apply under the same
hypotheses; the former is stronger in that overlap. No Lean verification of
either comparison was performed here.

The graph and three-generator arguments do not use [Knill94] or [HG26] as
inputs. The mixed-pair proof includes its own derivation for the rising
intervals compared with [Rodaro12]. The lattice application uses
[V04, Theorem 2.21](https://combinatorialpress.com/article/jcmcc/Volume%20049/vol-049-paper%206.pdf)
as a published input; the preceding lemmas in that paper are not re-proved
here. The sparse entropy proof gives the required estimates directly, and the
random-family proof includes its own two-position projection bound in the
commutative-semigroup setting of [BB07].
