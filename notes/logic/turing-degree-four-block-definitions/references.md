# Primary sources and verification scope

- Theodore A. Slaman and W. Hugh Woodin, [*Definability in Degree Structures*](https://math.berkeley.edu/~slaman/talks/sw.pdf). In particular: §§3–4 for exact coding and the arithmetic presentation and persistence theorems (Lemma 3.1.7 and Theorems 4.1.4, 4.1.7, and 4.4.3).
- OpenAI, [*Rigidity of the Turing degrees*](https://github.com/openai/math/blob/main/preprints/Rigidity-of-the-Turing-degrees-September-24-2026/paper.pdf), Theorem 1.1; see also the [scope of its Lean formalization](https://github.com/openai/math/blob/main/lean/docs/241.md). The numerical block bound and index compiler here are separate from that theorem.
- The [chart appendix](chart-compiler.md) gives the specific sources for strong minimal covers, arithmetic-in definability, and the other coding inputs. The [lower-bound proof](two-block-lower-bound.md) records the initial-segment and finite-extension inputs it uses.

The upper and lower arguments are ordinary mathematical proofs with internal independent checks. Neither the quantifier bound nor the effective compiler is claimed to be machine-checked or externally refereed. No claim is made that the optimal bound is four or that the formulas use few individual quantifiers.
