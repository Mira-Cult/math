# Conventional ordinal-operator benchmarks

The full finite-order arithmetic norm has an exact higher-type
order-operator characterization in the research edition. The following
independently defined classical cases and structural restrictions provide
more specific tests. A benchmark is not a claim that the whole target
theory has been analyzed in that particular notation.

| Target or construction | Ordinal/value | Scope of calibration and justification |
|---|---|---|
| PA / ACA₀ Cantor normal forms | ε₀ | Exact classical notation. Kernel-checked [first-order semantics, least closure and derived primitive expansion](pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/ConventionalCNF.lean). Uniform coded exponentiation preservation in ACA₀ is the classical [Hirst theorem](https://doi.org/10.1016/0168-0072(94)90076-0); the literal object-calculus realization is separate. |
| ATR₀ Veblen notation | Γ₀ | Exact classical ordinal. [Literal effective Veblen carrier and operations](veblen-436/README.md); source-calculus proof transformation is a separate capability. |
| Π¹₁-CA₀ ordinary finite-index Buchholz limit | ψ₀(Ωω) | Exact classical ordinal identification; [ordinary collapse and finite-support effective presentation](buchholz-mathlib-436/README.md), literal fixed finite-cut source proofs in [Buchholz Π¹₁ source adapter](buchholz-pi11-proof-436/README.md). A separate parameter-free typed reader fragment attains it; this is not a literal all-play restriction of the physical clock. |
| Physical clock at widths 0–3 | ω | Exact full and prompt tree ranks at every grade, by finite canonical replay of all legal choices; mathematical proof, concrete transition replays. |
| Physical clock at widths ≥4 | ≥ω^ω | Lower bound at each such width via actual accumulation of later query gates; not an exact rank. |
| Ordinal-indexed Buchholz hierarchy | f(ν) = ψ₀^ν(Mν) | Independent ordinal-indexed finite-support normal function; the anchors at 1, ω and ω+1 agree with ordinary ε₀, Π¹₁-CA₀ and IDω conventions. Paper proof uses [Freund–Rathjen's fixed-point well-ordering principle](https://doi.org/10.1007/s00029-023-00879-2). |
| Bounded dynamic-cardinal BH cuts | ψ₀(Φ₁(0)) | Exact supremum of the independently defined cut family, each fixed member provably WO in Π¹₁-TR₀. The connection to the published ordinal expression uses [Rathjen Part I, fixed-cut theorems](https://eprints.whiterose.ac.uk/id/eprint/76751/1/Diss.pdf); the paper-level result does not rely on the announced full norm upper from Part II. |
| Choice-free cardinal-Veblen family | ψ₀(Γ₀^Φ) | Exact independent classical type. The full normal-form system is provably WO in Π¹₂-CA₀ without dependent choice, by the maximal distinguished-universe proof and Σ¹₂ comprehension. This is strictly below the norm of Π¹₂-CA₀, not its exact ordinal. |
| Monomorphic finite simple-type pure Orbit | <α₂ | Actual ordinary compositional positions embed in a common independently generated Γ₀-indexed hereditary order, provably WO in Z₂. Bound is uniform across all finite simple types; not an exact norm for the fragment. Finite acyclic universal-specialization expansions share that upper bound. |
| Impredicative pure Orbit | > common monomorphic bound, <α₂ | One fixed closed expression builds a Church ordinal tree of value Γ₀+1 and folds it at operator type; independent hereditary-stage comparison proves the strict ordinary-value escape. No global effective conversion from every Church tree to conventional codes is asserted. |
| Full finite-order arithmetic | αₖ, αω | Exact operational and algebraic calibrations and independent higher-type pure order-operator characterization. A single ordinary trace-indexed collapsing function now has exactly the ordinary interval [0, αₖ) at each grade and [0, αω) in the union, with effective canonical comparison, coherent fixed cuts and effective width embeddings. Eliminating the independently generated higher-order trace alphabet into a fixed traditional cardinal/Veblen basis remains a narrower research objective. |

The paper-level proofs of the new classical and simple-type benchmarks are
presented in the [finite-order arithmetic research edition](../../notes/logic/arithmetic-clock-calibration/ordinal-analysis-edition/ordinal-analysis-research-edition.pdf), Article 4 Sections 14–15 (and Article 2 for physical widths). See also
[the individual capability guide](CAPABILITY_GUIDE.md),
[the matrix](GRANULAR_MATRIX.md), and
[the negative controls](OBSTRUCTIONS.md). Do not count a benchmark as a
whole-analysis instance of a stronger capability merely because it gives
a strict lower bound inside the same theory.
