# Controlled descent in hereditarily finite extensions of Laver algebras

[Paper (pdfLaTeX source)](paper/paper.tex) · [PDF](paper/paper.pdf) · [Supporting generic Lean source](../native-clocks/formalization/README.md)

The paper defines actual coherent finite meet-decorated Laver algebras and studies their finite hereditary descriptors. The joint maximal order types are exactly `epsilon_(omega^omega)`, `phi_2(0)`, and `phi_2(omega)` for the mixed-dimensional, iterated-atom-type, and recursive lexical-stack families respectively. These are ordinal invariants of the specified finite-term orders, not proof-theoretic ordinals of named axiomatic systems or of the unrestricted inverse limit.

## Proof guide

| Paper section / result | Evidence |
|---|---|
| Sections 2–3, finite LL and mixed HF carrier | Finite equations, mixed atom/set comparison, recursive meets, joins, depth and width projections. |
| Main Theorem 1.1, Sections 4–7 | Explicit comparison-reflecting maps using Freund's construction, residual rank bounds using the leaf-labelled tree order of Chopra–Pakhomov, isolated marker and recursive lexical block arguments. |
| Section 8 frontier upper | Full finite cap frontier scan and strictly decreasing natural-sum residual rank; handles the partial quasiorder rather than using a greatest linear predecessor. |
| Section 8 lower and Appendix A | Under ordinary LT and the paper's finite syntax/relative evaluation-receipt conventions, exact numerical matched-cap majorization and canonical unary Cantor-list padding. The marked geometric bound is proved directly in Section 8 from the pure-predecessor and threshold calculations. |
| Section 9 arbitrary-control full WO | Separate result allowing an arbitrary set-coded monotone control; not claimed equivalent to termination under the one fixed native growth function. |

The complete mathematical proofs are in the TeX paper. Generic typed relative-PR expression and majorization proofs are separately kernel checked in the [supporting Lean closure](../native-clocks/formalization/README.md); they do **not** formalize the HF quasiorder, residual compiler, matched-envelope specialization, or relative-PRWO equivalence in object PA. The paper-level ordinary-LT arithmetic argument is therefore not labeled as a Lean theorem.

For finite ordinary row computations used also in the native-clock paper, see the [verification script](../native-clocks/verification/verify_native_rows.py). This checks small literal rows and samples of the geometric bound only; the all-width bound has its own mathematical proof in the papers.

Build the standalone paper with two pdfLaTeX passes. No PR universal evaluator or stronger large-cardinal or reflection equivalence is asserted.
