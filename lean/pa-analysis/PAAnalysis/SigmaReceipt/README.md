# Numerical receipts for the original PA Σ₁ grammar

The two verifiers are actual primitive-recursive ASTs (`PR 3`).
Their inputs are the canonical formula number `PALogic.Spec.PA.NumericSyntax.encodeFormula`, an arbitrary packed numeral environment, and a receipt number. The source formula constructors are the original PA constructors (including the existing definitional expansions of conjunction, disjunction, existential and bounded universal quantification).

The receipt tree stores the original raw formula number and numeral environment at each node. Rule tags identify literal inference shapes; all payloads remain in the ordinary Cantor/word encoding. A syntax-only child proves grammar membership without requiring a true formula. This matters for a false disjunct and for a bounded universal with bound zero. A truth existential stores a numeral witness and checks the full finite-map environment update, including missing variables and trailing-zero padding. A truth bounded universal stores a finite list of child receipts of exactly its evaluated bound, and verifies every child at the corresponding updated numeral environment. All prior-table references must be strictly earlier than the containing receipt number, even under a bounded loop. Therefore the verifier uses a finite course table compiled to PR, not an evaluation/normalization oracle. The size of the receipt and the course table is not asserted efficient.

## Checked results

Import `PAAnalysis.SigmaReceipt.SigmaReceiptComplete`.

In `PALogic.Spec.PA.NumericSyntax.SigmaReceipt`:

- `verifyPR : PR 3` and `syntaxPR : PR 3` are the literal truth and syntax receipt checks.
- `verifySound` applies to every numerical input and accepted truth receipt.
- `truthReceiptExact f e` characterizes existence of an accepted truth receipt by existence of an original Σ₁ formula with canonical code `f` and its actual standard PA semantics in `termEnv (unpack e)`.
- `syntaxReceiptExact f e` similarly characterizes existence of an accepted syntax receipt by original Σ₁ grammar membership alone. It makes no truth requirement.
- `build` produces finite syntax receipts and proves truth-receipt existence by induction on the actual Σ₁ grammar. At a bounded universal, its finite roster is selected from the branchwise induction hypotheses.
- `envCheckExact` proves exact all-position environment update equivalence, for arbitrary packed numeral codes.

Both receipt-existence equivalences quantify arbitrary natural-number formula and environment codes; malformed formula numbers have no accepted receipt. Proofs use ordinary standard Lean axioms only. This package checks standard numerical semantics, not a literal arbitrary-model PRA derivation of the uniformly quantified reflection principle. The PA proof-admission program and weak-base reflection derivation are separate components.
