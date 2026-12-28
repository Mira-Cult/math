# Native ordinal clocks and controlled descent in Laver tables

[Paper (pdfLaTeX source)](paper/paper.tex) · [PDF](paper/paper.pdf) · [Supporting Lean source and replay](formalization/) · [Finite table verification](verification/verify_native_rows.py)

The paper constructs canonical finite-color Bachmann–Howard term orders from the ordinary Laver rank-gap action, proves their joint maximal invariant is the small Veblen ordinal under ordinary period unboundedness (LT), and gives a finite retained-row clock with a relative primitive-recursive well-foundedness calibration. It also gives an arithmetic separation and carefully scoped one-way reflection bounds.

## What readers can check

| Paper result | Proof or source |
|---|---|
| Ordinary marked growth and finite support bands | Section 2; explicit ordinary row recurrence, Biane's threshold and maximal-word results, two pure-predecessor applications and finite population bound. The finite seed rows and deposit checks are executable in `verification/verify_native_rows.py`. |
| Theorem 1.1, exact small Veblen supremum | Section 3, including Freund's canonical fixed-point comparison, Schmidt's ranked-tree upper and full priority-band lower via finite-arity Veblen normalization. Paper proof, not a Lean theorem. |
| Theorem 1.2, exact clock / relative PRWO | Sections 4–5: greatest predecessor, finite rank realization, dynamic markers and matched-cap lex counters. [Generic Lean finite controller](formalization/) checks the abstract finite-code scan and typed relative-PR machinery; the actual clock and its order are established in the paper. |
| Theorem 1.3, arithmetic separation | Section 6: conditional on actual LT; explicit compatibility of Avigad's finitary reductions with the external total oracle model and the graph axiom discharge. Paper argument, not a checked object-PA proof compiler. |
| Uniform checked calibration and feedback | Sections 7–8: explicit finite compilation guard; disjoint sum of SVO type; numeric receipt-depth argument and one-way reflection bounds. Paper proof. No equivalence with a named reflection theory or stronger set-theoretic hypothesis. |

## Finite verification

Run `python3 verification/verify_native_rows.py` using only the standard library. It builds exact backward fundamental rows by strict terminal descent; checks the two full small seed rows (A_7,A_9) used for the strict square witness; checks the explicit eight-entry deposit row at odd (r=3,5,7,9,11); and checks the marked geometric inequality in widths 2 through 13. The last two checks are finite corroboration, not the proof of the uniform results (given in the paper using Biane's results and the finite local predecessor argument).

## Formalization scope

The three-source generic Lean closure is reproducible in [formalization/](formalization/README.md), and does not assert the native comparator, priority-band construction, the marked geometric theorem, the actual matched (h) control, the SVO theorem or the object-PA reflection statements. This release includes the mathematical proofs and finite data, not a Lean formalization of the complete paper.

The exact manuscript source is standalone, built with two pdfLaTeX passes. The PDF is not a proof certificate.
