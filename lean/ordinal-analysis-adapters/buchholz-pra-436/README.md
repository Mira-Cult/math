# Buchholz arithmetic in primitive recursive arithmetic

Optional adapter for the actual numerical Buchholz comparison and packed principal-pair predicates used by the finite-ID source proofs. The lexicographic recursion equations, irreflexivity and transitivity hold in **arbitrary PRA models** by strong Boolean induction on numerical codes, not by external induction on standard decoded terms.

The endpoints `compareIrreflDerives`, `compareTransDerives`, `pairCrossDerives`, and `pairSameDerives` are literal object-PRA derivations over the existing exact PR programs. The latter two use the actual packed tag 12 pair graph and tag 2 principal comparator. They are not statements of well-foundedness or finite-cut TI. Relational PA graph transfer and the further finite-ID arithmetic leaf roster are separate obligations.

## Generator and legality arithmetic

`GeneratorCourse` proves the exact two-parameter packed course-table equations for the distinct first-generator and full-generator scanners. `GeneratorLegality` proves actual generator bounds, threshold monotonicity, nested-generator closure, and equivalence of the actual OPR check to the generator comparison condition. `LegalModel` supplies the exact recursive legality and the first-generator legality theorem.

`GeneratorPRA` exposes literal object derivations of all the generator, code-bound, threshold and nested-generator formulas of the finite-ID `RowStructuralArithmetic` module, with the original numerical functions and packed tags 13/14. No well-foundedness hypothesis is used. Transfer to the relational PA graph-formula syntax remains separate.
