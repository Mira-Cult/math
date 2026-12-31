# Buchholz arithmetic in primitive recursive arithmetic

Optional adapter for the actual numerical Buchholz comparison and packed principal-pair predicates used by the finite-ID source proofs. The lexicographic recursion equations, irreflexivity and transitivity hold in **arbitrary PRA models** by strong Boolean induction on numerical codes, not by external induction on standard decoded terms.

The endpoints `compareIrreflDerives`, `compareTransDerives`, `pairCrossDerives`, and `pairSameDerives` are literal object-PRA derivations over the existing exact PR programs. The latter two use the actual packed tag 12 pair graph and tag 2 principal comparator. They are not statements of well-foundedness or finite-cut TI. Relational PA graph transfer and the further finite-ID arithmetic leaf roster are separate obligations.

## Generator and legality arithmetic

`GeneratorCourse` proves the exact two-parameter packed course-table equations for the distinct first-generator and full-generator scanners. `GeneratorLegality` proves actual generator bounds, threshold monotonicity, nested-generator closure, and equivalence of the actual OPR check to the generator comparison condition. `LegalModel` supplies the exact recursive legality and the first-generator legality theorem.

`GeneratorPRA` exposes literal object derivations of all the generator, code-bound, threshold and nested-generator formulas of the finite-ID `RowStructuralArithmetic` module, with the original numerical functions and packed tags 13/14. No well-foundedness hypothesis is used. Transfer to the relational PA graph-formula syntax remains separate.

## Native word and sector arithmetic

The model-generic `descendingTest` lemma justifies a quantifier-free arithmetic induction with changing auxiliary registers by transporting a failed test down a primitive-recursively decreasing measure. This supplies the exact native/packed word inverse equations, append, repeat, length, drop, membership and prefix equations.

`SectorModel` proves principal-sector bounds by the actual native comparison; `DecomposeModel` and `SplitModel` prove the exact Skolem-producing prefix decomposition and leading-repeat split. These results hold even in nonstandard PRA models. `WordPRA` and `SectorPRA` use the actual finite-ID source matrices and substitution of the exact numerical witness programs. The resulting derivations are literal object PRA. They do not assert the relational PA or Pi11-CA0 closure until the graph-formula interpretation is separately applied.

`TraceReady.lean` proves exact uniform coverage of the actual finite
Buchholz cut proof's arithmetic roster: every numerical instance of
`finiteCutProofTrace m k hm P` belongs to the 33 explicitly verified
formula families (`ArithmeticReady`). The theorem covers arbitrary
finite parameters and predicates, including the recursive row and sector
proofs; it is not a claim about sampled traces or arbitrary true
arithmetic formulas. This establishes the exact arithmetic inventory,
not by itself the translation from these literal PRA matrices to the
named second-order graph formulas.
