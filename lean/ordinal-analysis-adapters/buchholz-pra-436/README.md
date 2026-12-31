# Buchholz arithmetic in primitive recursive arithmetic

Optional adapter for the actual numerical Buchholz comparison and packed principal-pair predicates used by the finite-ID source proofs. The lexicographic recursion equations, irreflexivity and transitivity hold in **arbitrary PRA models** by strong Boolean induction on numerical codes, not by external induction on standard decoded terms.

The endpoints `compareIrreflDerives`, `compareTransDerives`, `pairCrossDerives`, and `pairSameDerives` are literal object-PRA derivations over the existing exact PR programs. The latter two use the actual packed tag 12 pair graph and tag 2 principal comparator. They are not statements of well-foundedness or finite-cut TI. Relational PA graph transfer and the further finite-ID arithmetic leaf roster are separate obligations.
