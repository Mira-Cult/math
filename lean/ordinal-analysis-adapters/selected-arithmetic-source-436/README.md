# Finite arithmetic source comparator cofinality

A concrete family of primitive-recursive well-orders, using the published PA
hereditary exponential-list coding. Each fixed depth alphabet is padded by
invalid raw codes in numerical order before the valid codes. Its ordinal
type lies between the finite omega tower and omega plus that tower, below
epsilon-zero; the exact supremum of the family is epsilon-zero.

The source proof is not a proof listing. It has a case distinction:
an invalid value in the range of a putative descending stream has a least
natural witness, and the next value is smaller and still invalid, by the
literal object-PRA comparator laws. In the absence of invalid values, an
arithmetic comprehension instance produces the range of the stream, and
the fixed finite alphabet minimum theorem yields a contradiction at the
next stream value. Source induction in this proof is arithmetic; finite
height induction at the meta level supplies each individual theorem.

Checked endpoints (namespace OrdinalAnalysisAdaptersSelectedArithmeticSource436):

* towerComparatorExact, towerWO, towerLower, towerUpper, towerStrict,
  towerCofinal, towerSup: actual all-raw-code PR comparator meaning and
  ordinary exact cofinality.
* legalComparison, invalidComparisonRetainsInvalid,
  invalidComparisonNatural: literal object-PRA derivations, via arbitrary
  model proofs and the original PRA completeness theorem.
* Stream.withRow, Stream.withRange, Stream.withNextLower: literal original
  ACA0 stream reasoning with the explicit, parameterized PR pairing program.
* alphabetAt, invalidRangeContradiction, validRangeContradiction:
  literal source proofs for fixed finite height.
* noDescendingDerives: every fixed comparator has an original ACA0 proof
  that no total stream is descending, in the arithmetic beta graph
  representation, for any specified PR pairing program.
* stockNoDescending: actual original raw Stock checker proof-data
  existence, empty numeric/set context, exact arithmetic-comprehension
  admission gate, for the translated modern arithmetic graph sentence.

This package does not yet provide the exact old least-closed-set graph
source sentence accepted by the legacy reader compiler; nor does it provide
the PA first-order graph-catalogue proof or a PR proof printer. The separate
selected compiler upper bound and exact reader rank interface are not changed.
No selected-compiler cofinality is claimed as kernel-checked here.

Build with Lean 4.36.0 and lake --wfail build.
