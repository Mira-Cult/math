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


## Original least-set source representation

The legacy modules prove literal ACA0 derivability of the exact original
Stock well-order formula for every finite tower comparator. The arithmetic
beta representation is not a substitute for the original source language.
The proof uses arithmetic induction for membership of an arbitrary
closed set and arithmetic comprehension of the graph's paired image,
then proves the exact reserved-name formula equivalence for every PR
description. The source pairing is literally (i+r)^2+i, with a checked
injectivity proof in arithmetic, not the internal Cantor packing.

* Legacy.Representation: legacyBetaEqvAt proves both source implications
  for all primitive-recursive descriptions and arbitrary arities.
* Legacy.WOParity: exact named/scoped/raw original WO syntax correspondence;
  legacyWORawDerives carries a literal ACA0 derivation to actual original
  Stock proof data with the independently checked arithmetic gate.
* Legacy.ACACofinal: towerLegacyAdmitted gives an actual accepted original
  Stock proof at every tower. Together with towerSup this supplies the
  cofinal source family, not merely a cofinal abstract family of orders.
  The selected compiler rank transfer is checked separately in the
  original archived compiler ABI; no new proof of the compiler rank theorem
  or its PA first-order source admission is asserted here.
