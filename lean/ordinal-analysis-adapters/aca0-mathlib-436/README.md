# ACA0 with one fixed extra axiom: numeric checker adapter

The `OrdinalAnalysisAdaptersACA0Fixed.rawProofCheck` dictionary instantiates
the neutral `Capability.Realization.RawProofCheck` contract using the
existing serialized primitive-recursive `NumericABI` and its exact Cantor
pair decoder. The proof and judgment use the original canonical self-delimiting
codecs. On every raw input, the numerical output is one if and only if the
decoded original proof is accepted for the decoded original judgment.

The serialized PR index is chosen from a proved existence theorem;
no particular materialized numeric index is claimed in this module.
The checker is for each fixed extra axiom, not the separate no-extra
ACA0 profile. No ordinal calibration, PRA reduction, or independent
theory consistency assertion is included.
