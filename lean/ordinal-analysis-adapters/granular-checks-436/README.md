# Granular adapter checks (Lean 4.36.0)

This consumer imports five existing public adapter packages and uses
the new individually named contracts to construct 28 checked
projection witnesses. Run `lake build` in the complete public repository checkout. Axiom reports are reproduced
by `lake env lean --trust=0 -DwarningAsError=true -DElab.async=false OrdinalAnalysisAdaptersGranular436.lean`.

The individual checkmarks in the [matrix](../GRANULAR_MATRIX.md) link
to the actual named projection declarations. Clock checks concern the
same valid-history comparison; source admission, guarded normalization
target, caller-selected editor, resource wallet and paid dial remain
separate profiles. No blanket full-controller theorem or new PRA
derivation is inferred from the projections.
