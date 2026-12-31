# Fixed-width Arrow Floor ACA₀ well-foundedness dictionary

Imports the original ACA₀ certificate checker and the actual arrow-only
physical graded clock proof. For each externally fixed width d,
`fixedWidthObjectWF d` instantiates the shared `ObjectWF` structure with the
all-N primitive-recursive padded order `ArrowFloor.program d`, exact standard
semantics of the shared `wfF` formula, and an accepted source certificate.

`fixedWidthBaseProof` chooses an actual finite certificate using the existing
complete checker theorem. This is a proof-existence materialization, not a
primitive-recursive proof printer. `fixedWidthMeaning` and
`fixedWidthObjectWF` do not certify an internally uniform all-width
well-order or a Mathlib epsilon-zero upper bound.
