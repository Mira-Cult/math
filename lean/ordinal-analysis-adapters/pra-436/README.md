# Literal quantifier-free PRA source calculus

This profile instantiates the actual existing [PRA calculus](../../pra-logic/PRALogic/Derives.lean) and its [arbitrary-model completeness](../../pra-logic/PRALogic/Completeness.lean). A judgment contains its local assumptions and conclusion. Plain object derivability is exactly semantic consequence in every PRA model, not only standard arithmetic. The standard model instance also gives standard soundness and consistency.

The adapter registers separate exact ImplicitObjectSoundness and ImplicitObjectCompleteness dictionaries. The new [finite certificate adapter](OrdinalAnalysisAdaptersPRA436/Certificates.lean) checks every actual rule and child judgment, with exact soundness and completeness against the original Prop-valued derivation. [Certificate coding](../../pra-logic/PRALogic/CertificateCoding.lean) serializes the actual finite proof tree, judgment and formula; canonical host inverses use choice. This is an executable typed checker and serializer, not yet a literal PR raw-number checker or uniform numerical proof printer.

Lean 4.36.0: the new certificate logic, coding, and adapter modules and both merged umbrella roots passed trust-zero with warnings as errors. All reported axioms are standard Lean axioms.
