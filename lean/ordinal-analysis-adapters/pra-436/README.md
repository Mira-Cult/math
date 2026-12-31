# Literal quantifier-free PRA source calculus

This profile instantiates the actual existing [PRA calculus](../../pra-logic/PRALogic/Derives.lean) and its [arbitrary-model completeness](../../pra-logic/PRALogic/Completeness.lean). A judgment contains its local assumptions and conclusion. Plain object derivability is exactly semantic consequence in every PRA model, not only standard arithmetic. The standard model instance also gives standard soundness and consistency.

The adapter registers separate exact ImplicitObjectSoundness and ImplicitObjectCompleteness dictionaries. This is a Prop-valued judgment presentation, not a purported executable proof checker, numerical proof printer or proof that arbitrary host truths are PRA theorems.

Lean 4.36.0: lake build passed 87 jobs; the adapter separately passed trust-zero with warnings as errors, with five standard-only axiom reports.
