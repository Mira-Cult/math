# Typed query calculus

An independent finite-kind polymorphic term language with a natural-number query operation, selected evaluation steps, checked finite step codes, and checked one-query macro receipts (including the private silent suffix). The generic macro receipt does not require a particular algebra, numerical proof calculus or normalization proof.

`import TypedQueryCalculus`, or import [NativeLongAskSyntax](NativeLongAskSyntax.lean), [NativeLongAskStepCheck](NativeLongAskStepCheck.lean) and [NativeLongAskMacroReceipt](NativeLongAskMacroReceipt.lean) separately.

No local dependencies. Clean standalone Lake build passed on Lean 4.36.0. The [arithmetic bridge](../laver-arithmetic-bridge/README.md) supplies the theory-specific typing and proof-generation arguments.

Original Lean source is MIT licensed under the [repository policy](../../LICENSE.md).

The `OrderGradedTyping` and `OrderGradedFormation` modules track admitted kinds through exact higher-type joins and both legal type-beta conversion directions. `OrderTraversal` constructs a grade-preserving tagged traversal of independently specified pure order operators. `OrderTraversalShape` proves exact selected-step lifting after annotation erasure. Traversal is not part of the pure order grammar.
