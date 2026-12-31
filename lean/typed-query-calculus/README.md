# Typed query calculus

An independent finite-kind polymorphic term language with a natural-number query operation, selected evaluation steps, checked finite step codes, and checked one-query macro receipts (including the private silent suffix). The generic macro receipt does not require a particular algebra, numerical proof calculus or normalization proof.

`import TypedQueryCalculus`, or import [NativeLongAskSyntax](NativeLongAskSyntax.lean), [NativeLongAskStepCheck](NativeLongAskStepCheck.lean) and [NativeLongAskMacroReceipt](NativeLongAskMacroReceipt.lean) separately.

No local dependencies. Clean standalone Lake build passed on Lean 4.36.0. The [arithmetic bridge](../laver-arithmetic-bridge/README.md) supplies the theory-specific typing and proof-generation arguments.

Original Lean source is MIT licensed under the [repository policy](../../LICENSE.md).

The `OrderGradedTyping` and `OrderGradedFormation` modules track admitted kinds through exact higher-type joins and both legal type-beta conversion directions. `OrderTraversal` constructs a grade-preserving tagged traversal of independently specified pure order operators. `OrderTraversalShape` proves exact selected-step lifting after annotation erasure. Traversal is not part of the pure order grammar.

## On-demand exact finite formation pools

[`OrderFormationFast`](OrderFormationFast.lean) provides structural type-pool
membership (`typeMemberFastExact`), the exact same signature gate
(`fitsFastExact`), and recursive pool sizes (`poolSizeExact`).
`poolAtExact` obtains an arbitrary original type-list entry by arithmetic
random access, retaining duplicate entries and original order. `rawAtExact`
does the same for the actual raw rule alternatives, and `checkedRawSliceExact`
streams a requested finite interval and filters it by the original rule
checker. No full pool is allocated by these operations. These are exact
projections of the original grammar; a bounded slice is not the entire
stage. The full uncompressed aggregate still has enormous worst-case size.
