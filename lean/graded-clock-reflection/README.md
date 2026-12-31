# Graded clock reflection

Intrinsic controlled-reply termination and reflection for the numerical
graded-clock rule, using the original source-proof checker. This package
depends on the existing graded clock, original source recoder, and neutral
Stock provability libraries; it does not depend on Laver algebra or ordinal
adapters.

* Driver and Matrix: the fixed-grade and union controlled matrices, externally
  true for every seed (including malformed inputs), with the actual
  chronological word-prefix invariant.
* Henkin and StockUpper: a permanently legal raw run in an arbitrary source
  Henkin arithmetic quotient would be a definable descending graph. A
  source proof of the rooted width order yields a source proof of the
  represented controlled termination sentence.
* NextSort: `GradedClockReflection.StockUpper.nextSort g` is an accepted
  literal derivation of controlled termination at sort `g+3`.
* Consistency and WideSeed: arbitrary-model, literal controlled-termination
  implication from an actual legal native checker seed.
* NativeLower: `nativeWideSeed g` supplies that seed from the original
  `NativeComplete.checkedLegal` and the exact `rawPath01` theorem.
  `nativeImplicationStock g` gives a literal accepted source proof that the
  controlled sentence implies consistency for the exact native
  contradiction checker at every permitted source sort (in particular
  sort `g+2`).

* Threshold: `strictThreshold g` gives source nonderivability at
  sort `g+2` and literal accepted source derivability at sort `g+3`,
  with exactly the ordinary source consistency premise. It uses the now
  verified D1–D3 and diagonal of the exact represented native checker.

The represented computation uses the source's existing
least-relation PR formula; no syntactically arithmetical Π₂ formula bridge
is claimed here.

## Verification

All nine modules and umbrella were replayed with Lean 4.36.0 and
`-DwarningAsError=true`, using actual dependency objects at public
`758959da46ae9e6a96e8f4905ddf12b66160e561` and the independent
StockProvability overlay. The NativeComplete closure has 599 distinct
modules, of which 422 were additionally compiled in a strict replay
(2962.6 s, zero failures). All axiom reports contain only standard Lean
logical axioms. Lake 4.36 generated the local-package manifest and
resolved its dependency environment. No previous Article2 proof module
was imported by this overlay.
