# Collapsing ordinal notation

Independent finite-support collapsing syntax and its initial-cut and boundary lemmas. This package imports no arithmetic proof calculus or source program language. It targets Lean 4.36.0 without Mathlib. The public surface syntax has natural constants and a single ψ constructor, with a configurable finite trace label and its supports.

```sh
lake update --keep-toolchain
lake build +CollapsingOrdinals:olean
```

Public imports and main declarations:

| Module | Main contents |
| --- | --- |
| [`CollapsingOrdinals.SingleBH`](CollapsingOrdinals/SingleBH.lean) | `SingleBH.Config.cutoff`, `levelBound`, `unionWF`, `masterCutIff`, `masterWF`: intrinsic initial slices and well-foundedness transfer. |
| [`CollapsingOrdinals.Syntax`](CollapsingOrdinals/Syntax.lean) | Literal two-constructor `SingleBH.Surface.Term`; exact inverse maps and comparison. |
| [`CollapsingOrdinals.Boundary`](CollapsingOrdinals/Boundary.lean) | `CollapseBoundary.Collapse.generatedIff`: abstract terminal collapse equals the generated initial interval. |
| [`CollapsingOrdinals.StagedBH`](CollapsingOrdinals/StagedBH.lean) | General finite-support comparator and legality kernel, reused at stage zero. |
| [`CollapsingOrdinals.TraceDecoration`](CollapsingOrdinals/TraceDecoration.lean) | Generic erasure/decoration transport. |

See the [mathematical notation and calibration](../../notes/logic/collapsing-ordinal-notation/README.md) and [arithmetic compiler](../finite-order-collapsing/README.md). The generic well-foundedness transfers take their explicitly stated semantic/cut hypotheses; the ambient set-theoretic collapse existence and exact finite-order strength are supplied by the mathematical proof.
