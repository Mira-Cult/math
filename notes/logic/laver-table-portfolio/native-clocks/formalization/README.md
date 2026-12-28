# Supporting Lean proofs: finite controllers and relative majorization

These three Lean modules form a complete standard-library source closure. They formalize **generic** finite numerical descent controllers and bounds for typed primitive-recursive expressions relative to an oracle. They do not formalize the entire native Laver clock or HF ordinal calibration.

## Replay

Install Lean 4.36.0 (the toolchain used for this replay) and run:

```sh
sh check.sh
```

The checker builds `BoundedCountdown.lean`, `RelativeCountdown.lean`, then `RelativeMajorant.lean` with trust level zero and warnings as errors. The source predates the renaming of two standard-library lemmas, so only the deprecated-name linter is disabled. Nothing disables kernel proof checking. The replay printed 24 axiom reports, containing only `propext`, `Classical.choice`, `Quot.sound` or no axioms. No Mathlib dependency, precompiled proof object, or Lean `sorry` is supplied or required.

| Declaration / file | Mathematical statement and exact scope |
|---|---|
| `BoundedCountdown.Codes` | Abstract decidable validity and total transitive comparison on valid numerical codes. The comparison need not be antisymmetric on raw codes. |
| `BoundedCountdown.select_none`, `select_some`, `spec_unique` | Finite scan finds the greatest comparison class among eligible codes with least numeric representative; reports absence exactly. |
| `BoundedCountdown.next_some`, `next_none`, `run_strict`, `covered_domination`, `covered_domination_from_class`, `universal_halt_iff` | Greedy countdown mechanics and equivalence with absence of bounded descending streams given the stated validity, coverage and comparison assumptions. |
| `RelativeCountdown.RPR`, `stream_admitted`, `universal_halt_iff_relative` | Typed finite primitive recursion and composition with one unary oracle; finite countdown operations have relative primitive-recursive codes under explicit comparator pins. |
| `RelativeMajorant.every_term_bound`, `unary_coverage`, `fastCode_eval` | Every typed RPR expression has a finite majorant level. The hierarchy starts with a cumulative numerical envelope of the oracle, **not** the matched inverse-cap envelope of the paper. Fixed-level expressions have actual RPR codes. |
| `RelativeMajorant.fast_controller_admitted`, `fast_controller_iff` | Generic hierarchy-controlled clock equivalence given the pins; not a native-gap, BH, order-type, HF-envelope or reflection theorem. |

The source hashes are:

```
236ae33a218b8ba553710fec86b1333a85c5683a0919085ad25ad01c570be9d6  BoundedCountdown.lean
57adddb1379f7ab72393dbd9055c89d38a3a6aa076638edccd6d2e44de69bbb4  RelativeCountdown.lean
7acbfb7383836b24779dccb722755b9602b15f53be815dd625685dd0954cec7b  RelativeMajorant.lean
```

The **paper proofs** give the specialized matched-cap argument, the concrete native or HF comparison, and the actual ordinal calibrations. The Lean results above support the generic arithmetic machinery but do not establish those specialized premises. In particular the presence of `RPR` and its evaluator is not a proof of raw numerical universal primitive-recursive evaluation.
