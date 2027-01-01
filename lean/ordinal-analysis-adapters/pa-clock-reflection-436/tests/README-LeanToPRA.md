# Optional Lean-to-PRA compiler acceptance test

`LeanToPRAAcceptance.lean` imports the already built sibling
`lean-to-pra` library and this reflection adapter. It is intentionally
not imported from the adapter's production root and requires no reverse
dependency from the generic compiler to ordinal analysis.

With the two packages and their dependencies built under Lean 4.36.0,
supply both packages' `lake env` Lean object roots (and this adapter's
dependency roots) in LEAN_PATH, then run
`lean -DwarningAsError=true tests/LeanToPRAAcceptance.lean`.

The test invokes the normal model-theorem reifier on the actual
`stopModelB` and `clockProofIndexAcceptedWith` theorems. Their generated
literal formulas are proved definitionally equal to the original
`stopDerivesB` and accepted-clock judgment. No model-level invariant is
postulated or bypassed.
