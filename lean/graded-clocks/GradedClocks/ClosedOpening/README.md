# Online closed-interface physical clock restriction

Import `GradedClocks.ClosedOpening` to use the parser, local interface
checks, actual physical transition specialization, and exact projection
theorems. The underlying execution is `Aperture.Graded.step` on
`Rules Plan (Stencil 0)`, not a second simulator. The extra data in
physical boxes are the local Build body plan and stored wire stencils.
No proof, script of future Build choices, or ordinal appears in
acceptance. At every reentry the local choices are fresh. The
restricted board has a terminal refused Build, excludes a noncanonical
Wire digit, and preserves every Ask digit.

## Interfaces and checked endpoints

- `Scope.lean`: parameter-free scope, renaming and substitution.
- `Interfaces.lean`: closed binders, stored folds, interface parser,
  wire generation, bounded local plans and mask checks.
- `Relabel.lean`: generic structural erasure of nested old physical
  captures and payloads, exact local step commutation.
- `Arrow.lean`: the actual arrow-only raw transition restriction.
- `Board.lean`: augmented physical transition rule and executable
  word admission. `Plan.buildPoolLength` and `Plan.buildMismatch`
  enforce exact declared/runtime pool length. `everyAnswer` preserves
  every numerical reply, `refuse` handles rejected Builds.
- `Projection.lean`: `Relabel.same` is specialized by
  `Port.forward`, `Port.shadow` and `Port.original`; every accepted
  word is an original grade-zero physical history with exactly the
  same digits. `Port.included` proves monotonicity in ordinary
  universal depth, while `Port.parts` checks prefix closure.
- `Examples.lean` (optional import): `Port.livePlay` and
  `Port.firstGain` verify a literal polymorphic 52-move play, every
  reply, and its exclusion by level zero. `Port.Twice.depend`
  verifies a stored function with different allowed body choices
  on its two reentries, depending on the earlier reply.

The proof that every fixed board history order is well-founded in
`Π¹₁-CA₀`, the finite-`ID` sandwich, the cofinal lower placement, and
the exact classical rank of the proof-free Veblen witness belong to
the mathematical analysis. This release checks the actual executable
word rule, arbitrary decorated transition projection and the two
literal examples. It does not claim a separate raw-code PR AST proof,
the literal object-theory well-ordering derivation, or a formal proof
of the ordinal calibration.

The original local projection development has been consolidated by
mathematical role into seven modules, with current namespaced imports
and the exact pool-length guard. All eight module roots (including
the optional examples and umbrella) replayed with Lean 4.36.0
(commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) under
`-DwarningAsError=true`; the recorded endpoint axioms are only
`propext`, `Quot.sound`, and `Classical.choice`.
