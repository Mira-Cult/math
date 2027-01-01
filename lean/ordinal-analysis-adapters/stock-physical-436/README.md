# Direct Stock physical termination acknowledgement

This adapter uses the original direct-empty Stock compiler `Walk.buildCode`,
not the paired false-sentence recoder and not a proof-output editor. Its
machine's view is the original accumulator's encoded physical state, seed,
and reverse history. The update rejects a zero instruction stack.

The source-indexed invariant consists of an admitted original proof and a
ready numerical prefix of its exact compiled body. The endpoint itself can
be terminal. Finished means the original admitted proof's seed has reached
a physically stopped view; it is not a returned normalized proof.

* `DirectStockPhysical.compileSpec`: exact original direct proof compiler.
* `DirectStockPhysical.progress` and `progressWitness`: actual physical
  driver step on a checker-accepted empty-sequent proof, using the original
  literal PRA legality theorem and the checked finite-prefix argument.
* `DirectStockPhysical.cannotFinish` and `nonfinishWitness`: accepted
  contradiction cannot reach an actual physical terminal acknowledgement.
* `DirectStockPhysical.ordinaryCompletion`: a genuine ordinary admitted
  noncontradictory `.botL` proof, its exact compiled entry, a finite actual
  quiet trace to a terminal acknowledgement, and the physical invariant
  still holds at the endpoint. This witnesses non-vacuity of finished.
  
The intrinsic source modules `PrimitiveDescent.Internal.DriverReady` and
`DriverTerminal`, and `OriginalSeedRecoder.Transport.DriverReady` and
`DriverRun`, prove all-stage readiness and actual raw non-stopping without
using host well-foundedness to derive contradiction. The separate
`PrimitiveDescent.Internal.DriverStops` uses physical clock accessibility
only to construct the ordinary reachable terminal witness.

No returned-proof normalization, proof-output terminal judgement,
interactive reply retention, or additional numerical calibration is claimed.

These two capability witnesses are host-level Lean theorems. The profile
has no claimed weak proof base; the literal PRA legality result is a
separate input to the mathematical readiness argument.
