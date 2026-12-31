# Native-query computability

Optional Mathlib companion for the proof-free portion of the verified native query compiler.

* `CanonicalCoding`: original historical ABI and canonical `Primcodable` instances for native terms, types and kinds.
* `RawSyntaxTasks`: actual finite relational worklist for total recursive raw renaming and type weakening, with exact code readback.
* `RawAssembly`: nine-constructor CPS recipe assembly, total recursive instruction-list interpreter, exact equality with the original dependent compiler, and a Mathlib `Nat.Partrec.Code` evaluator witness.

* `NumericalAssembly`: a primitive-recursive generator of actual Mathlib recursive codes assembling the original Church program for every literal PR syntax tree.
* `ChronologicalAssembly`: complete native reader assembly backend, including the actual prefix cache, query and first-failed-edge handling; `fullAssemblyHistoricalMachine` returns exactly the original historical `tCode` from a serialized comparator and checked CPS instruction list.

The compiler's Stock derivation-to-recipe producer remains a separate stage. This package does not assert an end-to-end `Computable compilePackage` theorem. The original executable reader consumer and exact numeric package producer are already provided by the bridge and ordinal-analysis adapter.

## Source frontend infrastructure

* `SourceTypeCoding`: canonical finite addressed type syntax, native type constructors and kind-local context lookup.
* `SourceTypeCompiler`: actual graded source signatures reduce to a primitive-recursive three-type state; actual Stock formula-to-type compiler primitive recursive.
* `FrameAddressMachine`: finite history machine reconstructs every original frame address exactly under push, number introduction and set entry; exact finite port addresses and primitive-recursive occurrence selection of the original `Ports.select`.
* `TypeTranslation`: total recursive machine for original context-sensitive finite-kind addressed-to-native type translation.
* `SourceInstructionTranslation`: actual recursive code realizes the historical reader tCode from the original un-translated addressed annotation list and comparator; exact correspondence with the original typed compiler.

The raw Stock proof-to-typed addressed derivation constructor remains the distinct frontend stage; no full raw-index producer is asserted here.

* `SourceCheckEvents`: an exact finite constructor-event stream for the original addressed typing derivation and a primitive-recursive context-stack decoder; one actual recursive code builds the complete historical reader from the event stream.
* `SourceEventPrune`: primitive-recursive addressed type and event-stream grade-pruning; all nine constructors commute with the original checked grade prune, including removal of high-kind generalizations. `fromUnprunedEventsMachine` now consumes the original unpruned addressed derivation's local events. The remaining frontend obligation is the actual raw Stock proof-index to original unpruned event stream producer.
