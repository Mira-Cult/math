# Native-query computability

Optional Mathlib companion for the proof-free portion of the verified native query compiler.

* `CanonicalCoding`: original historical ABI and canonical `Primcodable` instances for native terms, types and kinds.
* `RawSyntaxTasks`: actual finite relational worklist for total recursive raw renaming and type weakening, with exact code readback.
* `RawAssembly`: nine-constructor CPS recipe assembly, total recursive instruction-list interpreter, exact equality with the original dependent compiler, and a Mathlib `Nat.Partrec.Code` evaluator witness.

* `NumericalAssembly`: a primitive-recursive generator of actual Mathlib recursive codes assembling the original Church program for every literal PR syntax tree.
* `ChronologicalAssembly`: complete native reader assembly backend, including the actual prefix cache, query and first-failed-edge handling; `fullAssemblyHistoricalMachine` returns exactly the original historical `tCode` from a serialized comparator and checked CPS instruction list.

The compiler's Stock derivation-to-recipe producer remains a separate stage. This package does not assert an end-to-end `Computable compilePackage` theorem. The original executable reader consumer and exact numeric package producer are already provided by the bridge and ordinal-analysis adapter.
