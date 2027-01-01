# Guarded controller (Lean 4.36)

This adapter covers the deterministic, paid ordinary cut-normalizer
subroutine of the original physical controller, not its dialogue or
residual/source-editing stages. The proof boundary is the original
checked `Input k`. The machine initializes the actual `Input.Board.first`,
uses exactly its `sheet.first` command and `turn` successor, and publishes
the literal `Board.print` result. Running boards carry actual prefix
reachability; a published state records the completed board and its
actual output. The selected quiet label denotes one deterministic
command or its final publication; it does not claim a dialogue port.

The normal predicate independently requires an audited cut-free
`RichGentzen.Tree` of the same translated guarded judgment. The original
Stock proof need not have a cut-free equivalent in its own axiom-leaf
grammar; that stronger inverse-source property is intentionally not
asserted. No exact ordinal rank or PR ABI is supplied here.

Build with `lake --wfail build`. See `OrdinalAnalysisAdaptersGuardedController436/GuardedTerminal.lean` for
concrete capabilities and the actual finite publication trace.

`Profile.lean` registers opt-in typed dictionaries under
`open scoped OrdinalAnalysisAdapters.GuardedTerminal`, indexed by the
finite source grade with no named weak-base evidence.

Run `lake env lean -DwarningAsError=true Consumer.lean` to check four external scoped instance-resolution examples.
