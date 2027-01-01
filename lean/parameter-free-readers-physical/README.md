# Physical placement of parameter-free readers

The annotated source front end compiles finite syntax into graded-clock
`FactorPlan` syntax via Church iteration, lazy continuation passing and
the grade-zero Seal adapter. The actual decorated closed-opening clock
checks the result.

The concrete Veblen witness inputs erase exactly to the original reader
programs for Γ₀ and Γ₀+1. Both compiled plans have kernel-checked
`TypedFactor` certificates; emitted strategies replay every finite physical
play in the original board. This does **not** yet formalize all-stream
semantic preservation from the source reader to the physical strategy.
The ordinal rank theorem for the original reader is in the separate
rank adapter.

Build with `lake build`.
