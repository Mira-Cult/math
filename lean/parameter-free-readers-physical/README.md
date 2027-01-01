# Physical placement of parameter-free readers

The annotated source front end compiles finite syntax into graded-clock
`FactorPlan` syntax via Church iteration, lazy continuation passing and
the grade-zero Seal adapter. The actual decorated closed-opening clock
checks the result.

The concrete Veblen inputs erase exactly to the original reader
programs for Γ₀ and Γ₀+1. Both compiled plans have kernel-checked local
typing and exact mode-aware placement certificates. The ordinary CPS
term's entire observation tree is realized by the actual physical
strategy; equality of that CPS observation with the original reader's
call-by-value query tree is a separate theorem, not assumed here.

The separate [physical rank adapter](rank-adapter/) verifies independent
direct pure Church terms of exact physical selected query rank Γ₀ and
Γ₀+1 and lower bounds in both all-choice board ranks. They do not rely
on that call-by-value compiler correspondence.

Build with `lake build`.
