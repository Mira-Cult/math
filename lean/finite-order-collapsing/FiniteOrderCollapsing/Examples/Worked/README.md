# Worked examples: third-order proof compilation and collapsing descent

The examples below serve different purposes. The first compiles a concrete proof in third-order arithmetic. The second shows how the literal collapsing terms decrease during a nontrivial higher-kind computation, with choices supplied by an observer. Both use the same existing notation and compiler.

## 1. A third-order least closed class

A real is a set of natural numbers, and a class is a set of reals. A real $r$ specifies a rule with a head $y$ (its even bits) and countably many premises $x_i$ (its odd bits, using the injective pairing $p(i,n)=(i+n)^2+i$). Let $G$ be a class of rule codes. Write $\operatorname{Closed}(G,B)$ if every rule in $G$ whose premises belong to $B$ has its head in $B$.

**Theorem (third-order arithmetic).** For every $G$, there is a least $G$-closed class.

The impredicative comprehension instance is

```math
x\in L\quad\longleftrightarrow\quad
\forall B\, (\operatorname{Closed}(G,B)\Rightarrow x\in B).
```

Given a rule whose premises belong to $L$, every $G$-closed class contains those premises and therefore its head. The head consequently belongs to $L$. Leastness follows from the defining equivalence. No bound on the closure stages of the rule bank is needed.

[LeastClassDemo.lean](LeastClassDemo.lean) constructs the actual derivation of this statement from the comprehension and logical rules. The ordinary source checker accepts the resulting 285-node derivation (21 cuts) in $Z_3$ and rejects that same source derivation in $Z_2$. This is not an independence assertion. The compiler extracts a grade-one operator $e$ and returns the legal bound $\psi(\mathrm{endpoint}(e);[])$. The theorem `firstStrict` proves that an actual source step exists and both its endpoints have legal ordinals that strictly decrease below the bound.

[FullTrace.lean](FullTrace.lean) gives 20 states, 19 transitions, and a successful path audit, ending at a returned value with an empty continuation. The path starts at `[1,5]` and ends at `[0]`. This is the weak evaluation of the compiled proof, not normalization under all its lambdas and not elimination of all 21 source cuts. [Export.lean](Export.lean) can materialize the raw derivation text and the independently specified conclusion.

## 2. A branching higher-kind computation

Define `rep = λf. λx. (ask f) x`. Supplying $n$ to `ask` means that its result, used on a function and an argument, iterates the function $n$ times. The program `rep rep touch selfApply` self-instantiates the polymorphic iterator at its own higher-kind polymorphic type; `touch` performs an additional query. Its exact grade-one typing is constructed in [StagedCanaries.lean](../StagedCanaries.lean).

For constant reply $2$, [PolyTrace.lean](PolyTrace.lean) returns after 162 states. [PolyCheck.lean](PolyCheck.lean) verifies all 162 literal ordinals are legal, every one of the 161 adjacent comparisons is strict, and every ordinal is below the same closed endpoint. Here is an excerpt from the actual trace:

| State | Source event | Literal ordinal (abbreviated label) |
|---:|---|---|
| 15 | ask | `ψ(L_[1,4,0,0,4,4]; [])` |
| 19 | number 2 applied to step function | `ψ(L_[1,4,0,0,4,0,0,2]; [0,1])` |
| 23 | iterate 2 times | `ψ(L_[1,4,0,0,0,0,2,5]; [0,1])` |
| 24 | iterator 0/2 | `ψ(L_[1,4,0,0,0,0,2,4]; [0,1])` |
| 27 | iterator 1/2 | `ψ(L_[1,4,0,0,0,0,2,2]; [0,1])` |
| 30 | iterator 2/2 | `ψ(L_[1,4,0,0,0,0,2,0]; [0,1])` |
| 43 | ask | `ψ(L_[1,0,0,2,0,4,4]; [0,1])` |
| 161 | return | `ψ(L_[0]; [])` |

The figure-like labels here abbreviate the *actual* typed operator and path/receipt data. The integers after the semicolon are the actual natural support terms; the integers in a path label are neither ordinal ranks nor a standalone ordinal notation. Comparison uses unabridged finite codes. [TraceTable.lean](TraceTable.lean) prints the event table directly from those codes.

[BranchTrace.lean](BranchTrace.lean) changes the first two actual query replies; after the script, the default reply is 2. Both runs reach a returned value, and the literal comparisons pass on both:

| Reply script | States | Strict decreases |
|---|---:|---:|
| 1, 2 | 91 | 90 |
| 2, 1 | 108 | 107 |

The first query occurs in state 15 on both branches. The ordinal markers agree for their first 19 states and then differ; the actual term comparator verifies every subsequent decrease below the **same** closed endpoint. This is a separate typed-calculus example, not a continuation of the least-class proof.

## Reproduce

Run in the package directory using Lean 4.36.0:

```sh
lake build +FiniteOrderCollapsing.Examples.Worked.DemoRun:olean \
  +FiniteOrderCollapsing.Examples.Worked.Export:olean \
  +FiniteOrderCollapsing.Examples.Worked.PolyCheck:olean \
  +FiniteOrderCollapsing.Examples.Worked.BranchTrace:olean \
  +FiniteOrderCollapsing.Examples.Worked.TraceTable:olean
lake env lean FiniteOrderCollapsing/Examples/Worked/PolyCheck.lean
lake env lean FiniteOrderCollapsing/Examples/Worked/BranchTrace.lean
lake env lean FiniteOrderCollapsing/Examples/Worked/TraceTable.lean
```

The optional raw-proof export writes two text files to the current directory:

```sh
lake env lean --run FiniteOrderCollapsing/Examples/Worked/Export.lean
```

The [replay receipt](receipt.json) binds these sources and the [strict replay transcript](strict-replay.log).
