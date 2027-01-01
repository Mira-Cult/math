# Guard-extended closed arithmetic equations

The input is an original raw Stock proof in an empty finite-order
context, accepted only when its actual inference concludes a single
numerical equality with empty antecedent. The normal proof grammar
is deliberately guard-extended, not the original literal cut-free
Stock grammar: it is an audited `RichGentzen.Tree` at the translation
of the original arithmetic equation, with the original raw root retained
as provenance.

```lean
import OrdinalAnalysisAdaptersGuardedStockTransport436
open OrdinalAnalysisAdapters.GuardedStockTransport

#check terminalLift
#check normalizationReflected
#check inferenceCommutes
#check actualSourceRun
#check oneCutRun
#check liftProvides
#check reflectionProvides
```

The translation checks the original raw input, admits the actual
`StockSponsor.Live.Gentzen.Input`, and uses the current real guarded
Board's publication relation. Invalid inputs are mapped to a genuinely
rejected certificate. Exact admission in both directions and
Option-level inference commutation are proved. Normalization reflects
the **original arithmetic equation**, using injectivity of the actual
guarded numeric translation; it does not merely compare the translated
sequents or define a source normal predicate by the target relation.

Every admitted source reaches an actual published normalized guarded
certificate. In particular `oneCutRun` uses the exact one-cut original
Stock example in `ArithmeticCalculus.LiteralCutObstruction`. That
example has no literal cut-free Stock proof. These adapter capabilities
therefore apply to the expressly guard-extended fragment, not to
cut-free completeness of the unrestricted original grammar.

## Worked one-cut example

The original Stock proof derives `⊢ 0+0=0` from the addition-zero
axiom `∀x (x+0=x)`. Its left cut premise is the axiom, weakened and
reordered to retain the desired numerical equality. Its right premise
instantiates the universal formula at zero from the identity axiom.
In the original syntax this is exactly the published
`LiteralCutObstruction.acceptedProof`:

```lean
.cut (.all .nat LiteralCutObstruction.axiomBody)
  (.unfocusR 1 (.wkR LiteralCutObstruction.atom (.pa .addZero)))
  (.allL .nat LiteralCutObstruction.axiomBody (.num .zero)
    (.id LiteralCutObstruction.atom))
```

The translated numerical equality is not an unguarded atomic formula:
it contains both numeralhood guards as well as the equality. The
literal normalizer handles this guarded sequent, and
`oneCutRun` exhibits an actual finite trace to a published certificate
that is audited by the guarded cut-free grammar. Reflection returns a
normal certificate of the original equation, not a new literal
cut-free Stock proof. The latter is impossible by
`LiteralCutObstruction.noCutFreeProof`.

The exact translation profile exposes scoped dictionaries for both
existing capabilities; enable them with
`open scoped OrdinalAnalysisAdapters.GuardedStockTransport`.

Run `lake build` with Lean 4.36.0.
