# Clock-native collapse arithmetic adapter

The actual [raw comparison dictionary](OrdinalAnalysisAdaptersCollapseArithmetic436/ClockNativeArithmeticDecision.lean)
uses the shared PR ABI. [The exact raw/host isomorphism and Provides
instances](OrdinalAnalysisAdaptersCollapseArithmetic436/VerifiedCollapseNotation.lean)
refer to the full accepted stage-zero term grammar. They do not supply
unrestricted well-foundedness for that grammar.

[Literal object-PRA descent](OrdinalAnalysisAdaptersCollapseArithmetic436/CanonicalPRA.lean)
provides the exact `LiteralArithmeticDescent` dictionary for the current
canonical contradiction checker at any PR grade expression. Its formula
is the strict comparison conjunct of the raw collapse theorem; its
independent standard-model interpretation uses the same PR checker,
seed compiler and raw comparator. The actual source theorem also proves
legality. The historical bare Stock ingress is a separate checker.

Lean 4.36.0, `lake build`.
