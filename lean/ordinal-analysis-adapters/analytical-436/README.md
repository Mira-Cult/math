# ATR₀ and Π¹₁-CA₀ source-calculus adapters

[HilbertExtension](OrdinalAnalysisAdaptersAnalytical436/HilbertExtension.lean)
is a shared adapter for extensions of the existing arithmetic-induction
Hilbert source calculus. It reuses the actual finite proof-tree datatype,
structural proof admission, numerical formula/proof codecs and model
soundness. [Systems](OrdinalAnalysisAdaptersAnalytical436/Systems.lean)
instantiates it for the two independently defined source axiom schemas.

- **Π¹₁-CA₀:** [Pi11CA0](../../l2-logic/L2Logic/Pi11CA0.lean)
  adds comprehension for a finite universal set-quantifier prefix with an
  arithmetical matrix, including parameters, with exact syntactic
  freshness and reconstruction checks. The base retains arithmetical
  induction only. There is no bar-induction rule or unrestricted
  second-order induction schema. Its model premise is precisely
  Π¹₁ comprehension over the given coded roster.
- **ATR₀:** [ATR0Syntax](../../l2-logic/L2Logic/ATR0Syntax.lean)
  adds the literal arithmetic transfinite-recursion axiom over a coded
  domain and strict linear order. The source well-order assertion is
  that every nonempty roster-subset of the domain has a least element.
  At each stage the output depends only on the exact earlier-history
  slice, witnessed by a roster-set; the full output variable is excluded
  from the arithmetic defining formula. The fixed reserved variable
  names give a normal-form schema, and additional free parameters are
  allowed. [CodedATR0](../../l2-logic/L2Logic/CodedATR0.lean)
  proves that the formula has exactly this meaning and checks
  derivation soundness in the corresponding coded model class.

Both expose actual typed `CheckerExact`, materialization, proof
reification, model soundness, and `Provides` dictionaries. The shared
raw checker uses the existing canonical proof/formula encoders, and its
admission is exact. This is not a claim of primitive-recursive realization
of the checkers, nonstandard-number model soundness, ordinal calibration,
or the stronger Π¹₁-CA + BI calculus.

Lean 4.36.0, `lake build`.
