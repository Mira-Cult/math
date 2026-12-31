# Buchholz proof-theory capabilities

This optional Std-only adapter instantiates the existing `Pi11CABI.Derives`
calculus for Π¹₁-CA with full induction and bar induction, using the actual
proved `TextbookBuchholz.license` and original infinitary judgments.

- The object-language embedding carries every derived formula to
  a guarded infinitary proof at an explicit finite-rank tower height.
- Finite cut elimination preserves the exact target sequent and parameter;
  iterated collapse bounds the height and the resulting cut rank is zero.
- The positive-formula collapse exposes the actual height D₂ⱼ(a).
- The Π⁰₂ witness bound uses the exact original bounded-body predicate,
  formula semantics and growth function at a collapsed tower.

These are genuine proof-theoretic mathematical existence results for the
specified object calculus. They do not produce primitive-recursive proof
codes, identify a conventional ordinal notation with this hydra relation,
or establish a full ordinal calibration of that calculus or of plain
Π¹₁-CA₀.
