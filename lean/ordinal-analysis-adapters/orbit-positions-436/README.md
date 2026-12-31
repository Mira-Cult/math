# Structural ordinal positions

This optional adapter formalizes the first-order position syntax and its constructor-level transport laws for the independently generated ordinal expressions.

* `PositionSyntax`: the finite tagged key syntax, literal primitive-recursive comparison and exact structural comparison.
* `PositionConstructors`: exact position encodings for zero, one, sum, and orbit blocks and transport of local fundamental sequences.
* `PositionCollapse`: exact structural encoding of the raw generalized Buchholz terms, with generators and legality using the input index comparator.
* `NumericConversion` and `NumericOperators`: actual Mathlib computability of numerical conversions for zero, one, sums and orbit blocks, assuming uniformly computable operand-index operations and conversions.

These results are constructor-level components of Article 4, Theorem 5.1. They do not assert a computable generalized-collapse conversion or a compiler from arbitrary closed higher-type pure expressions; they also do not claim the autonomous transfinite iteration theorem.

The generalized iterative branch component implements equation (4.4) for arbitrary decorated coherent index tags and the nonconstant high sequence (4.5) with seed one. It proves strict monotonicity in **all** high arguments, strict increase of the high sequence, validity of labels, and strict raw syntactic descent of every admitted branch. It is independent of the reader/compiler. These are not global generator legality, cofinal cover or an ordinal-value equality, and no pure typed transformer is claimed.
The greatest-tag tower is legal, strictly increasing, and cofinal in the entire label-valid raw syntax; its bottom-index collapsed sequence `topSequence` is an actual numerical strictly increasing cofinal sequence covering every proper legal countable position. This supplies the structural top cover, not the full ordinary ordinal-value identification.
