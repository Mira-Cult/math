# Proof-free Veblen readers

Two fixed closed terms in the original parameter-free reader language,
level one, have query ranks exactly Γ₀ and Γ₀+1. There is no proof input,
ordinal comparison oracle, or encoded source theory. The only numerical
dispatcher is the first projection of the ordinary Cantor pairing, supplied
as a literal primitive-recursive AST.

The modules follow the existing library split:

* Core `ParameterFreeReaders.VeblenWitness.TypedSource`: actual term
  grammar, literal `LevelTyped 1` derivations, original Step accessibility.
* Coding `ParameterFreeReadersCoding.VeblenWitness.Schedule`:
  literal PR schedule and recurrence.
* Coding `Semantics`: general fold representation tested against all
  related runtime algebras, with quiet actual evaluation; defines Veblen
  constructors and represents both concrete programs.
* Coding `Observation`: exact original stream evaluation and stopping
  position for every numerical stream.
* Rank `ActualQueryTree`: constructs each tree by executing original
  Step transitions with accessibility, contracting deterministic private
  steps and keeping the original draws, and proves exact query-tree equality.
* Rank `TreeRank`: standard Mathlib well-founded rank of the generic
  `Aperture.Tree.Child` relation.
* Rank `OrdinalReadout`: proves the strictly increasing limits and
  ordinary fixed-point arithmetic, then proves `gammaActualRank` and
  `gammaSuccActualRank`.

The last two theorems identify the query tree of actual reader execution,
not merely an assigned semantic ordinal. The physical grade-zero board
placement is a separate theorem in the paper; these modules do not yet
formalize the source-to-physical placement. They make no claim about
the supremum over all level-one readers or physical plays.
