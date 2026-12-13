# One reference proof for the beeper frontier

For an exact table M, let Rec(M) be the arithmetic sentence:

> For every m there exist a time bound t and codes u, v for a paid
> blank-start tableau through t containing at least m distinct marks.

The witnesses refer to the actual designated transition and are ordered
by their times. The transition convention, start identifier and blank
symbol are part of the table. State visits by themselves do not count.

## Reusable lifting lemma

Fix a reference R with a proved metatheorem: **Z₂ does not prove Rec(R)**.
For a candidate M, it suffices to certify the following implication
**in the object calculus**: **Z₂ proves Rec(M) → Rec(R)**. A hypothetical
Z₂ proof of Rec(M) would compose with this derivation by modus ponens to
give the excluded proof of Rec(R). No converse is required. An upper
theory's proof of Rec(M) uses a separate transport or direct bound.

The intended certificate turns one finite source tableau with enough
distinct marks into a certified destination tableau with enough marks.
It extracts authenticated clock epochs, pays both cold starts, accounts
for any fixed prefix offset and preserves mark counts, not necessarily
physical times. The same logical wrapper works for every candidate.
Candidate-specific inputs are the exact table, the entry and phase
invariants, and the checked link to the shared clock.

## Status for this table

The exact 97-arm recurrence and its stepwise alignment with the logical
reference are proved in ambient Lean. Neither fact is an object-level
Z₂ derivation of the required implication. A literal recurrence sentence
for this chart and the general composition of two checked
object-calculus implications have been checked separately. The
machine-specific internal finite transfer and the reference
nonprovability theorem still need to be linked. This release does not
assert that the complete Z₂ nonprovability proof has been formalized.
