# Literal schematic PA proof-code specialization

A finite schematic Hilbert derivation is actual Type-valued syntax
over the arithmetic fragment with one nominated unary predicate P.
Set-name distinctions erase to the same P and set quantification is
administrative; no comprehension axiom is present. Every numerical
source proof rule is supported, including full induction with P.

The input to the generated primitive-recursive proof printer is an
arbitrary valid canonical PA formula code A. Its distinguished free
variable is 0. Source numeric variables are shifted above the entire
input raw formula code, ensuring all input variables and binders are
in a disjoint low namespace. The predicate atom P(t) is actually
compiled as A[0 := shifted t] in the original PA syntax.

The all-rule proof compiler uses the already verified numerical PA
checker constructors, with checked exact substitution, freshness and
capture-safety transfer. Its central theorem
`PALogic.Schematic.Numeric.checkedInstance` states that the generated
PR proof code is accepted by the original PA checker against the
generated literal formula code in **every PRA model**, including
nonstandard input formula codes. No semantic truth check or proof
search is used, and no new proof system is substituted.

The finite schematic proof is external Type-valued input to the PR
program construction. The theorem does not assert an internal PR
compiler on every raw numerical schematic proof code, nor prove
arbitrary alpha-equivalence transport between different binder
allocation schemes.
