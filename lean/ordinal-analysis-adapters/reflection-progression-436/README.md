# Canonical finite uniform-reflection progression

This optional adapter is a separate comparator profile for the actual ACA0
Hilbert calculus. It is not a reflection progression theorem for the
graded-clock analysis of finite-order arithmetic.

Fix the existing PR evaluator predicate d(e,x,k) for the halting of the
universal partial recursive evaluator. The reflected family consists of
the literal closed arithmetic sentences asserting that program e halts
on every numerical input (the usual program-totality, or numerical
Pi2, fragment). The literal PR graph compiler prints arithmetic formulas;
we do not assert that its output syntax is already in prenex form.

Let A_0 be 0=0. The nth source theory is actual ACA0 with the singleton
extra axiom A_n. Its real proof checker uses the existing literal
primitive-recursive certificate verifier and program-totality formula
printer. Its reflection formula RFN_n states that every accepted proof
of any sentence in this program-totality family entails actual totality.
Set A_(n+1) = A_n and RFN_n.

* TotalityReflection: literal checker parity and proof completeness in
  both directions, exact truth meaning of RFN_n, original Hilbert
  derivations for inclusion and every later-stage reflection. Base-stage
  derivability equals ACA0 exactly; each promotion has an actual accepted
  numerical proof certificate (existence, not a source-code printer).
* ReflectionScope: each reflection and stage formula is closed.
* UniversalProgression: exact chosen PR representation of the universal
  evaluator, standard full-model soundness of all stages (using the
  reusable L2Logic.ACA0FullSound theorem), a total zero program and a
  genuinely diverging minimization program, and the concrete
  Strength.ReflectionProgression dictionary.

The code uses classical choice of the already verified PR realization of
the universal evaluator; it does not claim a new recursive source-code
printer. Index order is the ordinary strict order on natural numbers.
The later theories are canonical reflection extensions; the capability
itself does not assert strict derivability inclusion or a weak-base
object proof of its own contract. No strict ordinal-growth claim is made.
