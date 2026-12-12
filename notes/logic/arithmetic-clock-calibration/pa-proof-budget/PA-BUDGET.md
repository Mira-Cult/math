# A proof-dependent ceiling for the arrow clock

Fix a binary yes/no test `E y x` and an arithmetic formula `e` in the original
PA language. Write `ρ` for the values of any parameters. The orientation is
**new value y, previous value x**. We ask only that every yes answer is true
of the formula under the assignment `ρ[1 := x][0 := y]`. No implication in
the reverse direction is needed.

The source uses one fresh unary predicate P. Its required conclusion is

    (∀x. ((∀y. (e(y,x) → P(y))) → P(x))) → ∀x. P(x).

Here x is named variable 1, and y is variable 0. The premise is a *single
finite PA(P) proof*, not one separate PA proof at each arithmetic instance
P and not truth of the formula in the standard model. There is no set
quantifier, comprehension or extra arithmetic axiom. Induction is available
for **all** formulas of the extended language, including formulas using P.
The old language has no such fresh atom. In `PAStage`, `conservative` proves
the old and extended Hilbert systems derive precisely the same old-language
formulas: one direction lifts every old proof and the other replaces P(t)
by the formula t = 0. This does not identify TI with any one predicate-free
sentence.

## What the proof computes

In `PACert`, `Cert A` retains a finite Hilbert proof as indexed data.
The theorem `certificate` gives `Nonempty (Cert A) ↔ Derives A`. For
`p : Cert (TI e)`, put

    n = allowance p = weight p + cost (TI e) + cost (lift e) + 7.

All these numbers are computed on the proof and formula **before** any
reply is supplied. The function `cost` counts logical depth: arithmetic
atoms cost zero; P(t) costs one; negation is free; a quantifier or binary
connective adds one to the maximum of its inputs. For instance an induction
axiom on A weighs cost(A) + 3, and modus ponens from A → B and A adds
cost(A) + cost(B) + 4 to the sum of the premise weights. These numbers
are sufficient, not claimed minimal or invariant under proof rewrites.
They do not bound the number of answers by a natural number.

Write τ(0) = 0 and τ(i+1) = ω^τ(i), as in the pinned Cantor codes. Then:

* `pricesOf` assigns every finite answer list a Cantor label below τ(n+4).
  A prefix is live if each consecutive pair is an edge. Every new answer
  after a live prefix strictly decreases the label, **including** the first
  answer that fails the edge test. Failed prefixes have label zero.
* `boundedOf` assigns each number x a label below τ(n+4), strictly
  decreasing on every E-edge. No well-foundedness or order laws for E are
  premises. Trichotomy alone then suffices for an injective, order-reflecting
  map.
* `PAClockCert` uses `Anchor.concrete` with m = n+2. Its interval through
  τ(m+2) embeds in the legal Kleene–Brouwer histories at guard m+4. Thus
  **n+6** is a guard for the two labellings above, for either accounting
  mode. A label is a legal history; successive labels need not be successive
  prefixes of a play.

The guard is computable from the finite proof. The labellings here are
**existence** results, not effective translations. In particular the
argument can use classical truth of a fixed arithmetic subformula and
minima of sets of Cantor labels. It neither decides derivability nor
compiles an arbitrary program for E into an arithmetic graph formula.

## Proof route

1. **Read the predicate as nonoccurrence.** In `ground` (PAStage), P(t)
   becomes “at every position i, the answer is different from the value
   of t”. Cells are observed only through genuine extensions of the
   prefix. In the one-sided calculus `Raw`, the only rule extending a
   prefix is a read with one premise for each answer. A literal may close
   the branch only when already known. Its height pair (a,b) denotes
   ω·a + b. For induction on a formula of cost c, the proof of each
   numeral instance unrolls a finite number of steps; the universal rule
   covers them all. The result `inductionRank` has cut depth at most c
   and height pair (c+2,2).
2. **Force a bad adjacent pair.** If x occurs at i, read through position
   i+1. Either the next value is a predecessor witnessing that progress
   for P at x holds, or this pair is bad. If no occurrence is at the
   challenged cell, that cell already supports nonoccurrence there.
   The answer at position zero refutes the claim that every number is
   absent. Cutting with the TI proof therefore leaves just “some adjacent
   pair is bad”. See `advance` and `visited` in PAExtra and
   `financed` and `prepared` in PACert. Away from P, arithmetic subformulas use `arithmetic`.
   The resulting height is ω·n, with cut depth at most n.
3. **Remove the cuts.** In `PACut`, a read on one side of a reduction
   fixes the same actual digit on the opposite side. Cutting at a
   chosen polarity combines heights as α + double(β), where `double`
   repeats each top-level monomial of the Cantor normal form twice.
   This is not left ordinal multiplication by 2. The two available
   successor steps accommodate a principal binary reduction. One
   `sweep` lowers the exclusive cut-depth bound by one at cost t ↦ ω^t.
   Starting at n+1, all cuts are gone after n+1 sweeps. Since ω·n < τ(3),
   the resulting tag is strictly below τ(n+4).
4. **Minimize only after the cut-free read analysis.** The residual
   sequents contain just the goal and proposed bad-pair literals. On
   a live prefix none of these literals can close. Thus for each actual
   answer a cut-free derivation yields a smaller residual derivation
   at the extended prefix (`actual` in PABound). Minimize the available
   residual label independently at each prefix. Then, to label x itself,
   minimize over live prefixes ending in x; such prefixes include [x].
   Append any predecessor y to a minimizing prefix. That extension costs
   strictly less and is a candidate for y.
5. **Take the cutoff seriously.** By well-founded induction, a strictly
   increasing self-map on the closed Cantor segment through a cannot send
   its last element below a. Hence `excludes` in PAFence rules out an
   edge-preserving copy of the segment through τ(n+4) in E. If E carries
   copies for every finite tower index, `noTI` excludes a derivation.
   The proposed copies need not agree with each other. This is an
   external unprovability criterion under the stated coverage and
   lower-map hypotheses, not a proof that an arbitrary coding of the
   clock satisfies those hypotheses.
