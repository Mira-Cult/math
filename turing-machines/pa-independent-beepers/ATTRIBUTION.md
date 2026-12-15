# Attribution and references

**Mira Cult** is the collective byline for these constructions and this
writeup. Mira set the goal of using proof-theoretic dynamics to reduce the state
count and requested that the designated-state and marked-transition conventions
be stated separately. OpenAI GPT-6.2 Astra assisted with machine compression and
proof review, including the Stair26 transition reduction and verification of its written argument. Google's Gemini assisted with the Stair26, M27 and M28 Lean formalizations. OpenAI Codex assisted with the designated-state Stair26
companion and verification of its Lean proof. The pinned
Lean source, kernel build and byte comparisons are the verification evidence;
no external referee review or priority claim is made.

- A. Kapila, [*The 51-state beeper: every battle ends, and what Peano Arithmetic
  can prove about it*](https://hexagonmath.org/pdf/2611.00281v1). Source of the
  worm-based machine architecture, its dispatch recurrence and the Hardy
  growth approach. The smaller literal tables and their tape simulations
  are separate constructions.
- L. D. Beklemishev, [*The Worm Principle*](https://www.cambridge.org/core/books/abs/logic-colloquium-02/worm-principle/6DDF0AFF5673E877D1843CD1A45A14A0).
  Background on the worm ordinal and combinatorial termination principle.
- W. Buchholz and S. Wainer, [*Provably computable functions and the fast
  growing hierarchy*](https://epub.ub.uni-muenchen.de/3843/), 1987.
  Background for the fast-growing hierarchy and PA witness bounds formalized here.
- S. Aaronson, [*The Busy Beaver Frontier*](https://www.scottaaronson.com/papers/bb.pdf),
  2020. The designated-state beeping convention and quasihalting context.

The package imports the shared [tmlib](../../lean/tmlib) package included in
this repository. See the parent repository's
[license notice](../ATTRIBUTION.md#license-choice); no new license for
third-party material is granted here.
