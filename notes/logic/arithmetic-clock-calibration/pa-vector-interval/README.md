# PA(P): exactly the infinite initial segments below ε₀

The [previous supplement](../pa-vector-lower/README.md) constructed a cofinal
tower of PA(P)-provable comparisons. This addition fills the gaps: the
**order types** in that same class are exactly **[ω, ε₀)**. All earlier files
are unchanged. The direct comparison of two inputs does not require
materializing the arithmetic formula or proof.

## Precise statement

We use the canonical Cantor normal forms (CNFs) in the pinned public
`BeeperPA.Ordinal.E0`. They represent ordinals **below** ε₀, not ε₀ itself.
Under `PALogic.Spec.PA.Unary.Fib`, the two assertions are:

* [`Spectrum.classified`](PATypes.lean): every `Powers.Source r` has a
  **unique** CNF a with a `Chart.Sheet r a`, and ω ≤ a.
* [`Spectrum.interval`](PATypes.lean): for any CNF a, such an r exists
  **if and only if** ω ≤ a. [`Section.calibrated`](PACutVector.lean)
  separately exhibits the lower direction at that exact a.

The inherited [source class](../pa-vector-lower/PACompare.lean) uses a binary
primitive-recursive (PR) comparison on **all naturals**, with 1 meaning the
first argument strictly precedes the second, and external strict linearity.
There must be an arithmetic formula e with no free number variables except
possibly slots 0 and 1, standard agreement at every valuation, and a
derivation of

```text
TI(e) := (∀x. ((∀y. e(y,x) → P(y)) → P(x))) → ∀x. P(x).
```

The Hilbert calculus extends PA by one fresh unary predicate letter P.
Induction allows P; e does not mention it. Slot 0 is y and slot 1 is x.
This is not a second-order quantification over P. In particular, changing
the arithmetic presentation to another that agrees in the standard model
does **not** silently transfer an internal proof of TI.

A [Sheet](../pa-vector-lower/PAWeight.lean) gives a label on each natural,
with image exactly the CNFs strictly below a and comparison equivalent in
both directions to comparison of labels. Linearity gives injectivity.
This is not merely a cofinal map. The field being all ℕ, rather than a
subset that may be finite, explains the lower endpoint ω.

## From a CNF to literal proof data

Write τ₀=0 and τₙ₊₁=ω^τₙ. Take the earlier tower proof at
`n = height(a) + 1`; its field is the open segment below τₙ₊₂.
The algorithm has three parts.

1. [Locate the cut](PAEncode.lean). Traverse the exponents of the CNF
   recursively. At each power level the multiplicity of a term is its
   vector coefficient. A sum of the previous-level indices plus one for
   each occurrence bounds the vector length. `recovered` proves the
   computed index maps back to a. No search for an existential inverse is
   used.
2. [Keep the field all ℕ](PAAnchorRows.lean). At a positive stage, the
   paired code (i,0), numerically the ith triangular number, denotes i.
   Every one of these is below any infinite a. Fix the **other** codes
   already below a. Combine the triangular codes and all rejected codes
   into one list in ordinary numerical order. Send its jth entry, counting
   from zero, to the jth triangular code. This is injective, and the list
   is unbounded because it includes all triangular codes. A PR count of
   earlier entries suffices. The resulting map f is a bijection onto the
   desired portion of the old stage. There is no invalid initial summand.
3. [Pull back the old finite proof](PAPullback.lean). With C(b,z,y)
   interpreting f(y)=b, B always true, and A the **old arithmetic edge**
   on two auxiliary slots, write the new guarded arithmetic edge as

   ```text
   Link(y,x) :=
       (∀u. B(u,u))
     ∧ (∃b. C(b,y,y))
     ∧ (∀a,z. C(a,z,x) → ∃b. A(b,a) ∧ C(b,y,y)).
   ```

   In the standard model this is exactly A(f(y),f(x)), by
   [`Pull.equivalent`](PAReindex.lean). Inside the proof a valid edge
   **supplies** these obligations. No axiom saying that the PR chart is
   correct is added.

For the third step, the old TI proof is specialized by the previous
[finite substitution construction](../pa-vector-lower/PACarrier.lean) to
M(a): on each cone C(a,z,–), progress with respect to B implies P throughout
that cone. To prove the step at a under progress for Link, fix x in that
cone. For a predecessor y of x, Link supplies b below a with C(b,y,y).
Its first conjunct makes progress for B on that cone immediate: to obtain
P(u) at any member u, take u itself in the local predecessor hypothesis.
Thus M(b) gives P(y). Progress for Link now gives P(x). Old TI yields M at
every index. Finally at any x, use the coverage conjunct of each incoming
edge to obtain P(y) in the same way, and apply progress. This also covers
points with no incoming edges. All steps elaborate to the original
Hilbert rules, including replacement at induction instances.

`Section.prove a` is a definition returning a `Cert` of TI for the actual
new formula. It is distinct from the semantic correctness and rank
theorems. The hypothesis ω ≤ a is needed for the **exact image** of the
constructed relation, not for the existence of this guarded proof.

## Why there are no further order types

For an arbitrary supplied certificate p the pinned proof-to-budget bound
already gives a strictly increasing map to labels below τ_(allowance p+4).
[The upper argument](PATypes.lean) removes gaps, as follows.

Minimize the possible label **separately at each point**, over all strictly
increasing labellings. The pointwise minima still increase: for i preceding
j, take a labelling minimizing j and compare its value at i. If a CNF t is
missing below some attained label, take the least attained label above t.
Changing only that point's label to t still respects every strict edge,
contradicting its minimality. Thus the first omitted CNF is the required
endpoint. External linearity gives order reflection. The closed-cut
obstruction of [PAFence](https://github.com/Mira-Cult/math/blob/8d3b2795dc0e51496110c276613fba42e9cfb1ff/notes/logic/arithmetic-clock-calibration/pa-proof-budget/PAFence.lean)
rules out two different endpoints for the same order.

`Spectrum.exactSource` bounds the endpoint by τ_(allowance p+4), **including**
that endpoint as a possible bound. This upper argument uses classical
choice and well-foundedness of the CNFs. It does not compute the exact
order type or an isomorphism from an arbitrary proof. Nor is this an
internal uniform proof of TI for the whole notation system.

## Executable checks and replay

[`Section.read`](PAReadCut.lean) is a direct Boolean comparison, using only
raw CNFs and finite scans. `Section.bake` separately builds a term in the
PR language for each fixed a. `literal`, `baked` and `built` connect both to
the actual arithmetic edge for every standard input. This does not assert
a primitive-recursive bound on expanded proof generation. For the three
cuts ω, ω+1 and ω+ω the computed checkpoints are 2, 4 and 9. Codes 2 and 3
reverse when passing from ω to ω+1, and 4 and 5 reverse when passing from
ω+1 to ω+ω. `switch` checks both changes by kernel reduction.

Use Python 3 and Lean 4.36.0, keeping the sibling
[`pa-vector-lower/`](../pa-vector-lower/) as bundled. Point `--math` to the root of this checkout. The checker verifies
that the 17 inherited public inputs match their pinned versions from
[Mira-Cult/math 8d3b2795](https://github.com/Mira-Cult/math/tree/8d3b2795dc0e51496110c276613fba42e9cfb1ff).
From this directory:

```sh
python3 check.py --math /path/to/math --plan
LEAN=/path/to/lean-4.36.0/bin/lean python3 check.py --math /path/to/math
```

The checker pins both manifests and both expected audit outputs, then
builds 39 earlier and 7 additional modules in a fresh temporary directory,
single-threaded at trust 0 with warnings fatal. Only the inherited
deprecation linter on Ordinal and PATrace is suppressed. It verifies the
original 36 reports and [33 new reports plus two controls](audit.txt).
The executable definitions `locateFast` and `read` have no axiom dependencies;
`bake` and the kernel switch test report only propext. The general proofs
use at most propext, Classical.choice and Quot.sound.

Independent source reviews covered predicate substitution and pullback,
the triangular enumeration, the CNF inverse, gap removal and the direct
scanner. These are distinct from the isolated kernel replay.
