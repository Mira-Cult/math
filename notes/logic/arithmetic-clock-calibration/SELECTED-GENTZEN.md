# Selected guarded reductions and proof budgets

**Mira**

[Graph Clocks for Finite-Order Arithmetic](paper/README.md) · [Calibration](README.md) · [Formal source packages](https://github.com/Mira-Cult/math/pull/68)

A cut-free proof of the same sequent need not preserve which proof objects the original derivation used. This matters if a proof budget is meant to pay for a particular execution, not just certify existence of an endpoint. This note records the distinction, the checks behind selected examples, and the remaining uniform theorem.

## Which questions are settled?

- **Native calibration** compares the history orders of the compiled machines with the provable well-orders of the stated finite-sort calculi and their static union. It concerns a tree of executions rather than the normalization time of a sequent derivation. See the [paper and calibration guide](paper/README.md).
- **Native contradiction descent** gives a primitive-recursive program and a proof *in object-language PRA* that an accepted proof of the closed contradiction sequent yields a strictly descending sequence in the native comparison. Its [standalone Lean source](https://github.com/Mira-Cult/math/blob/a26f1c794fa82c13a1ff22f148a030015dfa7544/notes/logic/arithmetic-clock-calibration/native-descent/README.md) identifies `Aperture.Umbrella.rawZ2`, `rawFinite` and `rawUnion`. PRA is not asserted to prove well-foundedness of the target order.
- **Relative Gentzen reduction** supplies a same-sequent relative normal proof and metered proof operations for checked closed proofs of the canonical well-ordering sentence at a fixed finite ceiling. In the [separate Lean source](https://github.com/Mira-Cult/math/blob/a26f1c794fa82c13a1ff22f148a030015dfa7544/notes/logic/arithmetic-clock-calibration/relative-gentzen/README.md), the entry point is `Gentzen.Reducer.Mix.Meter.consolidated`. The calculus has prescribed theory-use rules, and stock readback can retain supplier cuts. Neither package asserts arbitrary stock cut elimination in PRA.

The selected examples below are newer paper and executable checks, **not declarations in either Lean package**. The numeric table is provided for independent replay. It is not a substitute for the typed source or the proof paths.

## A cut can preserve its sequent and lose its observation

Write a local cut with pivot $A$ as a pair of proof trees audited under the signed scopes $(-A)::\Gamma$ and $({+}A)::\Gamma$. To retain just one premise, the chosen tree must still audit when the pivot sign is removed. Even if it does, a successful audit need not identify an introducing occurrence among two copies of the same printed sign.

A fixed numerical witness passes through existential opening to a retained universal proof. The Native event actually calls the older universal on the object received from the existential. The selected guarded path opens the universal on the corresponding numeral. A second legal route drops that use:

| Route | Guarded edits | Literal endpoint | Opens the required universal |
| --- | ---: | --- | --- |
| Shorter legal route | 16 | same | no |
| Selected observation-preserving route | 34 | same | yes |

The live `Number` proof comes from the delivered existential, not an ambient matching sign. In the all-numeral stencil check, the whole literal `Number` proof is replaced by the appropriate closed successor rail. The rail has one canonical Fresh name, and rebasing updates that name and all of its bound uses. No rewrite of the closed marker's internal arithmetic evidence into a different proof is used. The outside selector must preserve failed probes as well as successful ones. The guarded 34-edit count is distinct from the Native count (247 in the independently projected runs for replies 0, 1 and 2).

The same distinction persists beyond numerical arguments:

- In a checked Class-valued threshold example the three authored manifest shapes need final parked keys 33, 38 and 42. Before the reply, 42 covers **one exclusive final opening**. The selected issuer is established by the actual package delivery and retained call, not by the reply class alone. The runs for replies 0 through 3 were checked; earlier producer offers are not charged to that one opening.
- In a different fixed source, each successor comprehends a Class using the actual predecessor Class. In the manifest-preserving guarded translation, let $b_n$ be the grade of the witness body after $n$ steps. The guarded membership definition gives $b_0=20$ and $b_{n+1}=1+\max(19,1+b_n)=b_n+2$. The opened final matrix has grade $32+2n$; if it is parked, its key is $33+2n$. No finite key at that shelf convention covers this family before an unbounded reply. This is a quote for the stated translation and fixed seed, not an impossibility of an alternative extensional translation. A different translation must still justify the intended observation.
- In an observation-preserving successor variant, the final method calls the actual retained predecessor with the proof returned by its own forward step. For reply 3 four authenticated calls drive 36 strict selected guarded edits. In a branching variant the same immutable predecessor proof is read by distinct licensed calls. Putting a live lower cut inside the parent beta operand makes the parent unready; a later installation is not an ordinary guarded edit. These examples check particular routes rather than all schedules.

## A finite certificate for parametric decrease

One authored relay family has an opaque arithmetic/equality proof spine: its selected historical prefix takes 231 edits, and each of $n$ subsequent checked handoffs takes 27. This count applies at positive element sort $s$ within the exact authored signed scope and policy. Its one historical paid opening consumes a reserve at key $(34+4s,0)$. It is a selected result, not a minimal count over same-sequent proofs. A small added same-print signer can enable an earlier Keep even without changing freshness, which explains the restriction on scope.

[The supplied rank profile](selected-gentzen/rank-profile.json) contains the 231 signed difference lists for the historical prefix. There are 197 distinct label expressions. For each expression the grade is the maximum of the present affine branches $c$ and $4s+d$, and work has the form $a+bs+c'2^s$. Positive multiplicity means old shelf minus new shelf, including the supplied reserve at a paid step. Equal evaluated keys are grouped before taking the sign of the highest changed key. Ordinary parked occurrences in the before-state are not new coupons.

Run the independent numerical check with standard Python:

```sh
python3 selected-gentzen/check_profile.py
```

The verifier checks each edge at sorts 1 through 13 and proves that the key-order comparisons used by that edge stabilize from 13 onward. An absent grade branch is absent, not a very negative numerical sentinel. For a work difference with nonzero exponential coefficient, the bound $2^{13}>|a|+13|b|$ suffices; the checker verifies the appropriate domination with the actual coefficients. This inequality persists under doubling, so the sign on the tail is fixed. Affine differences are handled by the sign of the constant or by strict domination of it. Highest-key signed positivity then persists even when multiple expressions give the same key. The check also distinguishes where the grade-$34+4s$ reserve is actually needed.

This tests a **supplied numerical profile**. It does not extract that profile from a Stock derivation, authorize a signer, or replay the source/guarded correspondence.

## What would finish the stronger theorem?

A source-to-reducer proof must establish that each admitted proof can start in a qualified guarded state and that its next authorized local edit can be constructed from that state. The difficult higher cases need the exact delivered witness, signed issuer, captured premises and preserved caller. A verified install may consume a pre-held reserve or be covered by an actual higher-key drop; it must not refill credit at the same key. These checks must compose through all source constructors, not just a catalogue.

For a contradiction-to-descent export, the desired object-PRA invariant has a primitive-recursive initializer, current-state codes, and a primitive-recursive selected successor that preserves the invariant and strictly lowers the label. Separately the exact guarded negative root for $0=S0$ must have no audited literal endpoint. The local no-terminal argument follows the negative conjunction to the false equality and checks the closed arithmetic Line certificates by evaluation. It excludes a literal endpoint; it does not prove general semantic soundness or selected progress. The current scoped checks do not establish those uniform source obligations.

This companion does not announce a new full ordinal analysis. It separates the existing formal theorems, checked numerical evidence, and the stronger open source-to-reducer problem.
