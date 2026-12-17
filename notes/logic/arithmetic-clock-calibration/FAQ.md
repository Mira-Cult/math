# Graph clocks: questions a skeptical reader might ask

[Research overview](README.md) · [Paper](paper/README.md) · [Proof guide](PROOF.md)

## What is the result?

### Is this an ordinal analysis, or just a termination proof?

It gives an **exact calibration by provable well-orders** for the stated finite-sort calculus. At each fixed level, every presented order fits a clock of the corresponding grade, and the history order of each fixed-width clock has a proof in that same level. The suprema coincide, and every infinite order type below the supremum occurs. This is stronger than termination alone. It is not a claim of a full Gentzen cut-elimination theorem, a weak-base reversal, or a calibration of every fragment. See [the exact statements](core/src/Calibration.lean).

### What do the jumps and the limit actually say?

Allow the first move to choose the width, with grade held fixed. The resulting **rooted history order** has a literal well-foundedness sentence first provable one sort higher. The tree's rank and its rooted history order type are different: the empty history is a greatest point in the latter. At the limit we instead give a single comparison with **exactly** the union type and no final point above all the grade blocks. Its sentence is not provable by any finite-level derivation. Here Zω means the union of the finite calculi, not a new sort ranging over all finite types. [Proof guide, §§4–5](PROOF.md).

### Does the primitive-recursive restriction matter?

It fixes the presentation: a binary program with values 0 and 1, an external strict linear order on the naturals, and a proof of the program's canonical no-infinite-descent formula. Linearity is an external condition; the source proof must establish well-foundedness. Primitive recursiveness describes the **comparison**, not its order type, the complexity of checking well-foundedness, or the syntactic complexity of the representing formula. Transferring the supremum to another coding convention requires an argument; pointwise agreement on standard naturals alone does not transfer proofs.

## What does the budget measure?

### Is a graph game just a syntax tree?

No. A graph depicts **one execution state**: its current box, captures, and pending instructions. Unfolding sharing gives a term tree for that state, but the rules still execute calls and update scopes; they do not traverse the source proof's syntax. One input sequence gives a trace. The **history tree** branches over digit choices, and distinct traces can lead to the same state. That tree, not the shape of a closure diagram, carries the rank. [Rules and checked examples](paper/README.md).

### Is the seed really determined before the first reply?

Yes. A checked derivation and its literal comparison determine the reader and a pair of natural numbers: a grade and a width. They select a member of a clock family with rules that do not inspect the source proof. The player's launch allowance is a separate choice in the universal game, not an answer from the proposed descending sequence. The compiler does not precompute the future replies, choose the actual trace, or calculate the seed's exact rank. [Budget checker](core/src/ApertureTierProofBudget.lean).

### Why isn't the budget a number of queries or a time bound?

Even the usual order on the natural numbers has plays of unbounded finite length: an opening number of $n$ can lead to $n+2$ replies before rejection. The ordinal rank accounts for the branching tree, not elapsed time, the total work over all branches, or a uniform finite query limit. We distinguish the full machine tree, the tree retaining selected prompts, and a compiled reader's ask-only tree. The first two give the same calibrated supremum, not necessarily the same rank at a fixed width. The width is sufficient for this translation, not an optimal cost across equivalent proofs.

### What is the oracle, and does it decide arbitrary set membership?

The external input is a proposed descending stream of numbers. The reader queries its entries and returns the first failed comparison. It is not given an oracle for truth, set comprehension, or the correct branch of a classical disjunction. Its interpreted proof uses continuations and can pass evidence at an actual set argument without computing a characteristic function for that set. Correctness of this numerical reader is not a general witness-extraction theorem for classical set existence. [Typed reader and delivery](PROOF.md#2-from-a-proof-to-a-clock).

## How does it compare to prior work?

### Didn't Girard's System F already turn proofs into terminating programs?

Yes. System F already strongly normalizes, and it represents exactly the provably total numerical functions of second-order arithmetic. See Girard, Lafont and Taylor, [*Proofs & Types*, chapters 14–15](https://paultaylor.eu/stable/Proofs%2BTypes).

The further question is **which arithmetic proves that a given history order is well-founded?** The compiler picks a grade and width before any reply; those two numbers alone determine the clock’s launch state. Each fixed-width grade-one history order has a Z₃ presentation, but the single primitive-recursive history order that lets the first move choose the width has a canonical well-foundedness sentence first provable in Z₄. The upper and lower bounds give that exact threshold. Running the proof interpreter or appealing to strong normalization does not yield it. One could seek the same calibration via System F or Fω; that would require the corresponding comparison theorems.

### What does BM4 give, and have we proved equality with it?

[Goucher's theorem](https://github.com/apgoucher/z2_eq_bm4/tree/9bd7bb00bf9f6f191be45704c38b9f019278765c) identifies the type of one matrix order with his Z₂ supremum. He already obtains a seed before the first reply, embeds a presented order below it, and proves a cofinal converse. We use a native family of execution-history orders with matching upper and lower bounds at each finite level from Z₂ through their union. At a finite level our main result is stated as a supremum over widths; the union also has a single comparator of the exact limit type.

We have **not** identified the native level-two ordinal with Goucher's literal BM4 theorem in the public checked development. His source convention uses externally recursive comparisons given by arithmetic formulas and Hilbert proofs of a minimum principle. Ours uses literal primitive-recursive codes and canonical no-descending-graph proofs. The [optional BM4 client](published-bm4-book/README.md) checks a common two-sorted normalization interface, not that general comparison. Neither it nor Mathlib is a dependency of the native calibration.

### Does it recover the usual PA benchmark?

The arrow-only machine disables seal and replay, not higher simple function types. Its epsilon-zero calibration uses a uniform PA transfinite-induction proof with a fresh predicate. The [PA argument](pa-arrow-floor/CALIBRATION.md) and [checked guard client](pa-proof-budget/README.md) distinguish the paper-level effective recoding and converse from the formal guard calculation and conditional checked label theorem. The separate [exact PA(P) spectrum](pa-vector-interval/README.md) proves that the presented primitive-recursive orders on all of ℕ have precisely the types [ω, ε₀). It gives an executable constructor from a CNF to a comparator and a finite TI certificate, but not an algorithm for the exact type of an arbitrary presented order. The [Goodstein example](pa-e0-compat/README.md) ties the codes to a familiar descent; it does not say PA proves uniform Goodstein termination.

## What did the Gentzen and PRA formalizations prove?

### Can a contradiction be turned into an infinite descent, and in what base?

Yes, in object-language PRA for the checked literal contradiction sequent $\Rightarrow 0=S0$. The primitive-recursive code has stage first: for accepted $p$, PRA proves $F(n+1,p)<F(n,p)$ at every stage in the native comparator. The [Lean declarations](native-descent/src/ApertureUmbrella.lean) cover $Z_2$, each finite ceiling, and the static finite-proof union $Z_\omega$. PRA proves the implication, not the target order's well-foundedness. This is not a translation into Goucher's literal BM4 relation.

### Is it literal cut elimination for every sequent?

These are three distinct claims:

1. The metered theorem in the public Lean package starts with a checked **closed canonical well-ordering proof**. It produces a relative normal proof of the same ordered sequent; theory-supplier cuts can remain when printed in Stock.
2. The separate [guarded compiler](guarded-cut-free/README.md) is **executable**. It takes any checked Stock derivation at a finite ceiling of at least two sorts, including open and mixed-conclusion sequents, and returns a literal cut-free tree of the exact guarded translation. This covers the static union Zω. The target is enriched, not unchanged Stock, and it does not promise to replay the original evaluator’s queries or compute its budget.
3. A uniform, source-guided local reducer for arbitrary Stock derivations that preserves designated source proof uses and spends a strictly decreasing preassigned budget is stronger than either. We have checked selected cases, not proved this theorem. In one example a 16-edit route and a 34-edit route have the same literal endpoint, but only the 34-edit route opens the required universal proof. [Exact scope and replay](SELECTED-GENTZEN.md).

## What would strengthen the result?

### Why doesn't proof/program conversion already bound Gentzen normalization?

A conversion between representations need not preserve **steps**. A cut may move past a context rule that compiles away; a tree proof may copy an occurrence where the program shares code. To transfer the budget, show that each step of a specified reducer advances the compiled execution or decreases a separate well-founded bookkeeping measure. A bound for every allowed reduction strategy would require that accounting for every allowed step. The calibration bounds the extracted reader, not all cut reductions. The metered theorem proves the transfer for its specified reducer and input class. An all-Stock result still needs source-derived launch/admission and a paid successor for the actual current state, including higher captured returns.

### Does the calibration identify the weakest theory needed for a proof?

No. Sorts give a usable ceiling; they do not decide the minimal theory of the theorem, or even which rules are essential to every proof of the same sentence. Rewriting a comparison can change the resources needed to prove its literal well-foundedness without changing the external order. Calibrating a subsystem would need its own presentation and both bounds. A reversal over RCA₀ would ask what a weak base proves about the strength of a specified clock principle; the external supremum theorem does not establish such a reversal.

### Is the converse an executable compiler, and what was independently checked?

The upper budget scan is computable. The lower direction uses Henkin models and completeness to establish that a source derivation **exists** for each fixed-width comparison; it does not supply a general executable proof selector. The native Lean replay checked 552 modules and 505 ordered probes. A second kernel, Nanoda, checked the exported dependency closure of 14 headline claims, not an independent elaboration or a human referee report. Separate PA and BM4 checks have their own scope. [Verification record](RELEASE-CHECK.md).
